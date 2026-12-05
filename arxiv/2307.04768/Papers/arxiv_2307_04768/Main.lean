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

public import PaperLib.Combinatorics.NowhereZeroFlow.Lifting
public import Papers.arxiv_2307_04768.Contraction

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge

/-!
# Seymour's 6-Flow Theorem via DeVos and Nurse's Short Proof

Complete Lean 4 formalization of Matt DeVos and Kathryn Nurse, *A short proof of Seymour's 6-flow
theorem* (`short6flow.tex`, `arXiv:2307.04768`).

Following the paper's induction on `|V(G)|`, we prove Theorem 2 (`\label{main}`): every finite
`2`-edge-connected multigraph `G` with orientation `o` and distinguished vertex `u ∈ V(G)` admits a
nowhere-zero `(ZMod 2 × ZMod 3)`-flow `f = (f₂, f₃)` such that `f₂ e = 0` for every edge `e`
incident to `u`. From this we immediately deduce Seymour's theorem (Theorem 1: every finite
`2`-edge-connected oriented multigraph admits a nowhere-zero `(ZMod 2 × ZMod 3)`-flow), and via
the Chinese Remainder Theorem `ZMod 2 × ZMod 3 ≃+ ZMod 6` together with Tutte's lifting theorem
(`Graph.Orientation.exists_intLift`), every finite `2`-edge-connected oriented multigraph admits a
nowhere-zero integer `6`-flow.

We also include intended-domain non-vacuity and sharpness witnesses on concrete multigraphs.

## Main declarations

* `Graph.Orientation.exists_nowhereZeroFlow_zmod2_zmod3_zero_inc` (`\label{main}`, Theorem 2):
  for every finite `2`-edge-connected multigraph `G`, orientation `o`, and vertex `u ∈ V(G)`, there
  exist `f₂ : E(G) → ZMod 2` and `f₃ : E(G) → ZMod 3` such that `fun e ↦ (f₂ e, f₃ e)` is a
  nowhere-zero `(ZMod 2 × ZMod 3)`-flow and `∀ e : E(G), G.Inc e.1 u → f₂ e = 0`.
* `Graph.Orientation.exists_nowhereZeroFlow_zmod2_zmod3` (Theorem 1, Seymour): every finite
  `2`-edge-connected multigraph with orientation `o` admits a nowhere-zero `(ZMod 2 × ZMod 3)`-flow.
* `Graph.Orientation.exists_nowhereZeroFlow_zmod6`: every finite `2`-edge-connected multigraph with
  orientation `o` admits a nowhere-zero `ZMod 6`-flow.
* `Graph.Orientation.exists_isIntKFlow_six`: every finite `2`-edge-connected multigraph with
  orientation `o` admits a nowhere-zero integer `6`-flow.
* `Graph.exists_nontrivial_isEdgeConnected_two_and_flow_zero_inc`: intended-domain non-vacuity
  witness on a concrete `3`-vertex `2`-edge-connected multigraph (a triangle with parallel edges).
* `Graph.not_exists_nowhereZeroFlow_of_isBridge`: sharpness counterexample confirming that the
  `2`-edge-connectivity hypothesis (no bridge) cannot be dropped.

## Source correspondence

All references are to `short6flow.tex` (`arXiv:2307.04768`):

* Theorem 1 (Seymour, lines 99–101): `Graph.Orientation.exists_nowhereZeroFlow_zmod2_zmod3`,
  `Graph.Orientation.exists_nowhereZeroFlow_zmod6`, `Graph.Orientation.exists_isIntKFlow_six`.
* Theorem 2 (`\label{main}`, lines 109–121):
  `Graph.Orientation.exists_nowhereZeroFlow_zmod2_zmod3_zero_inc`.

-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2307_04768

open Graph

section ProofHelpers

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Two distinct edges incident to `u` whose other endpoints lie in the same connected component
of `G - u` when `G` is `2`-edge-connected, `u ∈ V(G)`, and `2 ≤ V(G).ncard`. -/
private theorem exists_two_edges_same_component [Finite E(G)]
    (hG : G.IsEdgeConnected 2) {u : α} (hu : u ∈ V(G)) (hcard : 2 ≤ V(G).ncard) :
    ∃ (e₁ e₂ : E(G)) (x₁ x₂ : α), e₁ ≠ e₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧
      G.IsLink e₁.1 u x₁ ∧ G.IsLink e₂.1 u x₂ ∧
      (G.deleteVerts {u}).Reachable x₁ x₂ := by
  classical
  have hne_other : ∃ w ∈ V(G), w ≠ u := by
    by_contra! hall
    have hsub : V(G) ⊆ {u} := fun w hw ↦ Set.mem_singleton_iff.mpr (hall w hw)
    have hle : V(G).ncard ≤ ({u} : Set α).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨w, hw, hwu⟩ := hne_other
  let Gu : Graph α β := G.deleteVerts {u}
  let C : Set α := {z | Gu.Reachable w z}
  have hwC : w ∈ C := Graph.Reachable.refl (by simp [Gu, hw, hwu])
  have huNotC : u ∉ C := fun huC ↦ by
    have hmem : u ∈ V(Gu) := huC.right_mem
    simp [Gu] at hmem
  have hcut_ge_two : 2 ≤ (G.edgeCut C).ncard := by
    by_contra hlt
    push Not at hlt
    have hcard_le : (G.edgeCut C).encard < (2 : ℕ) := by
      have hfin : (G.edgeCut C).Finite := (Set.toFinite E(G)).subset edgeCut_subset_edgeSet
      rw [← hfin.cast_ncard_eq]
      exact_mod_cast hlt
    have hreach : (G.deleteEdges (G.edgeCut C)).Reachable w u :=
      (isEdgeReachable_def.mp (hG.isEdgeReachable hw hu)) (by simpa using hcard_le)
    exact G.not_reachable_deleteEdges_edgeCut hwC huNotC hreach
  have hcut_inc_u : ∀ e ∈ G.edgeCut C, ∃ x ∈ C, G.IsLink e u x := by
    intro e he
    obtain ⟨a, b, hab, haC, hbC⟩ := mem_edgeCut_iff.mp he
    by_cases hbu : b = u
    · subst hbu
      exact ⟨a, haC, hab.symm⟩
    · exfalso
      have habGu : Gu.IsLink e a b := by
        rw [deleteVerts_isLink]
        exact ⟨hab, by simpa using fun h ↦ huNotC (by rwa [← h]), by simpa using hbu⟩
      exact hbC (haC.trans habGu.reachable)
  have hcut_fin : (G.edgeCut C).Finite := (Set.toFinite E(G)).subset edgeCut_subset_edgeSet
  let _ : Finite ↑(G.edgeCut C) := hcut_fin.to_subtype
  have hcut_nt : (G.edgeCut C).Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := hcut_nt
  obtain ⟨x₁, hx₁C, hx₁link⟩ := hcut_inc_u e₁ he₁
  obtain ⟨x₂, hx₂C, hx₂link⟩ := hcut_inc_u e₂ he₂
  refine ⟨⟨e₁, hx₁link.edge_mem⟩, ⟨e₂, hx₂link.edge_mem⟩, x₁, x₂,
    fun h ↦ hne (congrArg Subtype.val h), fun h ↦ huNotC (h ▸ hx₁C),
    fun h ↦ huNotC (h ▸ hx₂C), hx₁link, hx₂link, hx₁C.symm.trans hx₂C⟩

/-- If `f` is an `A`-flow on `G / S` with `f e = 0` on all edges incident to `q₀`, and every edge
in `S` has both endpoints projecting to `q₀`, then extending `f` by `0` on `S` yields an `A`-flow
on `G`. -/
private theorem isFlow_extend_zero_on_fiber [Finite V(G)] [Finite E(G)]
    {A : Type*} [AddCommGroup A] (o : G.Orientation) (S : Set β)
    (q₀ : Quotient (G.contractSetoid S))
    (hS_fiber : ∀ e : E(G), e.1 ∈ S →
      G.contractProj S (o.tail e).1 = q₀ ∧ G.contractProj S (o.head e).1 = q₀)
    (f : E(G.contractEdges S) → A)
    (hf_flow : (Orientation.contract o S).IsFlow f)
    (hf_zero : ∀ e : E(G.contractEdges S), (G.contractEdges S).Inc e.1 q₀ → f e = 0)
    [DecidablePred (· ∈ S)] :
    o.IsFlow (fun e : E(G) ↦ if h : e.1 ∈ S then 0 else f ⟨e.1, by
      rw [edgeSet_contractEdges]; exact ⟨e.2, h⟩⟩) := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  let _ := Classical.decEq V(G)
  let _ := Classical.decEq (Quotient (G.contractSetoid S))
  let g : E(G) → A := fun e ↦ if h : e.1 ∈ S then 0 else f ⟨e.1, by
    rw [edgeSet_contractEdges]; exact ⟨e.2, h⟩⟩
  rw [o.isFlow_def]
  intro v
  by_cases hv : G.contractProj S v.1 = q₀
  · rw [o.boundary_eq_sum]
    have hhead : ∑ e : E(G) with o.head e = v, g e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hhe : o.head e = v := (Finset.mem_filter.mp he).2
      by_cases heS : e.1 ∈ S
      · simp [g, heS]
      · simp only [g, heS, ↓reduceDIte]
        apply hf_zero ⟨e.1, (G.edgeSet_contractEdges S).symm ▸ ⟨e.2, heS⟩⟩
        have hlink : (G.contractEdges S).IsLink e.1
            (G.contractProj S (o.tail e).1) (G.contractProj S (o.head e).1) := by
          rw [contractEdges_isLink]
          exact ⟨(o.tail e).1, (o.head e).1, o.isLink e, heS, rfl, rfl⟩
        rw [hhe, hv] at hlink
        exact hlink.inc_right
    have htail : ∑ e : E(G) with o.tail e = v, g e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hte : o.tail e = v := (Finset.mem_filter.mp he).2
      by_cases heS : e.1 ∈ S
      · simp [g, heS]
      · simp only [g, heS, ↓reduceDIte]
        apply hf_zero ⟨e.1, (G.edgeSet_contractEdges S).symm ▸ ⟨e.2, heS⟩⟩
        have hlink : (G.contractEdges S).IsLink e.1
            (G.contractProj S (o.tail e).1) (G.contractProj S (o.head e).1) := by
          rw [contractEdges_isLink]
          exact ⟨(o.tail e).1, (o.head e).1, o.isLink e, heS, rfl, rfl⟩
        rw [hte, hv] at hlink
        exact hlink.inc_left
    rw [hhead, htail, sub_self]
  · let q : V(G.contractEdges S) :=
      ⟨G.contractProj S v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
    have hsing : Finset.univ.filter (fun w : V(G) ↦ G.contractProj S w.1 = q.1) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
      constructor
      · intro hw
        have hr := (G.contractProj_eq_iff_reachable_restrict w.2).mp hw
        have hwalk_eq : ∀ {a b : α} (_ : (G.restrict S).Walk a b),
            G.contractProj S b ≠ q₀ → a = b := by
          intro a b p
          induction p with
          | nil => intro _; rfl
          | @cons x y z e he p _ =>
            intro hz
            have heE : e ∈ E(G) := he.2.edge_mem
            have ⟨ht, hh⟩ := hS_fiber ⟨e, heE⟩ he.1
            have hproj_y : G.contractProj S y = q₀ := by
              rcases he.2.eq_and_eq_or_eq_and_eq (o.isLink ⟨e, heE⟩) with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hh
              · exact ht
            have hreach_yz : (G.restrict S).Reachable y z :=
              p.reachable (by simp [he.2.right_mem])
            have hproj_z : G.contractProj S z = G.contractProj S y :=
              ((G.contractProj_eq_iff_reachable_restrict he.2.right_mem).mpr hreach_yz).symm
            exact absurd (hproj_z.trans hproj_y) hz
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        exact Subtype.ext (hwalk_eq p hv)
      · rintro rfl; rfl
    have hsum : o.boundary g v =
        (Orientation.contract o S).boundary
          (fun e ↦ g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) q := by
      have h0 := Orientation.sum_boundary_fiber_contractProj o S g q
      have h1 : (Finset.univ.filter fun w : V(G) ↦ G.contractProj S w.1 = q.1) = {v} := hsing
      classical
      rw [← h0, Finset.sum_filter]
      rw [Finset.sum_eq_single v]
      · simp [q]
      · intro w _ hne
        have hnw : G.contractProj S w.1 ≠ q.1 := by
          intro heq
          have hwmem : w ∈ Finset.univ.filter fun w : V(G) ↦ G.contractProj S w.1 = q.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rw [h1, Finset.mem_singleton] at hwmem
          exact hne hwmem
        simp [hnw]
      · intro hv'; exact absurd (Finset.mem_univ _) hv'
    change o.boundary g v = 0
    rw [hsum]
    have hcongr : (fun e : E(G.contractEdges S) ↦
        g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) = f := by
      funext e
      have hnot : e.1 ∉ S := notMem_of_mem_contractEdges e.2
      simp [g, hnot]
    rw [hcongr]
    exact (Graph.Orientation.isFlow_def _ _).mp hf_flow q

/-- Two edge-disjoint paths `P₁, P₂` between `x` and `x'` in `G` give a `ZMod 2`-flow on `G`
taking value `1` on `P₁.edges ∪ P₂.edges` and `0` elsewhere. -/
private theorem isFlow_zmod2_of_two_edge_disjoint_paths [Finite E(G)] (o : G.Orientation)
    {x x' : α} (P₁ P₂ : G.Walk x x') (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hdisj : P₁.edges.Disjoint P₂.edges) :
    o.IsFlow (fun e : E(G) ↦
      by classical exact if e.1 ∈ P₁.edges ∨ e.1 ∈ P₂.edges then (1 : ZMod 2) else 0) := by
  classical
  let φ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have h1 : ∀ e : E(G), φ (o.walkIndicator P₁ e) = if e.1 ∈ P₁.edges then 1 else 0 := by
    intro e
    by_cases he : e.1 ∈ P₁.edges
    · simp only [he, ↓reduceIte]
      rcases o.walkIndicator_eq_one_or_neg_one_of_isTrail hP₁.isTrail he with h | h <;>
        simp [φ, h]
    · simp [φ, he, o.walkIndicator_eq_zero_of_notMem he]
  have h2 : ∀ e : E(G), φ (o.walkIndicator P₂ e) = if e.1 ∈ P₂.edges then 1 else 0 := by
    intro e
    by_cases he : e.1 ∈ P₂.edges
    · simp only [he, ↓reduceIte]
      rcases o.walkIndicator_eq_one_or_neg_one_of_isTrail hP₂.isTrail he with h | h <;>
        simp [φ, h]
    · simp [φ, he, o.walkIndicator_eq_zero_of_notMem he]
  have hsum_fn : (fun e : E(G) ↦ if e.1 ∈ P₁.edges ∨ e.1 ∈ P₂.edges then (1 : ZMod 2) else 0) =
      φ ∘ (o.walkIndicator P₁ + o.walkIndicator P₂) := by
    funext e
    simp only [Function.comp_apply, Pi.add_apply, map_add, h1, h2]
    by_cases he1 : e.1 ∈ P₁.edges
    · have he2 : e.1 ∉ P₂.edges := fun hm ↦ hdisj he1 hm
      simp [he1, he2]
    · by_cases he2 : e.1 ∈ P₂.edges <;> simp [he1, he2]
  rw [o.isFlow_def]
  intro v
  rw [hsum_fn, ← o.map_boundary, o.boundary_add, o.boundary_walkIndicator, o.boundary_walkIndicator]
  have htwo : ∀ a : ℤ, φ (a + a) = 0 := fun a ↦ by
    rw [map_add, ← two_mul]
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]
  exact htwo _

/-- When `G` is `2`-edge-connected and `G - u` has a bridge `e₀`, `V(G) \ {u}` partitions into two
nonempty sets `V₁, V₂` with `e₀` the unique edge between `V₁` and `V₂`, and `E(G) \ {e₀}`
partitions into `E₁, E₂` where every edge in `Eᵢ` has both ends in `Vᵢ ∪ {u}`, every vertex in
`Vᵢ` is reachable from `u` in `G.restrict Eᵢ`, and each `Eᵢ` contains a non-loop edge. -/
private theorem bridge_in_deleteVerts_split
    (hG : G.IsEdgeConnected 2) {u : α} (hu : u ∈ V(G)) {e₀ : β}
    (he₀ : (G.deleteVerts {u}).IsBridge e₀) :
    ∃ (V₁ V₂ : Set α) (E₁ E₂ : Set β),
      V₁ ∪ V₂ = V(G) \ {u} ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
      E₁ ∪ E₂ = E(G) \ {e₀} ∧ Disjoint E₁ E₂ ∧
      e₀ ∈ E(G) ∧
      (∃ x₁ ∈ V₁, ∃ x₂ ∈ V₂, G.IsLink e₀ x₁ x₂) ∧
      (∀ e ∈ E₁, ∃ a ∈ V₁ ∪ {u}, ∃ b ∈ V₁ ∪ {u}, G.IsLink e a b) ∧
      (∀ e ∈ E₂, ∃ a ∈ V₂ ∪ {u}, ∃ b ∈ V₂ ∪ {u}, G.IsLink e a b) ∧
      (∀ v ∈ V₁, (G.restrict E₁).Reachable v u) ∧
      (∀ v ∈ V₂, (G.restrict E₂).Reachable v u) ∧
      (∃ e ∈ E₁, ∃ a b, G.IsLink e a b ∧ a ≠ b) ∧
      (∃ e ∈ E₂, ∃ a b, G.IsLink e a b ∧ a ≠ b) := by
  classical
  let Gu : Graph α β := G.deleteVerts {u}
  obtain ⟨X, hXcut⟩ := isEdgeCut_iff.mp he₀.isEdgeCut_singleton
  have he₀_Gu : e₀ ∈ E(Gu) := he₀.mem_edgeSet
  have he₀_G : e₀ ∈ E(G) := deleteVerts_le.edgeSet_mono he₀_Gu
  obtain ⟨x₁, x₂, hx₁₂_Gu, hx₁X, hx₂X⟩ := mem_edgeCut_iff.mp (hXcut ▸ Set.mem_singleton e₀)
  have hx₁₂ : G.IsLink e₀ x₁ x₂ := (deleteVerts_isLink ..).mp hx₁₂_Gu |>.1
  have hx₁_u : x₁ ≠ u := by simpa using ((deleteVerts_isLink ..).mp hx₁₂_Gu).2.1
  have hx₂_u : x₂ ≠ u := by simpa using ((deleteVerts_isLink ..).mp hx₁₂_Gu).2.2
  let V₁ : Set α := (V(G) \ {u}) ∩ X
  let V₂ : Set α := (V(G) \ {u}) \ X
  have hV_union : V₁ ∪ V₂ = V(G) \ {u} := Set.inter_union_sdiff _ _
  have hV_disj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hx₁_V₁ : x₁ ∈ V₁ := ⟨⟨hx₁₂.left_mem, hx₁_u⟩, hx₁X⟩
  have hx₂_V₂ : x₂ ∈ V₂ := ⟨⟨hx₁₂.right_mem, hx₂_u⟩, hx₂X⟩
  have hno_cross : ∀ e ∈ E(G), e ≠ e₀ →
      ¬ (∃ a ∈ V₁, ∃ b ∈ V₂, G.IsLink e a b) := by
    rintro e _ hne ⟨a, ha₁, b, hb₂, hab⟩
    have hab_Gu : Gu.IsLink e a b := by
      rw [deleteVerts_isLink]
      exact ⟨hab, by simpa using ha₁.1.2, by simpa using hb₂.1.2⟩
    have hmem : e ∈ Gu.edgeCut X := mem_edgeCut_iff.mpr ⟨a, b, hab_Gu, ha₁.2, hb₂.2⟩
    rw [hXcut, Set.mem_singleton_iff] at hmem
    exact hne hmem
  let E₁ : Set β := {e ∈ E(G) \ {e₀} | ∃ a ∈ V₁ ∪ {u}, ∃ b ∈ V₁ ∪ {u}, G.IsLink e a b}
  let E₂ : Set β := (E(G) \ {e₀}) \ E₁
  have hE_union : E₁ ∪ E₂ = E(G) \ {e₀} := Set.union_sdiff_cancel (fun _ h ↦ h.1)
  have hE_disj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
  have hE₁_ends : ∀ e ∈ E₁, ∃ a ∈ V₁ ∪ {u}, ∃ b ∈ V₁ ∪ {u}, G.IsLink e a b := fun _ h ↦ h.2
  have hE₂_ends : ∀ e ∈ E₂, ∃ a ∈ V₂ ∪ {u}, ∃ b ∈ V₂ ∪ {u}, G.IsLink e a b := by
    intro e ⟨⟨heG, hne⟩, hnotE₁⟩
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heG
    have ha_cases : a ∈ V₁ ∪ {u} ∨ a ∈ V₂ := by
      by_cases hau : a = u
      · exact Or.inl (Or.inr hau)
      · by_cases haX : a ∈ X
        · exact Or.inl (Or.inl ⟨⟨hab.left_mem, hau⟩, haX⟩)
        · exact Or.inr ⟨⟨hab.left_mem, hau⟩, haX⟩
    have hb_cases : b ∈ V₁ ∪ {u} ∨ b ∈ V₂ := by
      by_cases hbu : b = u
      · exact Or.inl (Or.inr hbu)
      · by_cases hbX : b ∈ X
        · exact Or.inl (Or.inl ⟨⟨hab.right_mem, hbu⟩, hbX⟩)
        · exact Or.inr ⟨⟨hab.right_mem, hbu⟩, hbX⟩
    rcases ha_cases with ha1 | ha2
    · rcases hb_cases with hb1 | hb2
      · exfalso; exact hnotE₁ ⟨⟨heG, hne⟩, a, ha1, b, hb1, hab⟩
      · rcases ha1 with haV1 | hau
        · exfalso; exact hno_cross e heG hne ⟨a, haV1, b, hb2, hab⟩
        · exact ⟨a, Or.inr hau, b, Or.inl hb2, hab⟩
    · rcases hb_cases with hb1 | hb2
      · rcases hb1 with hbV1 | hbu
        · exfalso; exact hno_cross e heG hne ⟨b, hbV1, a, ha2, hab.symm⟩
        · exact ⟨a, Or.inl ha2, b, Or.inr hbu, hab⟩
      · exact ⟨a, Or.inl ha2, b, Or.inl hb2, hab⟩
  have hreach_V₁ : ∀ v ∈ V₁, (G.restrict E₁).Reachable v u := by
    intro v hv
    by_contra hnot
    let K : Set α := {z ∈ V₁ | (G.restrict E₁).Reachable v z}
    have hvK : v ∈ K := ⟨hv, Graph.Reachable.refl (by simp [hv.1.1])⟩
    have hu_not_K : u ∉ K := fun h ↦ h.1.1.2 rfl
    have hreach_del : (G.deleteEdges {e₀}).Reachable v u :=
      (isEdgeReachable_def.mp (hG.isEdgeReachable hv.1.1 hu)) (by simp)
    obtain ⟨e, he_cut⟩ := hreach_del.edgeCut_nonempty hvK hu_not_K
    rw [edgeCut_deleteEdges] at he_cut
    obtain ⟨heGcut, hne⟩ := he_cut
    obtain ⟨a, b, hab, haK, hb_not_K⟩ := mem_edgeCut_iff.mp heGcut
    have hbe_u : b = u ∨ b ∈ V₁ ∨ b ∈ V₂ := by
      by_cases hbu : b = u
      · exact Or.inl hbu
      · have hb_mem : b ∈ V₁ ∪ V₂ := hV_union.symm ▸ ⟨hab.right_mem, hbu⟩
        exact hb_mem.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    rcases hbe_u with rfl | hbV₁ | hbV₂
    · have heE₁ : e ∈ E₁ := ⟨⟨hab.edge_mem, hne⟩, a, Or.inl haK.1, b, Or.inr rfl, hab⟩
      exact hnot (haK.2.trans (IsLink.reachable (e := e) ⟨heE₁, hab⟩))
    · have heE₁ : e ∈ E₁ := ⟨⟨hab.edge_mem, hne⟩, a, Or.inl haK.1, b, Or.inl hbV₁, hab⟩
      exact hb_not_K ⟨hbV₁, haK.2.trans (IsLink.reachable (e := e) ⟨heE₁, hab⟩)⟩
    · exact hno_cross e hab.edge_mem hne ⟨a, haK.1, b, hbV₂, hab⟩
  have hreach_V₂ : ∀ v ∈ V₂, (G.restrict E₂).Reachable v u := by
    intro v hv
    by_contra hnot
    let K : Set α := {z ∈ V₂ | (G.restrict E₂).Reachable v z}
    have hvK : v ∈ K := ⟨hv, Graph.Reachable.refl (by simp [hv.1.1])⟩
    have hu_not_K : u ∉ K := fun h ↦ h.1.1.2 rfl
    have hreach_del : (G.deleteEdges {e₀}).Reachable v u :=
      (isEdgeReachable_def.mp (hG.isEdgeReachable hv.1.1 hu)) (by simp)
    obtain ⟨e, he_cut⟩ := hreach_del.edgeCut_nonempty hvK hu_not_K
    rw [edgeCut_deleteEdges] at he_cut
    obtain ⟨heGcut, hne⟩ := he_cut
    obtain ⟨a, b, hab, haK, hb_not_K⟩ := mem_edgeCut_iff.mp heGcut
    have he_not_E₁ : e ∉ E₁ := by
      rintro ⟨_, p, hp, q, hq, hpq⟩
      have ha_ne_u : a ≠ u := haK.1.1.2
      have ha_not_V₁ : a ∉ V₁ := Set.disjoint_right.mp hV_disj haK.1
      rcases hab.eq_and_eq_or_eq_and_eq hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp.elim ha_not_V₁ ha_ne_u
      · exact hq.elim ha_not_V₁ ha_ne_u
    have heE₂ : e ∈ E₂ := ⟨⟨hab.edge_mem, hne⟩, he_not_E₁⟩
    have hbe_u : b = u ∨ b ∈ V₁ ∨ b ∈ V₂ := by
      by_cases hbu : b = u
      · exact Or.inl hbu
      · have hb_mem : b ∈ V₁ ∪ V₂ := hV_union.symm ▸ ⟨hab.right_mem, hbu⟩
        exact hb_mem.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    rcases hbe_u with rfl | hbV₁ | hbV₂
    · exact hnot (haK.2.trans (IsLink.reachable (e := e) ⟨heE₂, hab⟩))
    · exact hno_cross e hab.edge_mem hne ⟨b, hbV₁, a, haK.1, hab.symm⟩
    · exact hb_not_K ⟨hbV₂, haK.2.trans (IsLink.reachable (e := e) ⟨heE₂, hab⟩)⟩
  have hE₁_nonloop : ∃ e ∈ E₁, ∃ a b, G.IsLink e a b ∧ a ≠ b := by
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hreach_V₁ x₁ hx₁_V₁)
    have hne : x₁ ≠ u := hx₁_V₁.1.2
    have hwalk : ∀ {a b : α} (q : (G.restrict E₁).Walk a b), a ≠ b →
        ∃ e ∈ E₁, ∃ p q, G.IsLink e p q ∧ p ≠ q := by
      intro a b q hab
      induction q with
      | nil => exact absurd rfl hab
      | @cons x y z e he q' ih =>
        by_cases hxy : x = y
        · subst hxy; exact ih hab
        · exact ⟨e, he.1, x, y, he.2, hxy⟩
    exact hwalk p hne
  have hE₂_nonloop : ∃ e ∈ E₂, ∃ a b, G.IsLink e a b ∧ a ≠ b := by
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hreach_V₂ x₂ hx₂_V₂)
    have hne : x₂ ≠ u := hx₂_V₂.1.2
    have hwalk : ∀ {a b : α} (q : (G.restrict E₂).Walk a b), a ≠ b →
        ∃ e ∈ E₂, ∃ p q, G.IsLink e p q ∧ p ≠ q := by
      intro a b q hab
      induction q with
      | nil => exact absurd rfl hab
      | @cons x y z e he q' ih =>
        by_cases hxy : x = y
        · subst hxy; exact ih hab
        · exact ⟨e, he.1, x, y, he.2, hxy⟩
    exact hwalk p hne
  exact ⟨V₁, V₂, E₁, E₂, hV_union, hV_disj, ⟨x₁, hx₁_V₁⟩, ⟨x₂, hx₂_V₂⟩,
    hE_union, hE_disj, he₀_G, ⟨x₁, hx₁_V₁, x₂, hx₂_V₂, hx₁₂⟩,
    hE₁_ends, hE₂_ends, hreach_V₁, hreach_V₂, hE₁_nonloop, hE₂_nonloop⟩

/-- Combining flows from the two bridge-cut contractions `G / E₂` and `G / E₁`: if `g₁` is an
`A`-flow on `G / E₂` and `g₂` is an `A`-flow on `G / E₁` agreeing on `e₀`, then patching `g₁` on
`E₁ ∪ {e₀}` and `g₂` on `E₂` produces an `A`-flow on `G`. -/
private theorem isFlow_combine_bridge_split [Finite V(G)] [Finite E(G)] {A : Type*} [AddCommGroup A]
    (o : G.Orientation) {u : α} {e₀ : β} {V₁ V₂ : Set α} {E₁ E₂ : Set β}
    (hV_union : V₁ ∪ V₂ = V(G) \ {u}) (hV_disj : Disjoint V₁ V₂)
    (hE_union : E₁ ∪ E₂ = E(G) \ {e₀}) (hE_disj : Disjoint E₁ E₂)
    (he₀_G : e₀ ∈ E(G))
    (hE₁_ends : ∀ e ∈ E₁, ∃ a ∈ V₁ ∪ {u}, ∃ b ∈ V₁ ∪ {u}, G.IsLink e a b)
    (hE₂_ends : ∀ e ∈ E₂, ∃ a ∈ V₂ ∪ {u}, ∃ b ∈ V₂ ∪ {u}, G.IsLink e a b)
    (g₁ : E(G.contractEdges E₂) → A) (hg₁ : (Orientation.contract o E₂).IsFlow g₁)
    (g₂ : E(G.contractEdges E₁) → A) (hg₂ : (Orientation.contract o E₁).IsFlow g₂)
    (he₀_not_E₁ : e₀ ∉ E₁) (he₀_not_E₂ : e₀ ∉ E₂)
    (hagree : g₁ ⟨e₀, (G.edgeSet_contractEdges E₂).symm ▸ ⟨he₀_G, he₀_not_E₂⟩⟩ =
      g₂ ⟨e₀, (G.edgeSet_contractEdges E₁).symm ▸ ⟨he₀_G, he₀_not_E₁⟩⟩) :
    o.IsFlow (fun e : E(G) ↦ by
      classical
      exact if h2 : e.1 ∈ E₂ then
        g₂ ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸ ⟨e.2, Set.disjoint_right.mp hE_disj h2⟩⟩
      else
        g₁ ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩) := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  let g : E(G) → A := fun e ↦
    if h2 : e.1 ∈ E₂ then
      g₂ ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸ ⟨e.2, Set.disjoint_right.mp hE_disj h2⟩⟩
    else
      g₁ ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩
  have hE_eq : ∀ e : E(G), e.1 = e₀ ∨ e.1 ∈ E₁ ∨ e.1 ∈ E₂ := fun e ↦ by
    by_cases h0 : e.1 = e₀
    · exact Or.inl h0
    · have : e.1 ∈ E₁ ∪ E₂ := hE_union.symm ▸ ⟨e.2, h0⟩
      exact Or.inr this
  have hno_E₂_V₁ : ∀ v ∈ V₁, ∀ e ∈ E₂, ¬ G.Inc e v := by
    intro v hv e he hinc
    obtain ⟨a, ha, b, hb, hab⟩ := hE₂_ends e he
    have hv_not_V₂ : v ∉ V₂ := Set.disjoint_left.mp hV_disj hv
    have hv_ne_u : v ≠ u := (hV_union.symm ▸ Or.inl hv : v ∈ V(G) \ {u}).2
    rcases hinc.eq_or_eq_of_isLink hab with rfl | rfl
    · exact ha.elim hv_not_V₂ hv_ne_u
    · exact hb.elim hv_not_V₂ hv_ne_u
  have hno_E₁_V₂ : ∀ v ∈ V₂, ∀ e ∈ E₁, ¬ G.Inc e v := by
    intro v hv e he hinc
    obtain ⟨a, ha, b, hb, hab⟩ := hE₁_ends e he
    have hv_not_V₁ : v ∉ V₁ := Set.disjoint_right.mp hV_disj hv
    have hv_ne_u : v ≠ u := (hV_union.symm ▸ Or.inr hv : v ∈ V(G) \ {u}).2
    rcases hinc.eq_or_eq_of_isLink hab with rfl | rfl
    · exact ha.elim hv_not_V₁ hv_ne_u
    · exact hb.elim hv_not_V₁ hv_ne_u
  have hbd_V₁ : ∀ v : V(G), v.1 ∈ V₁ → o.boundary g v = 0 := by
    intro v hv₁
    let q : V(G.contractEdges E₂) :=
      ⟨G.contractProj E₂ v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
    have hsing : Finset.univ.filter (fun w : V(G) ↦ G.contractProj E₂ w.1 = q.1) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
      constructor
      · intro hw
        have hr := (G.contractProj_eq_iff_reachable_restrict w.2).mp hw
        have hwalk : ∀ {a b : α} (_ : (G.restrict E₂).Walk a b), b ∈ V₁ → a = b := by
          intro a b p hb
          induction p with
          | nil => rfl
          | @cons x y z e he p' ih =>
            have hyz : y = z := ih hb
            subst hyz
            exact absurd he.2.inc_right (hno_E₂_V₁ y hb e he.1)
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        exact Subtype.ext (hwalk p hv₁)
      · rintro rfl; rfl
    have hsum := Orientation.sum_boundary_fiber_contractProj o E₂ g q
    rw [hsing, Finset.sum_singleton] at hsum
    rw [hsum]
    have hcongr : (fun e : E(G.contractEdges E₂) ↦
        g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) = g₁ := by
      funext e
      have hnot : e.1 ∉ E₂ := notMem_of_mem_contractEdges e.2
      simp [g, hnot]
    rw [hcongr]
    exact (Graph.Orientation.isFlow_def _ _).mp hg₁ q
  have hbd_V₂ : ∀ v : V(G), v.1 ∈ V₂ → o.boundary g v = 0 := by
    intro v hv₂
    let q : V(G.contractEdges E₁) :=
      ⟨G.contractProj E₁ v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
    have hsing : Finset.univ.filter (fun w : V(G) ↦ G.contractProj E₁ w.1 = q.1) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
      constructor
      · intro hw
        have hr := (G.contractProj_eq_iff_reachable_restrict w.2).mp hw
        have hwalk : ∀ {a b : α} (_ : (G.restrict E₁).Walk a b), b ∈ V₂ → a = b := by
          intro a b p hb
          induction p with
          | nil => rfl
          | @cons x y z e he p' ih =>
            have hyz : y = z := ih hb
            subst hyz
            exact absurd he.2.inc_right (hno_E₁_V₂ y hb e he.1)
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        exact Subtype.ext (hwalk p hv₂)
      · rintro rfl; rfl
    have hsum := Orientation.sum_boundary_fiber_contractProj o E₁ g q
    rw [hsing, Finset.sum_singleton] at hsum
    rw [hsum]
    have hcongr : (fun e : E(G.contractEdges E₁) ↦
        g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) = g₂ := by
      funext e
      have hmem : e.1 ∈ E(G) := mem_edgeSet_of_mem_contractEdges e.2
      have hnot1 : e.1 ∉ E₁ := notMem_of_mem_contractEdges e.2
      rcases hE_eq ⟨e.1, hmem⟩ with h0 | h1 | h2
      · have he0 : e.1 = e₀ := h0
        have hnot2 : e.1 ∉ E₂ := he0 ▸ he₀_not_E₂
        simp only [g, hnot2, ↓reduceDIte]
        have heq1 : (⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨hmem, hnot2⟩⟩ :
            E(G.contractEdges E₂)) =
            ⟨e₀, (G.edgeSet_contractEdges E₂).symm ▸ ⟨he₀_G, he₀_not_E₂⟩⟩ := Subtype.ext he0
        have heq2 : e = ⟨e₀, (G.edgeSet_contractEdges E₁).symm ▸ ⟨he₀_G, he₀_not_E₁⟩⟩ :=
          Subtype.ext he0
        rw [heq1, heq2, hagree]
      · exact absurd h1 hnot1
      · simp [g, h2]
    rw [hcongr]
    exact (Graph.Orientation.isFlow_def _ _).mp hg₂ q
  rw [o.isFlow_def]
  intro v
  by_cases hvu : v.1 = u
  · have htot := o.sum_boundary_eq_zero g
    have hother : ∀ w : V(G), w ≠ v → o.boundary g w = 0 := by
      intro w hne
      have hw_ne_u : w.1 ≠ u := fun h ↦ hne (Subtype.ext (h.trans hvu.symm))
      have hw_mem : w.1 ∈ V₁ ∪ V₂ := hV_union.symm ▸ ⟨w.2, hw_ne_u⟩
      exact hw_mem.elim (hbd_V₁ w) (hbd_V₂ w)
    rw [Finset.sum_eq_single v (fun w _ hne ↦ hother w hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at htot
    exact htot
  · have hv_mem : v.1 ∈ V₁ ∪ V₂ := hV_union.symm ▸ ⟨v.2, hvu⟩
    exact hv_mem.elim (hbd_V₁ v) (hbd_V₂ v)

end ProofHelpers

section MainTheorems

variable {α : Type u} {β : Type v}

/-- **Theorem 2 (`\label{main}`, DeVos--Nurse)** by strong induction on `n = |V(G)|`: every finite
`2`-edge-connected multigraph `G` with orientation `o` and distinguished vertex `u ∈ V(G)` admits a
nowhere-zero `(ZMod 2 × ZMod 3)`-flow `(f₂, f₃)` whose `ZMod 2` component vanishes on every edge
incident to `u`. -/
private theorem exists_nowhereZeroFlow_zmod2_zmod3_zero_inc_aux :
    ∀ (n : ℕ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      V(G).ncard = n →
      G.IsEdgeConnected 2 →
      ∀ (o : G.Orientation) {u : α} (_hu : u ∈ V(G)),
        ∃ (f₂ : E(G) → ZMod 2) (f₃ : E(G) → ZMod 3),
          o.IsNowhereZeroFlow (fun e ↦ (f₂ e, f₃ e)) ∧
          ∀ e : E(G), G.Inc e.1 u → f₂ e = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G _ _ hcard hG o u hu
    classical
    by_cases hle1 : n ≤ 1
    · have hv_eq : ∀ v : V(G), v.1 = u := by
        intro v
        have hsub : ({u, v.1} : Set α) ⊆ V(G) := Set.pair_subset hu v.2
        have hle : ({u, v.1} : Set α).ncard ≤ V(G).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite V(G))
        by_contra hne
        rw [Set.ncard_pair (Ne.symm hne)] at hle
        omega
      refine ⟨fun _ ↦ 0, fun _ ↦ 1,
        (Orientation.isNowhereZeroFlow_prod_iff o _ _).mpr
          ⟨o.isFlow_zero, (o.isFlow_def _).mpr fun v ↦ ?_,
          fun _ ↦ Or.inr (by decide)⟩, fun _ _ ↦ rfl⟩
      let _ := Fintype.ofFinite E(G)
      rw [o.boundary_eq_sum]
      have h1 : ∀ e : E(G), o.head e = v := fun e ↦
        Subtype.ext ((hv_eq (o.head e)).trans (hv_eq v).symm)
      have h2 : ∀ e : E(G), o.tail e = v := fun e ↦
        Subtype.ext ((hv_eq (o.tail e)).trans (hv_eq v).symm)
      simp [h1, h2]
    · have hge2 : 2 ≤ V(G).ncard := by omega
      by_cases hbridge : ∃ e₀ : β, (G.deleteVerts {u}).IsBridge e₀
      · -- Case 1: `G - u` has a cut-edge `e₀`.
        obtain ⟨e₀, he₀⟩ := hbridge
        obtain ⟨V₁, V₂, E₁, E₂, hV_union, hV_disj, _, _, hE_union, hE_disj, he₀_G,
          ⟨x₁, hx₁_V₁, x₂, hx₂_V₂, hx₁₂⟩, hE₁_ends, hE₂_ends, hreach_V₁, hreach_V₂,
          ⟨e₁, he₁, a₁, b₁, hab₁, hne₁⟩, ⟨e₂, he₂, a₂, b₂, hab₂, hne₂⟩⟩ :=
          bridge_in_deleteVerts_split hG hu he₀
        have he₀_not_E₁ : e₀ ∉ E₁ := fun h ↦ ((hE_union.symm ▸ Or.inl h : e₀ ∈ E(G) \ {e₀}).2) rfl
        have he₀_not_E₂ : e₀ ∉ E₂ := fun h ↦ ((hE_union.symm ▸ Or.inr h : e₀ ∈ E(G) \ {e₀}).2) rfl
        let G₁ := G.contractEdges E₂
        let G₂ := G.contractEdges E₁
        have hlt₁ : V(G₁).ncard < n := hcard ▸ ncard_vertexSet_contractEdges_lt he₂ hab₂ hne₂
        have hlt₂ : V(G₂).ncard < n := hcard ▸ ncard_vertexSet_contractEdges_lt he₁ hab₁ hne₁
        have hu₁ : G.contractProj E₂ u ∈ V(G₁) := by
          rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hu
        have hu₂ : G.contractProj E₁ u ∈ V(G₂) := by
          rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hu
        obtain ⟨f₁₂, f₁₃, hf₁_nz, hf₁_zero⟩ :=
          ih V(G₁).ncard hlt₁ G₁ rfl (IsEdgeConnected.contractEdges hG)
            (Orientation.contract o E₂) hu₁
        obtain ⟨f₂₂, f₂₃, hf₂_nz, hf₂_zero⟩ :=
          ih V(G₂).ncard hlt₂ G₂ rfl (IsEdgeConnected.contractEdges hG)
            (Orientation.contract o E₁) hu₂
        obtain ⟨hf₁₂_flow, hf₁₃_flow, hf₁_or⟩ :=
          (Orientation.isNowhereZeroFlow_prod_iff (Orientation.contract o E₂) _ _).mp hf₁_nz
        obtain ⟨hf₂₂_flow, hf₂₃_flow, hf₂_or⟩ :=
          (Orientation.isNowhereZeroFlow_prod_iff (Orientation.contract o E₁) _ _).mp hf₂_nz
        have hx₂_proj : G.contractProj E₂ x₂ = G.contractProj E₂ u :=
          (G.contractProj_eq_iff_reachable_restrict hx₁₂.right_mem).mpr (hreach_V₂ x₂ hx₂_V₂)
        have hx₁_proj : G.contractProj E₁ x₁ = G.contractProj E₁ u :=
          (G.contractProj_eq_iff_reachable_restrict hx₁₂.left_mem).mpr (hreach_V₁ x₁ hx₁_V₁)
        let e₀₁ : E(G₁) := ⟨e₀, (G.edgeSet_contractEdges E₂).symm ▸ ⟨he₀_G, he₀_not_E₂⟩⟩
        let e₀₂ : E(G₂) := ⟨e₀, (G.edgeSet_contractEdges E₁).symm ▸ ⟨he₀_G, he₀_not_E₁⟩⟩
        have he₀_inc₁ : G₁.Inc e₀₁.1 (G.contractProj E₂ u) := by
          refine ⟨G.contractProj E₂ x₁, ?_⟩
          rw [contractEdges_isLink]
          exact ⟨x₂, x₁, hx₁₂.symm, he₀_not_E₂, hx₂_proj, rfl⟩
        have he₀_inc₂ : G₂.Inc e₀₂.1 (G.contractProj E₁ u) := by
          refine ⟨G.contractProj E₁ x₂, ?_⟩
          rw [contractEdges_isLink]
          exact ⟨x₁, x₂, hx₁₂, he₀_not_E₁, hx₁_proj, rfl⟩
        have hf₁₂_e₀ : f₁₂ e₀₁ = 0 := hf₁_zero e₀₁ he₀_inc₁
        have hf₂₂_e₀ : f₂₂ e₀₂ = 0 := hf₂_zero e₀₂ he₀_inc₂
        have hf₁₃_e₀ : f₁₃ e₀₁ ≠ 0 := (hf₁_or e₀₁).resolve_left (not_not.mpr hf₁₂_e₀)
        have hf₂₃_e₀ : f₂₃ e₀₂ ≠ 0 := (hf₂_or e₀₂).resolve_left (not_not.mpr hf₂₂_e₀)
        have hz3_cases : f₁₃ e₀₁ = f₂₃ e₀₂ ∨ f₁₃ e₀₁ = -f₂₃ e₀₂ := by
          have hz3 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by
            intro x hx
            fin_cases x
            · exact absurd rfl hx
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hz3 _ hf₁₃_e₀ with h1 | h1 <;> rcases hz3 _ hf₂₃_e₀ with h2 | h2 <;>
            rw [h1, h2] <;> decide
        let f₁₃' : E(G₁) → ZMod 3 := if f₁₃ e₀₁ = f₂₃ e₀₂ then f₁₃ else -f₁₃
        have hf₁₃'_flow : (Orientation.contract o E₂).IsFlow f₁₃' := by
          dsimp [f₁₃']; split_ifs
          · exact hf₁₃_flow
          · exact hf₁₃_flow.neg
        have hf₁₃'_eq : f₁₃' e₀₁ = f₂₃ e₀₂ := by
          dsimp [f₁₃']; split_ifs with h
          · exact h
          · simp only [Pi.neg_apply]
            exact neg_eq_iff_eq_neg.mpr (hz3_cases.resolve_left h)
        have hf₁₃'_nz : ∀ e : E(G₁), f₁₂ e ≠ 0 ∨ f₁₃' e ≠ 0 := fun e ↦ by
          dsimp [f₁₃']; split_ifs
          · exact hf₁_or e
          · simpa [neg_ne_zero] using hf₁_or e
        let f₂ : E(G) → ZMod 2 := fun e ↦
          if h2 : e.1 ∈ E₂ then
            f₂₂ ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸ ⟨e.2, Set.disjoint_right.mp hE_disj h2⟩⟩
          else
            f₁₂ ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩
        let f₃ : E(G) → ZMod 3 := fun e ↦
          if h2 : e.1 ∈ E₂ then
            f₂₃ ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸ ⟨e.2, Set.disjoint_right.mp hE_disj h2⟩⟩
          else
            f₁₃' ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩
        have hf₂_flow : o.IsFlow f₂ :=
          isFlow_combine_bridge_split o hV_union hV_disj hE_union hE_disj he₀_G
            hE₁_ends hE₂_ends f₁₂ hf₁₂_flow f₂₂ hf₂₂_flow he₀_not_E₁ he₀_not_E₂
            (hf₁₂_e₀.trans hf₂₂_e₀.symm)
        have hf₃_flow : o.IsFlow f₃ :=
          isFlow_combine_bridge_split o hV_union hV_disj hE_union hE_disj he₀_G
            hE₁_ends hE₂_ends f₁₃' hf₁₃'_flow f₂₃ hf₂₃_flow he₀_not_E₁ he₀_not_E₂ hf₁₃'_eq
        refine ⟨f₂, f₃, (Orientation.isNowhereZeroFlow_prod_iff o _ _).mpr
          ⟨hf₂_flow, hf₃_flow, fun e ↦ ?_⟩, fun e heu ↦ ?_⟩
        · dsimp [f₂, f₃]; split_ifs with h2
          · exact hf₂_or ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸
              ⟨e.2, Set.disjoint_right.mp hE_disj h2⟩⟩
          · exact hf₁₃'_nz ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩
        · dsimp [f₂]; split_ifs with h2
          · have hnot1 : e.1 ∉ E₁ := Set.disjoint_right.mp hE_disj h2
            let e' : E(G₂) := ⟨e.1, (G.edgeSet_contractEdges E₁).symm ▸ ⟨e.2, hnot1⟩⟩
            apply hf₂_zero e'
            obtain ⟨y, hy⟩ := heu
            refine ⟨G.contractProj E₁ y, ?_⟩
            rw [contractEdges_isLink]
            exact ⟨u, y, hy, hnot1, rfl, rfl⟩
          · let e' : E(G₁) := ⟨e.1, (G.edgeSet_contractEdges E₂).symm ▸ ⟨e.2, h2⟩⟩
            apply hf₁_zero e'
            obtain ⟨y, hy⟩ := heu
            refine ⟨G.contractProj E₂ y, ?_⟩
            rw [contractEdges_isLink]
            exact ⟨u, y, hy, h2, rfl, rfl⟩
      · -- Case 2: `G - u` has no cut-edge.
        push Not at hbridge
        obtain ⟨e₁, e₂, x₁, x₂, he₁₂, hx₁_u, hx₂_u, hlink₁, hlink₂, hreach⟩ :=
          exists_two_edges_same_component hG hu hge2
        let Gu : Graph α β := G.deleteVerts {u}
        let _ : Finite V(Gu) :=
          ((Set.toFinite V(G)).subset deleteVerts_le.vertexSet_mono).to_subtype
        let _ : Finite E(Gu) :=
          ((Set.toFinite E(G)).subset deleteVerts_le.edgeSet_mono).to_subtype
        have hx₁_Gu : x₁ ∈ V(Gu) := hreach.left_mem
        have hreach₂ : Gu.IsEdgeReachable 2 x₁ x₂ :=
          Graph.Reachable.isEdgeReachable_two hbridge hreach
        obtain ⟨Pfam, hP_path, hP_disj⟩ :=
          (Gu.isEdgeReachable_iff_exists_paths hx₁_Gu 2).mp hreach₂
        let P₁u := Pfam 0
        let P₂u := Pfam 1
        let P₁ : G.Walk x₁ x₂ := P₁u.mapLe deleteVerts_le
        let P₂ : G.Walk x₁ x₂ := P₂u.mapLe deleteVerts_le
        have hP₁_path : P₁.IsPath := (hP_path 0).mapLe deleteVerts_le
        have hP₂_path : P₂.IsPath := (hP_path 1).mapLe deleteVerts_le
        have hP₁₂_disj : P₁.edges.Disjoint P₂.edges := by
          simpa [P₁, P₂] using hP_disj (by decide : (0 : Fin 2) ≠ 1)
        let EH : Set β := {e | e ∈ P₁.edges ∨ e ∈ P₂.edges}
        have hEH_sub : EH ⊆ E(G) := fun e he ↦
          he.elim (fun h ↦ P₁.edges_subset_edgeSet h) (fun h ↦ P₂.edges_subset_edgeSet h)
        have hEH_not_u : ∀ e ∈ EH, ¬ G.Inc e u := by
          intro e he hinc
          have heGu : e ∈ E(Gu) := he.elim
            (fun h ↦ P₁u.edges_subset_edgeSet ((P₁u.edges_mapLe_eq_edges deleteVerts_le) ▸ h))
            (fun h ↦ P₂u.edges_subset_edgeSet ((P₂u.edges_mapLe_eq_edges deleteVerts_le) ▸ h))
          obtain ⟨a, b, hab⟩ := Gu.exists_isLink_of_mem_edgeSet heGu
          have hab' := (deleteVerts_isLink ..).mp hab
          rcases hinc.eq_or_eq_of_isLink hab'.1 with rfl | rfl
          · exact hab'.2.1 rfl
          · exact hab'.2.2 rfl
        have he₁_not_EH : e₁.1 ∉ EH := fun h ↦ hEH_not_u e₁.1 h hlink₁.inc_left
        have he₂_not_EH : e₂.1 ∉ EH := fun h ↦ hEH_not_u e₂.1 h hlink₂.inc_left
        let G₁ := G.contractEdges EH
        let o₁ := Orientation.contract o EH
        have hlt₁ : V(G₁).ncard ≤ V(G).ncard := ncard_vertexSet_contractEdges_le EH
        have hx₁_proj_eq_x₂ : G.contractProj EH x₁ = G.contractProj EH x₂ :=
          (G.contractProj_eq_iff_reachable_restrict hlink₁.right_mem).mpr (by
            have hP₁_sub : ∀ e ∈ P₁.edges, e ∈ E(G.restrict EH) := fun e he ↦
              ⟨P₁.edges_subset_edgeSet he, Or.inl he⟩
            exact (P₁.transfer restrict_le hP₁_sub).reachable hlink₁.right_mem)
        let qu : Quotient (G.contractSetoid EH) := G.contractProj EH u
        let u₁ : Quotient (G.contractSetoid EH) := G.contractProj EH x₁
        have hqu_ne_u₁ : qu ≠ u₁ := by
          intro heq
          have hr := (G.contractProj_eq_iff_reachable_restrict hu).mp heq
          obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
          cases p with
          | nil => exact hx₁_u rfl
          | @cons _ y _ e he _ => exact hEH_not_u e he.1 he.2.inc_left
        let S : Set β := {e₁.1, e₂.1}
        have hS_sub : S ⊆ E(G₁) := by
          intro e he
          rw [edgeSet_contractEdges]
          rcases he with rfl | rfl
          · exact ⟨e₁.2, he₁_not_EH⟩
          · exact ⟨e₂.2, he₂_not_EH⟩
        have hS_par : ∀ e ∈ S, G₁.IsLink e qu u₁ := by
          intro e he
          rw [contractEdges_isLink]
          rcases he with rfl | rfl
          · exact ⟨u, x₁, hlink₁, he₁_not_EH, rfl, rfl⟩
          · exact ⟨u, x₂, hlink₂, he₂_not_EH, rfl, hx₁_proj_eq_x₂.symm⟩
        have hS_card : 2 ≤ S.ncard := by
          rw [Set.ncard_pair (fun h ↦ he₁₂ (Subtype.ext h))]
        let G₂ := G₁.contractEdges S
        let o₂ := Orientation.contract o₁ S
        have hG₁_conn : G₁.IsEdgeConnected 2 := IsEdgeConnected.contractEdges hG
        have hG₂_conn : G₂.IsEdgeConnected 2 := IsEdgeConnected.contractEdges hG₁_conn
        have hlt₂ : V(G₂).ncard < V(G₁).ncard :=
          ncard_vertexSet_contractEdges_lt (Set.mem_insert _ _) (hS_par e₁.1 (Set.mem_insert _ _))
            hqu_ne_u₁
        have hlt₂_n : V(G₂).ncard < n := by omega
        let u₂ : Quotient (G₁.contractSetoid S) := G₁.contractProj S qu
        have hu₂_mem : u₂ ∈ V(G₂) := by
          rw [vertexSet_contractEdges]
          refine Set.mem_image_of_mem _ ?_
          rw [vertexSet_contractEdges]
          exact Set.mem_image_of_mem _ hu
        obtain ⟨g₂₂, g₂₃, hg₂_nz, hg₂_zero⟩ :=
          ih V(G₂).ncard hlt₂_n G₂ rfl hG₂_conn o₂ hu₂_mem
        obtain ⟨hg₂₂_flow, hg₂₃_flow, hg₂_or⟩ :=
          (Orientation.isNowhereZeroFlow_prod_iff o₂ _ _).mp hg₂_nz
        have hcard3 : 3 ≤ Nat.card (ZMod 3) := by rw [Nat.card_eq_fintype_card, ZMod.card]
        obtain ⟨g₁₃, hg₁₃_flow, hg₁₃_eq, hg₁₃_S⟩ :=
          Orientation.exists_flow_extension_parallel hcard3 o₁ hqu_ne_u₁ hS_sub hS_par hS_card
            g₂₃ hg₂₃_flow
        have hS_fiber : ∀ e : E(G₁), e.1 ∈ S →
            G₁.contractProj S (o₁.tail e).1 = u₂ ∧ G₁.contractProj S (o₁.head e).1 = u₂ := by
          intro e heS
          have hlink := hS_par e.1 heS
          have hqu_u₁ : G₁.contractProj S qu = G₁.contractProj S u₁ :=
            contractProj_eq_of_isLink heS hlink
          rcases (o₁.isLink e).eq_and_eq_or_eq_and_eq hlink with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact ⟨by rw [ht], by rw [hh, ← hqu_u₁]⟩
          · exact ⟨by rw [ht, ← hqu_u₁], by rw [hh]⟩
        let g₁₂ : E(G₁) → ZMod 2 := fun e ↦
          if h : e.1 ∈ S then 0 else g₂₂ ⟨e.1, by rw [edgeSet_contractEdges]; exact ⟨e.2, h⟩⟩
        have hg₁₂_flow : o₁.IsFlow g₁₂ :=
          isFlow_extend_zero_on_fiber o₁ S u₂ hS_fiber g₂₂ hg₂₂_flow hg₂_zero
        have hg₁₂_qu_u₁ : ∀ e : E(G₁), (G₁.Inc e.1 qu ∨ G₁.Inc e.1 u₁) → g₁₂ e = 0 := by
          intro e he_inc
          dsimp [g₁₂]
          split_ifs with heS
          · rfl
          · let e' : E(G₂) := ⟨e.1, (G₁.edgeSet_contractEdges S).symm ▸ ⟨e.2, heS⟩⟩
            apply hg₂_zero e'
            have hqu_u₁ : G₁.contractProj S qu = G₁.contractProj S u₁ :=
              contractProj_eq_of_isLink (Set.mem_insert _ _) (hS_par e₁.1 (Set.mem_insert _ _))
            rcases he_inc with ⟨y, hy⟩ | ⟨y, hy⟩
            · refine ⟨G₁.contractProj S y, ?_⟩
              rw [contractEdges_isLink]
              exact ⟨qu, y, hy, heS, rfl, rfl⟩
            · refine ⟨G₁.contractProj S y, ?_⟩
              rw [contractEdges_isLink]
              exact ⟨u₁, y, hy, heS, hqu_u₁.symm, rfl⟩
        obtain ⟨f₃, hf₃_flow, hf₃_eq⟩ :=
          Orientation.exists_flow_extension_contractEdges o EH g₁₃ hg₁₃_flow
        have hEH_fiber : ∀ e : E(G), e.1 ∈ EH →
            G.contractProj EH (o.tail e).1 = u₁ ∧ G.contractProj EH (o.head e).1 = u₁ := by
          intro e heEH
          have hmem_support : ∀ {a b : α} (q : G.Walk a b), (∀ f ∈ q.edges, f ∈ EH) →
              a = x₁ → ∀ z, (∃ w, G.IsLink e.1 z w ∧ e.1 ∈ q.edges) →
              G.contractProj EH z = u₁ := by
            intro a b q hq ha z ⟨w, hzw, heq⟩
            have hz_supp : z ∈ q.support := q.mem_support_of_isLink_of_mem_edges hzw heq
            have hsub : ∀ f ∈ (q.takeUntil z hz_supp).edges, f ∈ E(G.restrict EH) := fun f hf ↦
              ⟨(q.takeUntil z hz_supp).edges_subset_edgeSet hf,
                hq f (q.edges_takeUntil_subset_edges hz_supp hf)⟩
            have hreach_q : (G.restrict EH).Reachable a z :=
              ((q.takeUntil z hz_supp).transfer restrict_le hsub).reachable
                (ha ▸ hlink₁.right_mem)
            have hreach_x₁ : (G.restrict EH).Reachable x₁ z := ha ▸ hreach_q
            exact ((G.contractProj_eq_iff_reachable_restrict hlink₁.right_mem).mpr hreach_x₁).symm
          have hproj_end : ∀ z, G.Inc e.1 z → G.contractProj EH z = u₁ := by
            intro z ⟨w, hzw⟩
            rcases heEH with he1 | he2
            · exact hmem_support P₁ (fun _ h ↦ Or.inl h) rfl z ⟨w, hzw, he1⟩
            · exact hmem_support P₂ (fun _ h ↦ Or.inr h) rfl z ⟨w, hzw, he2⟩
          exact ⟨hproj_end _ (o.tail_inc e), hproj_end _ (o.head_inc e)⟩
        let f₂_ext : E(G) → ZMod 2 := fun e ↦
          if h : e.1 ∈ EH then 0 else g₁₂ ⟨e.1, by rw [edgeSet_contractEdges]; exact ⟨e.2, h⟩⟩
        have hf₂_ext_flow : o.IsFlow f₂_ext :=
          isFlow_extend_zero_on_fiber o EH u₁ hEH_fiber g₁₂ hg₁₂_flow
            (fun e he ↦ hg₁₂_qu_u₁ e (Or.inr he))
        let f₂_cyc : E(G) → ZMod 2 := fun e ↦ if e.1 ∈ EH then 1 else 0
        have hf₂_cyc_flow : o.IsFlow f₂_cyc :=
          isFlow_zmod2_of_two_edge_disjoint_paths o P₁ P₂ hP₁_path hP₂_path hP₁₂_disj
        let f₂ : E(G) → ZMod 2 := f₂_ext + f₂_cyc
        have hf₂_flow : o.IsFlow f₂ := hf₂_ext_flow.add hf₂_cyc_flow
        refine ⟨f₂, f₃, (Orientation.isNowhereZeroFlow_prod_iff o _ _).mpr
          ⟨hf₂_flow, hf₃_flow, fun e ↦ ?_⟩, fun e heu ↦ ?_⟩
        · by_cases heEH : e.1 ∈ EH
          · left
            change f₂_ext e + f₂_cyc e ≠ 0
            dsimp [f₂_ext, f₂_cyc]
            simp [heEH]
          · have heG₁ : e.1 ∈ E(G₁) := (G.edgeSet_contractEdges EH).symm ▸ ⟨e.2, heEH⟩
            let e' : E(G₁) := ⟨e.1, heG₁⟩
            by_cases heS : e.1 ∈ S
            · right
              have hval : f₃ e = g₁₃ e' := hf₃_eq e'
              rw [hval]
              exact hg₁₃_S e' heS
            · have heG₂ : e.1 ∈ E(G₂) := (G₁.edgeSet_contractEdges S).symm ▸ ⟨heG₁, heS⟩
              let e'' : E(G₂) := ⟨e.1, heG₂⟩
              rcases hg₂_or e'' with h2 | h3
              · left
                have h1 : f₂_ext e = g₂₂ e'' := by
                  dsimp [f₂_ext, g₁₂]
                  simp [heEH, heS, e'']
                have h0 : f₂_cyc e = 0 := by dsimp [f₂_cyc]; simp [heEH]
                change f₂_ext e + f₂_cyc e ≠ 0
                rw [h1, h0, add_zero]
                exact h2
              · right
                have h1 : f₃ e = g₁₃ e' := hf₃_eq e'
                have h2 : g₁₃ e' = g₂₃ e'' := hg₁₃_eq e''
                rw [h1, h2]
                exact h3
        · have henotEH : e.1 ∉ EH := fun h ↦ hEH_not_u e.1 h heu
          have heG₁ : e.1 ∈ E(G₁) := (G.edgeSet_contractEdges EH).symm ▸ ⟨e.2, henotEH⟩
          let e' : E(G₁) := ⟨e.1, heG₁⟩
          have hinc_qu : G₁.Inc e'.1 qu := by
            obtain ⟨y, hy⟩ := heu
            refine ⟨G.contractProj EH y, ?_⟩
            rw [contractEdges_isLink]
            exact ⟨u, y, hy, henotEH, rfl, rfl⟩
          have hg12_0 : g₁₂ e' = 0 := hg₁₂_qu_u₁ e' (Or.inl hinc_qu)
          have h1 : f₂_ext e = 0 := by dsimp [f₂_ext]; simp [henotEH, hg12_0, e']
          have h0 : f₂_cyc e = 0 := by dsimp [f₂_cyc]; simp [henotEH]
          change f₂_ext e + f₂_cyc e = 0
          rw [h1, h0, add_zero]

/-- **Theorem 2 (`\label{main}`, DeVos--Nurse)**: every finite `2`-edge-connected multigraph `G`
with orientation `o` and distinguished vertex `u ∈ V(G)` admits a nowhere-zero
`(ZMod 2 × ZMod 3)`-flow `(f₂, f₃)` whose `ZMod 2` component vanishes on every edge incident to
`u`. -/
theorem Orientation.exists_nowhereZeroFlow_zmod2_zmod3_zero_inc {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.IsEdgeConnected 2) (o : G.Orientation) {u : α} (hu : u ∈ V(G)) :
    ∃ (f₂ : E(G) → ZMod 2) (f₃ : E(G) → ZMod 3),
      o.IsNowhereZeroFlow (fun e ↦ (f₂ e, f₃ e)) ∧
      ∀ e : E(G), G.Inc e.1 u → f₂ e = 0 :=
  exists_nowhereZeroFlow_zmod2_zmod3_zero_inc_aux V(G).ncard G rfl hG o hu

/-- **Seymour's 6-Flow Theorem (Theorem 1, $\mathbb{Z}_2 \times \mathbb{Z}_3$-flow form)**:
every finite `2`-edge-connected multigraph `G` with orientation `o` admits a nowhere-zero
`(ZMod 2 × ZMod 3)`-flow. -/
theorem Orientation.exists_nowhereZeroFlow_zmod2_zmod3 {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.IsEdgeConnected 2) (o : G.Orientation) :
    ∃ f : E(G) → ZMod 2 × ZMod 3, o.IsNowhereZeroFlow f := by
  by_cases hne : V(G).Nonempty
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨f₂, f₃, hf, _⟩ := Orientation.exists_nowhereZeroFlow_zmod2_zmod3_zero_inc G hG o hu
    exact ⟨fun e ↦ (f₂ e, f₃ e), hf⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ (0, 1), (o.isNowhereZeroFlow_def _).mpr ⟨(o.isFlow_def _).mpr fun v ↦ ?_,
      fun e ↦ ?_⟩⟩
    · exact False.elim (Set.notMem_empty v.1 (hne ▸ v.2))
    · obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
      exact False.elim (Set.notMem_empty x (hne ▸ hxy.left_mem))

/-- **Seymour's 6-Flow Theorem ($\mathbb{Z}_6$-flow form)**: every finite `2`-edge-connected
multigraph `G` with orientation `o` admits a nowhere-zero `ZMod 6`-flow, via the Chinese
Remainder isomorphism `ZMod 2 × ZMod 3 ≃+* ZMod 6`. -/
theorem Orientation.exists_nowhereZeroFlow_zmod6 {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.IsEdgeConnected 2) (o : G.Orientation) :
    ∃ f : E(G) → ZMod 6, o.IsNowhereZeroFlow f := by
  obtain ⟨g, hg⟩ := Orientation.exists_nowhereZeroFlow_zmod2_zmod3 G hG o
  have hcop : Nat.Coprime 2 3 := by decide
  let e : ZMod 2 × ZMod 3 ≃+* ZMod 6 := (ZMod.chineseRemainder hcop).symm
  let φ : ZMod 2 × ZMod 3 →+ ZMod 6 := e.toAddEquiv.toAddMonoidHom
  have hgnz := (o.isNowhereZeroFlow_def g).mp hg
  refine ⟨φ ∘ g, (o.isNowhereZeroFlow_def _).mpr ⟨hgnz.1.map φ, fun x ↦ ?_⟩⟩
  simpa [φ] using (map_ne_zero_iff φ e.toAddEquiv.injective).mpr (hgnz.2 x)

/-- **Seymour's 6-Flow Theorem (integer `6`-flow form)**: every finite `2`-edge-connected
multigraph `G` with orientation `o` admits a nowhere-zero integer `6`-flow, obtained by lifting a
nowhere-zero `ZMod 6`-flow via Tutte's lifting theorem. -/
theorem Orientation.exists_isIntKFlow_six {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.IsEdgeConnected 2) (o : G.Orientation) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 6 F := by
  obtain ⟨f, hf⟩ := Orientation.exists_nowhereZeroFlow_zmod6 G hG o
  obtain ⟨F, hF⟩ := o.exists_intLift (by decide : 2 ≤ 6) hf
  exact ⟨F, hF.isIntKFlow⟩

end MainTheorems

section Witnesses

/-- Intended-domain non-vacuity witness: the `3`-vertex loopless cycle multigraph `K₃` (on
`Fin 3`) is nontrivial, `2`-edge-connected, satisfies every hypothesis of Theorem 2
(`exists_nowhereZeroFlow_zmod2_zmod3_zero_inc`), and admits an explicit nowhere-zero
`(ZMod 2 × ZMod 3)`-flow with `ZMod 2` coordinate zero at vertex `0` as well as an integer
`6`-flow. -/
theorem exists_nontrivial_isEdgeConnected_two_and_flow_zero_inc :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (o : G.Orientation) (u : Fin 3),
      V(G).Nontrivial ∧ G.Loopless ∧ G.IsEdgeConnected 2 ∧ u ∈ V(G) ∧
      ∃ (f₂ : E(G) → ZMod 2) (f₃ : E(G) → ZMod 3),
        o.IsNowhereZeroFlow (fun e ↦ (f₂ e, f₃ e)) ∧
        (∀ e : E(G), G.Inc e.1 u → f₂ e = 0) ∧
        ∃ F : E(G) → ℤ, o.IsIntKFlow 6 F := by
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hV : V(G).Nontrivial := ⟨0, by simp [G], 1, by simp [G], by decide⟩
  have hloop : G.Loopless := ⟨fun e x hx ↦ by simp [G] at hx⟩
  have hconn : G.IsEdgeConnected 2 := by
    rw [isEdgeConnected_two_iff_forall_reachable_and_forall_not_isBridge]
    refine ⟨fun x _ y _ ↦ ?_, fun e he ↦ ?_⟩
    · by_cases hxy : x = y
      · subst hxy; exact Graph.Reachable.refl (by simp [G])
      · exact IsLink.reachable (e := s(x, y)) (by simpa [G] using hxy)
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
      have hne : x ≠ y := hxy.ne
      obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
        fin_cases x <;> fin_cases y <;> decide
      have hx_z : G.IsLink s(x, z) x z := by simpa [G] using hzx.symm
      have hz_y : G.IsLink s(z, y) z y := by simpa [G] using hzy
      have hne1 : s(x, z) ≠ e := fun h ↦ by
        have h1 : G.IsLink s(x, z) x y := h ▸ hxy
        exact hzy (h1.right_unique hx_z).symm
      have hne2 : s(z, y) ≠ e := fun h ↦ by
        have h1 : G.IsLink s(z, y) x y := h ▸ hxy
        exact hzx (h1.left_unique hz_y).symm
      have hreach : (G.deleteEdges {e}).Reachable x y :=
        (IsLink.reachable (e := s(x, z)) (by rw [deleteEdges_isLink]; exact ⟨hx_z, hne1⟩)).trans
          (IsLink.reachable (e := s(z, y)) (by rw [deleteEdges_isLink]; exact ⟨hz_y, hne2⟩))
      exact he.not_reachable_deleteEdges hxy hreach
  let o := Graph.Orientation.ofEdgeEnds G
  obtain ⟨f₂, f₃, hf, hzero⟩ :=
    Orientation.exists_nowhereZeroFlow_zmod2_zmod3_zero_inc G hconn o (by simp [G])
  obtain ⟨F, hF⟩ := Orientation.exists_isIntKFlow_six G hconn o
  exact ⟨G, o, 0, hV, hloop, hconn, by simp [G], f₂, f₃, hf, hzero, F, hF⟩

/-- Sharpness counterexample: if a finite multigraph `G` has a bridge `e` (`¬ G.IsEdgeConnected 2`),
then for every orientation `o` and every abelian group `A`, `G` has NO nowhere-zero `A`-flow.
Hence the `2`-edge-connectivity hypothesis in Theorems 1 and 2 cannot be weakened. -/
theorem not_exists_nowhereZeroFlow_of_isBridge {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {A : Type*}
    [AddCommGroup A] (o : G.Orientation) {e : β} (he : G.IsBridge e)
    (f : E(G) → A) (hf : o.IsNowhereZeroFlow f) : False := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  obtain ⟨X, hX⟩ := isEdgeCut_iff.mp he.isEdgeCut_singleton
  have heE : e ∈ E(G) := he.mem_edgeSet
  have hfnz := (o.isNowhereZeroFlow_def f).mp hf
  have hflow := (o.isFlow_def f).mp hfnz.1
  have hsum_zero : ∑ v : V(G) with v.1 ∈ X, o.boundary f v = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ hflow v
  have hsum_cut : (∑ v : V(G) with v.1 ∈ X, o.boundary f v) =
      if (o.head ⟨e, heE⟩).1 ∈ X ∧ (o.tail ⟨e, heE⟩).1 ∉ X then f ⟨e, heE⟩
      else -f ⟨e, heE⟩ := by
    obtain ⟨x, y, hxy, hxX, hyX⟩ := mem_edgeCut_iff.mp (hX ▸ Set.mem_singleton e)
    have hends : ((o.tail ⟨e, heE⟩).1 ∈ X ∧ (o.head ⟨e, heE⟩).1 ∉ X) ∨
        ((o.head ⟨e, heE⟩).1 ∈ X ∧ (o.tail ⟨e, heE⟩).1 ∉ X) := by
      rcases (o.isLink ⟨e, heE⟩).eq_and_eq_or_eq_and_eq hxy with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨ht ▸ hxX, hh ▸ hyX⟩
      · exact Or.inr ⟨hh ▸ hxX, ht ▸ hyX⟩
    simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter]
    have hhead :
        (∑ v : V(G), if v.1 ∈ X then ∑ e' : E(G), if o.head e' = v then f e' else 0 else 0) =
        ∑ e' : E(G), if (o.head e').1 ∈ X then f e' else 0 := by
      calc (∑ v : V(G), if v.1 ∈ X then ∑ e' : E(G), if o.head e' = v then f e' else 0 else 0)
          = ∑ v : V(G), ∑ e' : E(G), if v.1 ∈ X ∧ o.head e' = v then f e' else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v.1 ∈ X <;> simp [hv]
        _ = ∑ e' : E(G), ∑ v : V(G), if v.1 ∈ X ∧ o.head e' = v then f e' else 0 :=
            Finset.sum_comm
        _ = ∑ e' : E(G), if (o.head e').1 ∈ X then f e' else 0 := by
            refine Finset.sum_congr rfl fun e' _ ↦ ?_
            rw [Finset.sum_eq_single (o.head e')]
            · simp
            · intro v _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
    have htail :
        (∑ v : V(G), if v.1 ∈ X then ∑ e' : E(G), if o.tail e' = v then f e' else 0 else 0) =
        ∑ e' : E(G), if (o.tail e').1 ∈ X then f e' else 0 := by
      calc (∑ v : V(G), if v.1 ∈ X then ∑ e' : E(G), if o.tail e' = v then f e' else 0 else 0)
          = ∑ v : V(G), ∑ e' : E(G), if v.1 ∈ X ∧ o.tail e' = v then f e' else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v.1 ∈ X <;> simp [hv]
        _ = ∑ e' : E(G), ∑ v : V(G), if v.1 ∈ X ∧ o.tail e' = v then f e' else 0 :=
            Finset.sum_comm
        _ = ∑ e' : E(G), if (o.tail e').1 ∈ X then f e' else 0 := by
            refine Finset.sum_congr rfl fun e' _ ↦ ?_
            rw [Finset.sum_eq_single (o.tail e')]
            · simp
            · intro v _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hhead, htail, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨e, heE⟩]
    · rcases hends with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · have hnot : ¬ ((o.head ⟨e, heE⟩).1 ∈ X ∧ (o.tail ⟨e, heE⟩).1 ∉ X) :=
          fun ⟨h1, _⟩ ↦ hh h1
        simp [ht, hh]
      · simp [hh, ht]
    · intro e' _ hne
      have he'not : e'.1 ∉ G.edgeCut X := by
        rw [hX, Set.mem_singleton_iff]
        exact fun h ↦ hne (Subtype.ext h)
      by_cases ht : (o.tail e').1 ∈ X <;> by_cases hh : (o.head e').1 ∈ X
      · simp [ht, hh]
      · exfalso
        exact he'not (mem_edgeCut_iff.mpr ⟨_, _, o.isLink e', ht, hh⟩)
      · exfalso
        exact he'not (mem_edgeCut_iff.mpr ⟨_, _, (o.isLink e').symm, hh, ht⟩)
      · simp [ht, hh]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_cut] at hsum_zero
  split_ifs at hsum_zero
  · exact hfnz.2 ⟨e, heE⟩ hsum_zero
  · exact hfnz.2 ⟨e, heE⟩ (neg_eq_zero.mp hsum_zero)

end Witnesses

end Papers.arxiv_2307_04768

