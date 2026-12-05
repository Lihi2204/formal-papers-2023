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

public import Papers.arxiv_2310_15650.Biconnected
public import Papers.arxiv_2310_15650.ComponentDecomp

/-!
# Section 3 Preliminaries: Component Sums, Claim 1, and Claim 2

This module formalizes the Section 3 structural lemmas (`Claim 1` and `Claim 2`) of Xinxin Ma and
Hongliang Lu, *A characterization on orientations of graphs avoiding given lists on out-degrees*
(`arXiv:2310.15650v1`):

* `minkowskiSum_stepTwo`: Minkowski sum of step-2 arithmetic progressions
  `{k ∈ [a_i, b_i] | k % 2 = a_i % 2}`.
* `degree_eq_sum_incEdgeCount`: partition of `G.degree x` across the components of `G - x`.
* `claim1_on_subgraph`, `claim1_parity` (`Claim 1`, `L241-251`): along any parity-trace prefix,
  every feasible vertex in `V^1_j` has odd outdegree and every feasible vertex in `V^2_j` has even
  outdegree.
* `claim2_cut_vertex` (`Claim 2`, `L260-272`): any nonempty vertex subset `U ⊆ V(G)` in a finite
  connected graph contains a vertex `x` such that all components of `G - x` except possibly one are
  disjoint from `U`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Claim 1 (`L241-251`): `claim1_on_subgraph`, `claim1_parity`.
* Claim 2 (`L260-272`): `claim2_cut_vertex`.
* Component degree splitting (`L275-282`): `degree_eq_sum_incEdgeCount`,
  `compVerts_subset_compVerts_of_notMem`, `minkowskiSum_stepTwo`.

## Formalization Notes

None.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section Section3Helpers

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- If `x_r ∈ V(C)` for a component `C` of `G - x_i` in a connected graph `G`, then any component
`C'` of `G - x_r` avoiding `x_i` satisfies `V(C') ⊆ V(C)`. -/
theorem compVerts_subset_compVerts_of_notMem (hG : G.Connected) {x_i x_r : V(G)}
    {C : (G.deleteVerts {x_i.1}).ConnectedComponent}
    {C' : (G.deleteVerts {x_r.1}).ConnectedComponent}
    (hx_rC : x_r.1 ∈ V(C.1)) (hx_i_not : x_i.1 ∉ V(C'.1)) :
    V(C'.1) ⊆ V(C.1) := by
  obtain ⟨e, y, hyC', he⟩ := exists_isLink_center_component hG x_r C'
  have hy_ne : y ≠ x_i.1 := fun h ↦ hx_i_not (h ▸ hyC')
  have hy_ins : y ∈ insert x_i.1 V(C.1) :=
    mem_insert_of_mem_component_of_isLink x_i.1 C hx_rC he
  have hyC : y ∈ V(C.1) := hy_ins.resolve_left hy_ne
  intro z hzC'
  refine (C'.property.connected.reachable hyC' hzC').elim fun p ↦ ?_
  have h1 : C'.1 ≤ G := C'.property.le.trans Graph.deleteVerts_le
  let pG : G.Walk y z := p.mapLe h1
  have havoid : ∀ w ∈ pG.support, w ∉ ({x_i.1} : Set α) := by
    intro w hw hwx
    rw [Set.mem_singleton_iff] at hwx
    have hwp : w ∈ p.support := by simpa [pG] using hw
    have hwC' : w ∈ V(C'.1) := p.support_subset_vertexSet hyC' w hwp
    exact hx_i_not (hwx ▸ hwC')
  have hreach_del : (G.deleteVerts {x_i.1}).Reachable y z :=
    Graph.reachable_deleteVerts_iff_exists_walk.mpr
      ⟨pG, h1.vertexSet_mono hyC', havoid⟩
  exact C.property.isClosedSubgraph.mem_vertexSet_of_reachable hyC hreach_del

/-- Finite Minkowski sum of step-2 arithmetic progressions `{k ∈ [a i, b i] | k % 2 = a i % 2}`.
-/
theorem minkowskiSum_stepTwo {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) (S : ι → Set ℕ)
    (hle : ∀ i ∈ s, a i ≤ b i) (hpar : ∀ i ∈ s, (b i - a i) % 2 = 0)
    (hS : ∀ i ∈ s, S i = {k ∈ Set.Icc (a i) (b i) | k % 2 = a i % 2}) :
    {k : ℕ | ∃ f : ι → ℕ, (∀ i ∈ s, f i ∈ S i) ∧ k = ∑ i ∈ s, f i} =
      {k ∈ Set.Icc (∑ i ∈ s, a i) (∑ i ∈ s, b i) | k % 2 = (∑ i ∈ s, a i) % 2} := by
  classical
  have hsum_le : ∀ t : Finset ι, (∀ i ∈ t, a i ≤ b i) → ∑ i ∈ t, a i ≤ ∑ i ∈ t, b i :=
    fun t ht ↦ Finset.sum_le_sum ht
  have hsum_par : ∀ t : Finset ι, (∀ i ∈ t, a i ≤ b i) → (∀ i ∈ t, (b i - a i) % 2 = 0) →
      (∑ i ∈ t, b i - ∑ i ∈ t, a i) % 2 = 0 := by
    intro t ht1 ht2
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have h1 := Finset.sum_le_sum (fun j hj ↦ ht1 j (Finset.mem_insert_of_mem hj))
      have h2 := ht1 i (Finset.mem_insert_self i t)
      have h3 := ht2 i (Finset.mem_insert_self i t)
      have h4 := ih (fun j hj ↦ ht1 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ht2 j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      omega
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      Finset.sum_empty, Set.mem_Icc, Nat.le_zero, Nat.zero_mod]
    constructor
    · rintro ⟨_, _, rfl⟩
      simp
    · rintro ⟨⟨_, hk0⟩, _⟩
      exact ⟨fun _ ↦ 0, fun _ ↦ trivial, hk0⟩
  | @insert i t hi ih =>
    have hle_t : ∀ j ∈ t, a j ≤ b j := fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)
    have hpar_t : ∀ j ∈ t, (b j - a j) % 2 = 0 := fun j hj ↦ hpar j (Finset.mem_insert_of_mem hj)
    have hS_t : ∀ j ∈ t, S j = {k ∈ Set.Icc (a j) (b j) | k % 2 = a j % 2} :=
      fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
    have ih' := ih hle_t hpar_t hS_t
    have hAB_le : ∑ j ∈ t, a j ≤ ∑ j ∈ t, b j := hsum_le t hle_t
    have hAB_par : (∑ j ∈ t, b j - ∑ j ∈ t, a j) % 2 = 0 := hsum_par t hle_t hpar_t
    have hai_le := hle i (Finset.mem_insert_self i t)
    have hai_par := hpar i (Finset.mem_insert_self i t)
    have hSi := hS i (Finset.mem_insert_self i t)
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hfi : f i ∈ S i := hf i (Finset.mem_insert_self i t)
      rw [hSi] at hfi
      have hft : ∑ j ∈ t, f j ∈ {m : ℕ | ∃ g : ι → ℕ, (∀ j ∈ t, g j ∈ S j) ∧
          m = ∑ j ∈ t, g j} :=
        ⟨f, fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), rfl⟩
      rw [ih'] at hft
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hfi hft
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨hk_lo, hk_hi⟩, hk_par⟩
      rw [Finset.sum_insert hi] at hk_lo hk_hi hk_par
      let A := ∑ j ∈ t, a j
      let B := ∑ j ∈ t, b j
      by_cases hsplit : k ≤ a i + B
      · have hy_mem : k - a i ∈ {m ∈ Set.Icc A B | m % 2 = A % 2} := by
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [← ih'] at hy_mem
        obtain ⟨g, hg, hgy⟩ := hy_mem
        refine ⟨Function.update g i (a i), ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj_t
          · rw [Function.update_self, hSi]
            exact ⟨⟨le_rfl, hai_le⟩, rfl⟩
          · have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj_t)
            rw [Function.update_of_ne hji]
            exact hg j hj_t
        · rw [Finset.sum_insert hi, Function.update_self]
          have hsum_upd : ∑ j ∈ t, Function.update g i (a i) j = ∑ j ∈ t, g j :=
            Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj)) (a i) g
          rw [hsum_upd, ← hgy]
          omega
      · have hy_mem : B ∈ {m ∈ Set.Icc A B | m % 2 = A % 2} := by
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          exact ⟨⟨hAB_le, le_rfl⟩, by omega⟩
        rw [← ih'] at hy_mem
        obtain ⟨g, hg, hgB⟩ := hy_mem
        refine ⟨Function.update g i (k - B), ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj_t
          · rw [Function.update_self, hSi]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj_t)
            rw [Function.update_of_ne hji]
            exact hg j hj_t
        · rw [Finset.sum_insert hi, Function.update_self]
          have hsum_upd : ∑ j ∈ t, Function.update g i (k - B) j = ∑ j ∈ t, g j :=
            Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj)) (k - B) g
          rw [hsum_upd, ← hgB]
          omega

/-- Partition of `G.degree x.1` over connected components `C` of `G - x`. -/
theorem degree_eq_sum_incEdgeCount [G.Loopless] [Finite E(G)] (x : V(G))
    [Fintype (G.deleteVerts {x.1}).ConnectedComponent] :
    G.degree x.1 =
      ∑ C : (G.deleteVerts {x.1}).ConnectedComponent, incEdgeCount G x.1 V(C.1) := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdeg : G.degree x.1 = (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 x.1).card := by
    rw [G.degree_eq_incidenceCount, Graph.incidenceCount_def]
    symm
    rw [← Set.ncard_coe_finset]
    have hset : ((Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 x.1 : Finset E(G)) : Set E(G)) =
        Subtype.val ⁻¹' G.incidenceSet x.1 := by
      ext e
      simp [Graph.mem_incidenceSet]
    rw [hset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    exact Set.image_preimage_eq_iff.mpr fun e he ↦ ⟨⟨e, he.edge_mem⟩, rfl⟩
  have hcomp : ∀ C : (G.deleteVerts {x.1}).ConnectedComponent,
      incEdgeCount G x.1 V(C.1) =
        (Finset.univ.filter fun e : E(G) ↦ ∃ y ∈ V(C.1), G.IsLink e.1 x.1 y).card := by
    intro C
    rw [incEdgeCount_def, ← Set.ncard_coe_finset]
    have hset : ((Finset.univ.filter fun e : E(G) ↦
        ∃ y ∈ V(C.1), G.IsLink e.1 x.1 y : Finset E(G)) : Set E(G)) =
        Subtype.val ⁻¹' {e : β | ∃ y ∈ V(C.1), G.IsLink e x.1 y} := by
      ext e
      simp
    rw [hset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    have himg : Subtype.val '' (Subtype.val ⁻¹' {e : β | ∃ y ∈ V(C.1), G.IsLink e x.1 y}) =
        {e : β | ∃ y ∈ V(C.1), G.IsLink e x.1 y} :=
      Set.image_preimage_eq_iff.mpr fun e ⟨_, _, he⟩ ↦ ⟨⟨e, he.edge_mem⟩, rfl⟩
    rw [himg]
  simp_rw [hcomp]
  rw [hdeg, ← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy⟩
      have hyx : y ≠ x.1 := hy.ne.symm
      have hy_del : y ∈ V(G.deleteVerts {x.1}) := by
        simp [Graph.vertexSet_deleteVerts, hy.right_mem, hyx]
      exact ⟨(G.deleteVerts {x.1}).connectedComponentOf y hy_del,
        y, Graph.mem_vertexSet_connectedComponentOf_self hy_del, hy⟩
    · rintro ⟨_, y, _, hy⟩
      exact ⟨y, hy⟩
  · intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    obtain ⟨y₁, hy₁, h1⟩ := he₁.2
    obtain ⟨y₂, hy₂, h2⟩ := he₂.2
    rcases IsLink.eq_and_eq_or_eq_and_eq h1 h2 with ⟨_, rfl⟩ | ⟨_, hxy⟩
    · exact hne (C₁.eq_of_mem_of_mem hy₁ hy₂)
    · exact absurd (hxy ▸ h1) (G.not_isLoopAt e.1 x.1)

end Section3Helpers

section Claim1Section

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma natCard_subtype_eq_card_filter {γ : Type*} [Fintype γ] (P : γ → Prop)
    [DecidablePred P] : Nat.card {x : γ // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Claim 1** (subgraph-localized form): along any parity-trace prefix `steps`, if `B ≤ G`
contains all vertices and incident edges of `D ⊆ V(G)` (and every covered component of `x_r ∈ D`),
and `oB : B.Orientation` is feasible on `D`, then `oB.outdegree` is odd on `D ∩ V^1_j` and even on
`D ∩ V^2_j` for all `j ≤ steps.length`. -/
theorem claim1_on_subgraph [G.Loopless] [Finite V(G)]
    {H : V(G) → Set ℕ} (B : Graph α β) [Fintype E(B)] (hBG : B ≤ G) (D : Set V(G))
    (hDV : ∀ v ∈ D, v.1 ∈ V(B))
    (hD_links : ∀ y : V(G), y ∈ D → ∀ e z, G.IsLink e y.1 z → B.IsLink e y.1 z)
    (oB : B.Orientation) (hoB : ∀ v (hv : v ∈ D), oB.outdegree ⟨v.1, hDV v hv⟩ ∈ H v)
    (steps : List (V(G) × Bool))
    (hnodup : (steps.map Prod.fst).Nodup)
    (hfres : ∀ v ∈ steps.map Prod.fst, v ∉ V1Init G H ∪ V2Init G H)
    (hstep_par : ∀ (i : ℕ) (hi : i < steps.length),
      let prev := traceSets (V1Init G H) (V2Init G H) (steps.take i)
      let l := lowerCount G prev.1 prev.2 steps[i].1
      let u := upperBound G prev.1 prev.2 steps[i].1
      ∀ m ∈ Set.Icc l u ∩ H steps[i].1, if steps[i].2 then Odd m else Even m)
    (hD_closed : ∀ (i : ℕ) (_ : i < steps.length), steps[i].1 ∈ D →
      let prev := traceSets (V1Init G H) (V2Init G H) (steps.take i)
      ∀ C' : (G.deleteVerts {steps[i].1.1}).ConnectedComponent,
        CompInUnion G prev.1 prev.2 steps[i].1.1 C' → compVerts G steps[i].1.1 C' ⊆ D) :
    ∀ (j : ℕ), j ≤ steps.length →
      let p := traceSets (V1Init G H) (V2Init G H) (steps.take j)
      (∀ v (hv : v ∈ D), v ∈ p.1 → Odd (oB.outdegree ⟨v.1, hDV v hv⟩)) ∧
      (∀ v (hv : v ∈ D), v ∈ p.2 → Even (oB.outdegree ⟨v.1, hDV v hv⟩)) := by
  classical
  have hB_loopless : B.Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z (hz.mono hBG)⟩
  have hB_deg : ∀ y : V(G), y ∈ D → B.degree y.1 = G.degree y.1 := by
    intro y hyD
    have hinc : B.incidenceSet y.1 = G.incidenceSet y.1 := by
      ext e
      simp only [Graph.mem_incidenceSet]
      exact ⟨fun ⟨z, hlink⟩ ↦ ⟨z, hlink.mono hBG⟩, fun ⟨z, hlink⟩ ↦ ⟨z, hD_links y hyD e z hlink⟩⟩
    rw [B.degree_eq_incidenceCount, Graph.incidenceCount_def, hinc,
      G.degree_eq_incidenceCount, Graph.incidenceCount_def]
  intro j hj
  induction j with
  | zero =>
    simp only [List.take_zero, traceSets_nil]
    refine ⟨fun v hv hv1 ↦ ?_, fun v hv hv2 ↦ ?_⟩
    · rw [mem_V1Init, isOddSet_def] at hv1
      exact hv1.2 _ (hoB v hv)
    · rw [mem_V2Init, isEvenSet_def] at hv2
      exact hv2.2 _ (hoB v hv)
  | succ r ih =>
    have hr : r < steps.length := hj
    have ih_r := ih (Nat.le_of_lt hr)
    rw [List.take_succ_eq_append_getElem hr, traceSets_concat]
    dsimp only
    let prev := traceSets (V1Init G H) (V2Init G H) (steps.take r)
    let xr := steps[r].1
    let br := steps[r].2
    have hprev_disj : Disjoint prev.1 prev.2 := by
      refine traceSets_disjoint (V1Init G H) (V2Init G H) (steps.take r)
        (disjoint_V1Init_V2Init G H) ?_ ?_
      · rw [List.map_take]
        exact hnodup.sublist (List.take_sublist r _)
      · intro v hv
        rw [List.map_take] at hv
        exact hfres v (List.take_subset r _ hv)
    by_cases hxrD : xr ∈ D
    · have hfin_C : Finite (G.deleteVerts {xr.1}).ConnectedComponent := by
        have : Finite V(G.deleteVerts {xr.1}) :=
          Set.Finite.to_subtype ((Set.toFinite V(G)).subset Graph.deleteVerts_le.vertexSet_mono)
        infer_instance
      let _ : Fintype (G.deleteVerts {xr.1}).ConnectedComponent := Fintype.ofFinite _
      let xrB : V(B) := ⟨xr.1, hDV xr hxrD⟩
      let outC : (G.deleteVerts {xr.1}).ConnectedComponent → Finset E(B) := fun C' ↦
        Finset.univ.filter fun e : E(B) ↦ (oB.tail e).1 = xr.1 ∧ (oB.head e).1 ∈ V(C'.1)
      let inC : (G.deleteVerts {xr.1}).ConnectedComponent → Finset E(B) := fun C' ↦
        Finset.univ.filter fun e : E(B) ↦ (oB.head e).1 = xr.1 ∧ (oB.tail e).1 ∈ V(C'.1)
      have hC_sum_par : ∀ C' : (G.deleteVerts {xr.1}).ConnectedComponent,
          CompInUnion G prev.1 prev.2 xr.1 C' →
          (outC C').card + (inC C').card = incEdgeCount G xr.1 V(C'.1) ∧
          ((inC C').card + edgeCountInduced G V(C'.1) ≡
            (compVerts G xr.1 C' ∩ prev.1).ncard [MOD 2]) ∧
          ((outC C').card + (compVerts G xr.1 C' ∩ prev.1).ncard ≡
            edgeCountInduced G V(C'.1) + incEdgeCount G xr.1 V(C'.1) [MOD 2]) := by
        intro C' hcomp
        have hC'subD : compVerts G xr.1 C' ⊆ D := hD_closed r hr hxrD C' hcomp
        have hC'V : V(C'.1) ⊆ V(G) := fun _ hv ↦
          Graph.deleteVerts_le.vertexSet_mono (C'.property.le.vertexSet_mono hv)
        have hinc_card : (outC C').card + (inC C').card = incEdgeCount G xr.1 V(C'.1) := by
          have hdisj_oi : Disjoint (outC C') (inC C') := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rw [Finset.mem_filter] at he1 he2
            exact absurd he2.2.1
              (ne_of_mem_of_not_mem he1.2.2 (notMem_vertexSet_component xr.1 C'))
          rw [← Finset.card_union_of_disjoint hdisj_oi, incEdgeCount_def, ← Set.ncard_coe_finset]
          have hset : ((outC C' ∪ inC C' : Finset E(B)) : Set E(B)) =
              Subtype.val ⁻¹' {e : β | ∃ y ∈ V(C'.1), G.IsLink e xr.1 y} := by
            ext e
            simp only [Finset.mem_coe, Finset.mem_union, outC, inC, Finset.mem_filter,
              Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨ht, hh⟩ | ⟨hh, ht⟩)
              · have hlink := (oB.isLink e).mono hBG
                rw [ht] at hlink
                exact ⟨(oB.head e).1, hh, hlink⟩
              · have hlink := (oB.isLink e).symm.mono hBG
                rw [hh] at hlink
                exact ⟨(oB.tail e).1, ht, hlink⟩
            · rintro ⟨y, hyC', hlink⟩
              have he_B := (oB.isLink e).mono hBG
              rcases IsLink.eq_and_eq_or_eq_and_eq he_B hlink with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · exact Or.inl ⟨ht, hh ▸ hyC'⟩
              · exact Or.inr ⟨hh, ht ▸ hyC'⟩
          rw [hset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
          congr 1
          ext e
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨f, hf, rfl⟩; exact hf
          · rintro ⟨y, hyC', hlink⟩
            have hyD : (⟨y, hC'V hyC'⟩ : V(G)) ∈ D := hC'subD (mem_compVerts.mpr hyC')
            have hlinkB : B.IsLink e y xr.1 := hD_links ⟨y, hC'V hyC'⟩ hyD e xr.1 hlink.symm
            exact ⟨⟨e, hlinkB.edge_mem⟩, ⟨y, hyC', hlink⟩, rfl⟩
        have hV_fin : Finite V(C'.1) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hC'V)
        let _ : Fintype V(C'.1) := Fintype.ofFinite V(C'.1)
        have hout_sum :
            (∑ v : V(C'.1), oB.outdegree ⟨v.1, hDV ⟨v.1, hC'V v.2⟩
              (hC'subD (mem_compVerts.mpr v.2))⟩) =
            (inC C').card + edgeCountInduced G V(C'.1) := by
          have heach : ∀ v : V(C'.1),
              oB.outdegree ⟨v.1, hDV ⟨v.1, hC'V v.2⟩ (hC'subD (mem_compVerts.mpr v.2))⟩ =
                (Finset.univ.filter fun e : E(B) ↦ (oB.tail e).1 = v.1).card := by
            intro v
            rw [oB.outdegree_def]
            congr 1
            ext e
            simp [Subtype.ext_iff]
          simp_rw [heach]
          rw [← Finset.card_biUnion]
          · let E_tail := Finset.univ.filter fun e : E(B) ↦ (oB.tail e).1 ∈ V(C'.1)
            let E_int := Finset.univ.filter fun e : E(B) ↦
              (oB.tail e).1 ∈ V(C'.1) ∧ (oB.head e).1 ∈ V(C'.1)
            have huniv_bi : Finset.univ.biUnion (fun v : V(C'.1) ↦
                Finset.univ.filter fun e : E(B) ↦ (oB.tail e).1 = v.1) = E_tail := by
              ext e
              simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, E_tail]
              exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.2, fun h ↦ ⟨⟨(oB.tail e).1, h⟩, rfl⟩⟩
            have hdisj_ie : Disjoint (inC C') E_int := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              rw [Finset.mem_filter] at he1 he2
              have hh := he2.2.2
              rw [he1.2.1] at hh
              exact notMem_vertexSet_component xr.1 C' hh
            have hsplit : E_tail = inC C' ∪ E_int := by
              ext e
              simp only [E_tail, inC, E_int, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and]
              constructor
              · intro ht
                have hins := mem_insert_of_mem_component_of_isLink xr.1 C' ht
                  ((oB.isLink e).mono hBG)
                rcases hins with hh | hh
                · exact Or.inl ⟨hh, ht⟩
                · exact Or.inr ⟨ht, hh⟩
              · rintro (⟨_, ht⟩ | ⟨ht, _⟩) <;> exact ht
            have hEint_card : E_int.card = edgeCountInduced G V(C'.1) := by
              rw [edgeCountInduced_def, ← Set.ncard_coe_finset]
              have hset : (E_int : Set E(B)) = Subtype.val ⁻¹' E(G.induce V(C'.1)) := by
                ext e
                simp only [Finset.mem_coe, E_int, Finset.mem_filter, Finset.mem_univ, true_and,
                  Set.mem_preimage, Graph.edgeSet_induce, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨ht, hh⟩
                  exact ⟨(oB.tail e).1, (oB.head e).1, (oB.isLink e).mono hBG, ht, hh⟩
                · rintro ⟨a, b, hab, ha, hb⟩
                  rcases IsLink.eq_and_eq_or_eq_and_eq ((oB.isLink e).mono hBG) hab with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨ha, hb⟩
                  · exact ⟨hb, ha⟩
              rw [hset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
              congr 1
              ext e
              simp only [Set.mem_image, Set.mem_preimage, Graph.edgeSet_induce, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨f, hf, rfl⟩; exact hf
              · rintro ⟨a, b, hab, ha, hb⟩
                have haD : (⟨a, hC'V ha⟩ : V(G)) ∈ D := hC'subD (mem_compVerts.mpr ha)
                have hlinkB : B.IsLink e a b := hD_links ⟨a, hC'V ha⟩ haD e b hab
                exact ⟨⟨e, hlinkB.edge_mem⟩, ⟨a, b, hab, ha, hb⟩, rfl⟩
            rw [huniv_bi, hsplit, Finset.card_union_of_disjoint hdisj_ie, hEint_card]
          · intro v₁ _ v₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e he1 he2
            rw [Finset.mem_filter] at he1 he2
            exact hne (Subtype.ext (he1.2.symm.trans he2.2))
        have hpar_V :
            (∑ v : V(C'.1), oB.outdegree ⟨v.1, hDV ⟨v.1, hC'V v.2⟩
              (hC'subD (mem_compVerts.mpr v.2))⟩) ≡
            (compVerts G xr.1 C' ∩ prev.1).ncard [MOD 2] := by
          have hcard_inter : (compVerts G xr.1 C' ∩ prev.1).ncard =
              ∑ v : V(C'.1), if (⟨v.1, hC'V v.2⟩ : V(G)) ∈ prev.1 then 1 else 0 := by
            have hfilt : ((Finset.univ.filter fun v : V(C'.1) ↦
                (⟨v.1, hC'V v.2⟩ : V(G)) ∈ prev.1 : Finset V(C'.1)) : Set V(C'.1)) =
                (fun v : V(C'.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ⁻¹'
                  (compVerts G xr.1 C' ∩ prev.1) := by
              ext v
              simp [mem_compVerts, v.2]
            have hinj : Function.Injective (fun v : V(C'.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) :=
              fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
            have himg : (fun v : V(C'.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ''
                ((fun v : V(C'.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ⁻¹'
                  (compVerts G xr.1 C' ∩ prev.1)) = compVerts G xr.1 C' ∩ prev.1 := by
              ext w
              simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, mem_compVerts]
              exact ⟨fun ⟨v, ⟨_, hw1⟩, hvw⟩ ↦ ⟨hvw ▸ v.2, hvw ▸ hw1⟩, fun ⟨hwC', hw1⟩ ↦
                ⟨⟨w.1, hwC'⟩, ⟨hwC', hw1⟩, Subtype.ext rfl⟩⟩
            have hnc : (Finset.univ.filter fun v : V(C'.1) ↦
                (⟨v.1, hC'V v.2⟩ : V(G)) ∈ prev.1).card =
                (compVerts G xr.1 C' ∩ prev.1).ncard := by
              rw [← Set.ncard_coe_finset, hfilt, ← Set.ncard_image_of_injective _ hinj, himg]
            rw [← hnc, Finset.card_filter]
          rw [Nat.ModEq, hcard_inter, Finset.sum_nat_mod, Finset.sum_nat_mod]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          let vG : V(G) := ⟨v.1, hC'V v.2⟩
          have hvD : vG ∈ D := hC'subD (mem_compVerts.mpr v.2)
          by_cases hv1 : vG ∈ prev.1
          · have hv1' : (⟨v.1, hC'V v.2⟩ : V(G)) ∈ prev.1 := hv1
            simp only [hv1', ↓reduceIte]
            rw [Nat.odd_iff.mp (ih_r.1 vG hvD hv1)]
          · have hv2 : vG ∈ prev.2 :=
              ((compInUnion_def _ _ _ _ _).mp hcomp (mem_compVerts.mpr v.2)).resolve_left hv1
            have hv1' : (⟨v.1, hC'V v.2⟩ : V(G)) ∉ prev.1 := hv1
            simp only [hv1', ↓reduceIte]
            rw [Nat.even_iff.mp (ih_r.2 vG hvD hv2)]
        refine ⟨hinc_card, ?_, ?_⟩
        · have h1 : (inC C').card + edgeCountInduced G V(C'.1) =
              ∑ v : V(C'.1), oB.outdegree ⟨v.1, hDV ⟨v.1, hC'V v.2⟩
                (hC'subD (mem_compVerts.mpr v.2))⟩ :=
            hout_sum.symm
          rw [Nat.ModEq, h1]
          exact hpar_V
        · rw [Nat.ModEq] at hpar_V ⊢
          omega
      let l := lowerCount G prev.1 prev.2 xr
      let t := upperDrop G prev.1 prev.2 xr
      let u := upperBound G prev.1 prev.2 xr
      have hl_le : l ≤ oB.outdegree xrB := by
        let P_low : (G.deleteVerts {xr.1}).ConnectedComponent → Prop := fun C' ↦
          CompInUnion G prev.1 prev.2 xr.1 C' ∧
            ¬ ((compVerts G xr.1 C' ∩ prev.1).ncard + edgeCountInduced G V(C'.1) ≡
              incEdgeCount G xr.1 V(C'.1) [MOD 2])
        let L_fin := Finset.univ.filter P_low
        have hl_eq : l = L_fin.card := by
          dsimp only [l]
          rw [lowerCount_def, natCard_subtype_eq_card_filter]
        have heach : ∀ C' ∈ L_fin, 1 ≤ (outC C').card := by
          intro C' hC'
          rw [Finset.mem_filter] at hC'
          have hpar3 := (hC_sum_par C' hC'.2.1).2.2
          have hne := hC'.2.2
          rw [Nat.ModEq] at hpar3 hne
          omega
        have hdisj : (L_fin : Set _).PairwiseDisjoint outC := by
          intro C₁ _ C₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          rw [Finset.mem_filter] at he1 he2
          exact hne (C₁.eq_of_mem_of_mem he1.2.2 he2.2.2)
        have hsub : L_fin.biUnion outC ⊆ Finset.univ.filter fun e : E(B) ↦ oB.tail e = xrB := by
          intro e he
          rw [Finset.mem_biUnion] at he
          obtain ⟨C', _, heC'⟩ := he
          rw [Finset.mem_filter] at heC' ⊢
          exact ⟨Finset.mem_univ _, Subtype.ext heC'.2.1⟩
        calc l = L_fin.card := hl_eq
          _ = ∑ _C' ∈ L_fin, 1 := by simp
          _ ≤ ∑ C' ∈ L_fin, (outC C').card := Finset.sum_le_sum heach
          _ = (L_fin.biUnion outC).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (Finset.univ.filter fun e : E(B) ↦ oB.tail e = xrB).card := Finset.card_le_card hsub
          _ = oB.outdegree xrB := (oB.outdegree_def xrB).symm
      have ht_le : t ≤ oB.indegree xrB := by
        let P_up : (G.deleteVerts {xr.1}).ConnectedComponent → Prop := fun C' ↦
          CompInUnion G prev.1 prev.2 xr.1 C' ∧
            ¬ ((compVerts G xr.1 C' ∩ prev.1).ncard ≡ edgeCountInduced G V(C'.1) [MOD 2])
        let T_fin := Finset.univ.filter P_up
        have ht_eq : t = T_fin.card := by
          dsimp only [t]
          rw [upperDrop_def, natCard_subtype_eq_card_filter]
        have heach : ∀ C' ∈ T_fin, 1 ≤ (inC C').card := by
          intro C' hC'
          rw [Finset.mem_filter] at hC'
          have hpar2 := (hC_sum_par C' hC'.2.1).2.1
          have hne := hC'.2.2
          rw [Nat.ModEq] at hpar2 hne
          omega
        have hdisj : (T_fin : Set _).PairwiseDisjoint inC := by
          intro C₁ _ C₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          rw [Finset.mem_filter] at he1 he2
          exact hne (C₁.eq_of_mem_of_mem he1.2.2 he2.2.2)
        have hsub : T_fin.biUnion inC ⊆ Finset.univ.filter fun e : E(B) ↦ oB.head e = xrB := by
          intro e he
          rw [Finset.mem_biUnion] at he
          obtain ⟨C', _, heC'⟩ := he
          rw [Finset.mem_filter] at heC' ⊢
          exact ⟨Finset.mem_univ _, Subtype.ext heC'.2.1⟩
        calc t = T_fin.card := ht_eq
          _ = ∑ _C' ∈ T_fin, 1 := by simp
          _ ≤ ∑ C' ∈ T_fin, (inC C').card := Finset.sum_le_sum heach
          _ = (T_fin.biUnion inC).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (Finset.univ.filter fun e : E(B) ↦ oB.head e = xrB).card := Finset.card_le_card hsub
          _ = oB.indegree xrB := (oB.indegree_def xrB).symm
      have hu_ge : oB.outdegree xrB ≤ u := by
        have hsum_deg := oB.indegree_add_outdegree_eq_degree xrB
        rw [hB_deg xr hxrD] at hsum_deg
        rw [show u = G.degree xr.1 - t from upperBound_def G prev.1 prev.2 xr]
        omega
      have hxr_par := hstep_par r hr (oB.outdegree xrB)
        ⟨⟨hl_le, hu_ge⟩, hoB xr hxrD⟩
      cases hb : br
      · simp only [br, hb, Bool.false_eq_true, ↓reduceIte] at hxr_par ⊢
        refine ⟨fun v hv hv1 ↦ ih_r.1 v hv hv1, fun v hv hv2 ↦ ?_⟩
        rw [Set.mem_insert_iff] at hv2
        rcases hv2 with rfl | hv2'
        · exact hxr_par
        · exact ih_r.2 v hv hv2'
      · simp only [br, hb, ↓reduceIte] at hxr_par ⊢
        refine ⟨fun v hv hv1 ↦ ?_, fun v hv hv2 ↦ ih_r.2 v hv hv2⟩
        rw [Set.mem_insert_iff] at hv1
        rcases hv1 with rfl | hv1'
        · exact hxr_par
        · exact ih_r.1 v hv hv1'
    · cases hb : br
      · simp only [br, hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun v hv hv1 ↦ ih_r.1 v hv hv1, fun v hv hv2 ↦ ?_⟩
        rw [Set.mem_insert_iff] at hv2
        rcases hv2 with rfl | hv2'
        · exact absurd hv hxrD
        · exact ih_r.2 v hv hv2'
      · simp only [br, hb, ↓reduceIte]
        refine ⟨fun v hv hv1 ↦ ?_, fun v hv hv2 ↦ ih_r.2 v hv hv2⟩
        rw [Set.mem_insert_iff] at hv1
        rcases hv1 with rfl | hv1'
        · exact absurd hv hxrD
        · exact ih_r.1 v hv hv1'

/-- **Claim 1**: Along any parity trace `T` and `H`-orientation `o`, every vertex in `V^1_j` has
odd outdegree and every vertex in `V^2_j` has even outdegree for every `j ≤ T.steps.length`. -/
theorem claim1_parity (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (o : G.Orientation) (ho : IsHOrientation G o H)
    (T : ParityTrace G H) (j : ℕ) (hj : j ≤ T.steps.length) :
    let p := traceSets (V1Init G H) (V2Init G H) (T.steps.take j)
    (∀ v ∈ p.1, Odd (o.outdegree v)) ∧ (∀ v ∈ p.2, Even (o.outdegree v)) := by
  have hmain := claim1_on_subgraph G le_rfl Set.univ (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ h)
    o (fun v _ ↦ (isHOrientation_def G o H).mp ho v) T.steps T.nodup_vertices
    (fun v hv ↦ (T.covers_unfixed v).mp hv) T.step_parity
    (fun _ _ _ _ _ ↦ Set.subset_univ _) j hj
  exact ⟨fun v hv1 ↦ hmain.1 v (Set.mem_univ v) hv1,
    fun v hv2 ↦ hmain.2 v (Set.mem_univ v) hv2⟩

end Claim1Section

section Claim2Section

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Claim 2**: In any connected finite graph `G` and nonempty subset `U ⊆ V(G)`, there exists
`x ∈ U` such that all components of `G - x` except possibly one are disjoint from `U`. -/
theorem claim2_cut_vertex [Finite V(G)] (hG : G.Connected) (U : Set V(G)) (hU : U.Nonempty) :
    ∃ x ∈ U, ∀ C₁ C₂ : (G.deleteVerts {x.1}).ConnectedComponent,
      (∃ w₁ ∈ compVerts G x.1 C₁, w₁ ∈ U) →
      (∃ w₂ ∈ compVerts G x.1 C₂, w₂ ∈ U) → C₁ = C₂ := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let Ufin : Finset V(G) := Finset.univ.filter (· ∈ U)
  have hUfin : Ufin.Nonempty := by
    obtain ⟨v, hv⟩ := hU
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let score : V(G) → ℕ := fun v ↦
    have : Finite V(G.deleteVerts {v.1}) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset Graph.deleteVerts_le.vertexSet_mono)
    have : Finite (G.deleteVerts {v.1}).ConnectedComponent := inferInstance
    let _ : Fintype (G.deleteVerts {v.1}).ConnectedComponent := Fintype.ofFinite _
    Finset.univ.sup fun C : (G.deleteVerts {v.1}).ConnectedComponent ↦ (compVerts G v.1 C ∩ U).ncard
  obtain ⟨x, hxUfin, hx_max⟩ := Finset.exists_max_image Ufin score hUfin
  have hxU : x ∈ U := (Finset.mem_filter.mp hxUfin).2
  refine ⟨x, hxU, ?_⟩
  by_cases hsingle : ∀ w ∈ U, w = x
  · rintro C₁ C₂ ⟨w₁, hw₁C, hw₁U⟩ _
    exact absurd (hsingle w₁ hw₁U ▸ mem_compVerts.mp hw₁C) (notMem_vertexSet_component x.1 C₁)
  · push Not at hsingle
    obtain ⟨w₀, hw₀U, hw₀_ne⟩ := hsingle
    have hfin_x : Finite (G.deleteVerts {x.1}).ConnectedComponent := by
      have : Finite V(G.deleteVerts {x.1}) :=
        Set.Finite.to_subtype ((Set.toFinite V(G)).subset Graph.deleteVerts_le.vertexSet_mono)
      infer_instance
    let _ : Fintype (G.deleteVerts {x.1}).ConnectedComponent := Fintype.ofFinite _
    have hw₀_del : w₀.1 ∈ V(G.deleteVerts {x.1}) := by
      simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨w₀.2, fun h ↦ hw₀_ne (Subtype.ext h)⟩
    let C₀ := (G.deleteVerts {x.1}).connectedComponentOf w₀.1 hw₀_del
    obtain ⟨R, -, hR_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (G.deleteVerts {x.1}).ConnectedComponent)
      (fun C ↦ (compVerts G x.1 C ∩ U).ncard) ⟨C₀, Finset.mem_univ _⟩
    have hscore_x : score x = (compVerts G x.1 R ∩ U).ncard := by
      dsimp only [score]
      refine le_antisymm (Finset.sup_le fun C _ ↦ ?_) ?_
      · convert hR_max C (Finset.mem_univ C)
      · exact Finset.le_sup (f := fun C : (G.deleteVerts {x.1}).ConnectedComponent ↦
          (compVerts G x.1 C ∩ U).ncard) (Finset.mem_univ R)
    have hall_in_R : ∀ w ∈ U, w ≠ x → w ∈ compVerts G x.1 R := by
      intro x' hx'U hx'_ne
      by_contra hx'_notR
      have hx_del' : x.1 ∈ V(G.deleteVerts {x'.1}) := by
        simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨x.2, fun h ↦ hx'_ne (Subtype.ext h.symm)⟩
      let R' := (G.deleteVerts {x'.1}).connectedComponentOf x.1 hx_del'
      have hx_in_R' : x ∈ compVerts G x'.1 R' :=
        mem_compVerts.mpr (Graph.mem_vertexSet_connectedComponentOf_self hx_del')
      have hsub_R : compVerts G x.1 R ⊆ compVerts G x'.1 R' := by
        intro z hzR
        exact mem_compVerts.mpr (compVerts_subset_compVerts_of_notMem hG
          (mem_compVerts.mp hx_in_R') (fun h ↦ hx'_notR (mem_compVerts.mpr h))
          (mem_compVerts.mp hzR))
      have hx_not_R : x ∉ compVerts G x.1 R :=
        fun h ↦ notMem_vertexSet_component x.1 R (mem_compVerts.mp h)
      have hssub : compVerts G x.1 R ∩ U ⊂ compVerts G x'.1 R' ∩ U := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter_left U hsub_R, fun heq ↦ ?_⟩
        have hmem : x ∈ compVerts G x'.1 R' ∩ U := ⟨hx_in_R', hxU⟩
        rw [← heq] at hmem
        exact hx_not_R hmem.1
      have hlt : (compVerts G x.1 R ∩ U).ncard < (compVerts G x'.1 R' ∩ U).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hle_score : (compVerts G x'.1 R' ∩ U).ncard ≤ score x' := by
        dsimp only [score]
        convert Finset.le_sup (f := fun C : (G.deleteVerts {x'.1}).ConnectedComponent ↦
          (compVerts G x'.1 C ∩ U).ncard) (Finset.mem_univ R')
      have hx'Ufin : x' ∈ Ufin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'U⟩
      have hscore_le := hx_max x' hx'Ufin
      omega
    rintro C₁ C₂ ⟨w₁, hw₁C, hw₁U⟩ ⟨w₂, hw₂C, hw₂U⟩
    have hw₁_ne : w₁ ≠ x := fun h ↦ notMem_vertexSet_component x.1 C₁ (h ▸ mem_compVerts.mp hw₁C)
    have hw₂_ne : w₂ ≠ x := fun h ↦ notMem_vertexSet_component x.1 C₂ (h ▸ mem_compVerts.mp hw₂C)
    have hw₁R : w₁.1 ∈ V(R.1) := mem_compVerts.mp (hall_in_R w₁ hw₁U hw₁_ne)
    have hw₂R : w₂.1 ∈ V(R.1) := mem_compVerts.mp (hall_in_R w₂ hw₂U hw₂_ne)
    exact (C₁.eq_of_mem_of_mem (mem_compVerts.mp hw₁C) hw₁R).trans
      (R.eq_of_mem_of_mem hw₂R (mem_compVerts.mp hw₂C))

end Claim2Section

end Papers.arxiv_2310_15650
