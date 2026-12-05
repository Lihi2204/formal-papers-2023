module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_16665.UnicyclicStructure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Leaf-Count and Longest-Path Bounds (`arXiv:2311.16665`, Section 3.1)

This module formalizes the cycle lower bound, leaf-card lemma, leaf
lower bound, branch degree-`≥ 2` upper bound, and the tree longest-path
upper bound via the first cycle coloring from Section 3.1 of
Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*, `arXiv:2311.16665`, under
standard Lean axioms.

## Source correspondence (`main.tex`)

* Lines 191–195: `commonCard_mem_cycleSet`, `cycleLen_ge_of_isTree_hasCommonCards`.
* Lines 204–209: `exists_commonCard_leaf`.
* Lines 213–223: `four_mul_leafCount_add_four_ge`.
* Lines 225–230: `four_mul_branchDeg2Count_le`.
* Lines 235–253: `maxPathEdges_tree_le_cycleLen_add_three`,
  `maxPathVerts_tree_le_cycleLen_add_four`.
-/


public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-- The unique cycle of a unicyclic graph has positive length. -/
theorem cycleLen_pos {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : 0 < cycleLen G :=
  lt_of_lt_of_le (by decide) (three_le_cycleLen_of_isUnicyclic hG)

/-- `NeZero` instance witness for `cycleLen G` in a unicyclic graph. -/
theorem neZero_cycleLen {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : NeZero (cycleLen G) :=
  ⟨(cycleLen_pos hG).ne'⟩

/-- Modular reduction into `Fin n` for `0 < n`. -/
def finMod (n : ℕ) (hn : 0 < n) (t : ℕ) : Fin n :=
  ⟨t % n, Nat.mod_lt t hn⟩

@[simp]
theorem finMod_val (n : ℕ) (hn : 0 < n) (t : ℕ) : (finMod n hn t).1 = t % n := by rfl

/-! ### 1. Common Cards on the Cycle and Lower Bound on `cycleLen G` -/

private lemma isAcyclic_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : H.IsAcyclic) : G.IsAcyclic :=
  fun _ c hc ↦ hH (c.map f.toHom) (hc.map f.injective)

/-- In a finite unicyclic graph `G`, the card `G.deleteVertex w` is acyclic if and only if `w`
belongs to the unique cycle `cycleSet G`. -/
theorem isAcyclic_deleteVertex_iff_mem_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} :
    (G.deleteVertex w).IsAcyclic ↔ w ∈ cycleSet G := by
  constructor
  · intro hac
    obtain ⟨u, c, hc⟩ := exists_isCycle_of_isUnicyclic hG
    have hw_c : w ∈ c.support := by
      by_contra hw
      have hu : u ≠ w := fun h ↦ hw (h ▸ c.start_mem_support)
      let c' := liftWalkDeleteVertex c hu hu hw
      have hc'_map : c'.map ⟨Subtype.val, fun h ↦ h⟩ = c := Walk.ext_support
        ((Walk.support_map _ c').trans (liftWalkDeleteVertex_support_map c hu hu hw))
      exact hac c' (by rw [← hc'_map] at hc; exact hc.of_map)
    exact (Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG hc) w).mp hw_c
  · intro hw u c hc
    let cG : G.Walk u.1 u.1 := c.map ⟨Subtype.val, fun h ↦ h⟩
    have hcG : cG.IsCycle := hc.map Subtype.val_injective
    have hw_in : w ∈ cG.support :=
      (Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG hcG) w).mpr hw
    rw [Walk.support_map] at hw_in
    rcases List.mem_map.mp hw_in with ⟨z, _, hzw⟩
    exact z.2 hzw

/-- Every vertex `w` of a unicyclic graph `G` whose deleted card matches a card of an acyclic
graph `T` lies on `cycleSet G`. -/
theorem commonCard_mem_cycleSet {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hT : T.IsAcyclic) (hG : G.IsUnicyclic)
    {v : V} {w : W} (hiso : Nonempty (T.deleteVertex v ≃g G.deleteVertex w)) :
    w ∈ cycleSet G := by
  obtain ⟨e⟩ := hiso
  rw [← isAcyclic_deleteVertex_iff_mem_cycleSet hG]
  exact isAcyclic_of_embedding e.symm.toEmbedding
    (isAcyclic_of_embedding (deleteVertexEmbedding T v) hT)

/-- Common-card vertices of a unicyclic graph `G` with an acyclic graph `T` lie in `cycleSet G`. -/
theorem commonCard_subset_cycleSet {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hT : T.IsAcyclic) (hG : G.IsUnicyclic)
    {S : Finset V} {U : Finset W} (φ : S ≃ U) {k : ℕ} (hScard : S.card = k)
    (hiso : ∀ v : S, Nonempty (T.deleteVertex v.1 ≃g G.deleteVertex (φ v).1)) :
    (U : Set W) ⊆ cycleSet G ∧ U.card = k := by
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · let v := φ.symm ⟨w, hw⟩
    have hvw : (φ v).1 = w := congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)
    exact commonCard_mem_cycleSet hT hG (hvw ▸ hiso v)
  · have := Fintype.card_congr φ; simp only [Fintype.card_coe] at this; omega

/-- Pulling back a subset of `cycleSet G` along a cycle isomorphism preserves cardinality. -/
theorem card_filter_cycIso_eq {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    {U : Finset W} (hU : (U : Set W) ⊆ cycleSet G) :
    (Finset.univ.filter fun i : Fin (cycleLen G) ↦ (cycIso i).1 ∈ U).card = U.card := by
  refine Finset.card_bij (fun i _ ↦ (cycIso i).1)
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ cycIso.injective (Subtype.ext h)) fun w hw ↦ ?_
  obtain ⟨i, hi⟩ := cycIso.surjective ⟨w, hU hw⟩
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val hi⟩
  rw [congrArg Subtype.val hi]; exact hw

/-- If an acyclic graph `T` and a unicyclic graph `G` share `k` common cards, then `k ≤ cycleLen G`.
-/
theorem cycleLen_ge_of_isAcyclic_hasCommonCards {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hT : T.IsAcyclic) (hG : G.IsUnicyclic)
    {k : ℕ} (hcomm : T.HasCommonCards G k) : k ≤ cycleLen G := by
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  obtain ⟨hU_sub, hU_card⟩ := commonCard_subset_cycleSet hT hG φ hScard hiso
  have hle := Set.ncard_le_ncard hU_sub (Set.toFinite _)
  rwa [Set.ncard_coe_finset, hU_card, ← cycleLen_def] at hle

/-- If a tree `T` and a unicyclic graph `G` share `k` common cards, then `k ≤ cycleLen G`. -/
theorem cycleLen_ge_of_isTree_hasCommonCards {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hT : T.IsTree) (hG : G.IsUnicyclic)
    {k : ℕ} (hcomm : T.HasCommonCards G k) : k ≤ cycleLen G :=
  cycleLen_ge_of_isAcyclic_hasCommonCards hT.isAcyclic hG hcomm

/-! ### 2. Common Leaf Cards, Leaf Lower Bound, and Branch Degree Bound -/

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  classical
  have hex : (Finset.univ.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  obtain ⟨u, hu⟩ := hex
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hadj⟩

private lemma two_le_degree_adj_of_degree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {v u : V} (hdeg : G.degree v = 1) (hadj : G.Adj v u) :
    2 ≤ G.degree u := by
  classical
  have hex : (Finset.univ \ ({v, u} : Finset V)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hle : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := hex
  obtain ⟨hzv, hzu⟩ : z ≠ v ∧ z ≠ u := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hz
  obtain ⟨q₀⟩ := hG.preconnected v z
  let p := q₀.toPath.1
  have hp : p.IsPath := q₀.toPath.2
  cases hp_cons : p with
  | nil => exact (hzv rfl).elim
  | @cons _ y _ hadj_vy q =>
    have hy_eq : y = u := by
      have hle1 : (G.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree]; omega
      exact Finset.card_le_one.mp hle1 y ((mem_neighborFinset G v y).mpr hadj_vy)
        u ((mem_neighborFinset G v u).mpr hadj)
    rw [hy_eq] at hadj_vy
    have hv_not_q : v ∉ q.support := by
      rw [hp_cons] at hp
      exact (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hp.support_nodup)).1
    subst hy_eq
    cases hq_cons : q with
    | nil => exact (hzu rfl).elim
    | @cons _ w _ hadj_yw r =>
      have hw_ne_v : w ≠ v := fun h ↦ hv_not_q (by
        rw [hq_cons, Walk.support_cons]
        exact List.mem_cons_of_mem _ (h ▸ r.start_mem_support))
      have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset y := fun x hx ↦ by
        rw [mem_neighborFinset]
        exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hadj.symm)
          fun hx' ↦ Finset.mem_singleton.mp hx' ▸ hadj_yw
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hw_ne_v.symm, card_neighborFinset_eq_degree] at hle

private lemma degree_commonCard_eq_add_one {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) (hcard : Fintype.card V = Fintype.card W)
    {v : V} {w : W} (hiso : Nonempty (T.deleteVertex v ≃g G.deleteVertex w)) :
    G.degree w = T.degree v + 1 := by
  have h1 := hT.card_edgeFinset
  have h2 := (isUnicyclic_iff.mp hG).2
  have h3 := degree_add_card_edgeFinset_eq_of_deleteVertex hiso
  omega

/-- There exists a common card `T - v ≃g G - w` corresponding to a leaf `v` of `T` (so `w` has
degree `2` in `G`). -/
theorem exists_commonCard_leaf {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {S : Finset V} {U : Finset W} (φ : S ≃ U)
    {k : ℕ} (hScard : S.card = k) (hk : Fintype.card V / 2 + 2 ≤ k)
    (hiso : ∀ v : S, Nonempty (T.deleteVertex v.1 ≃g G.deleteVertex (φ v).1)) :
    ∃ v : S, T.degree v.1 = 1 ∧ G.degree (φ v).1 = 2 := by
  classical
  have hcard : Fintype.card V = Fintype.card W :=
    HasCommonCards.card_vert_eq (by omega) ⟨S, U, φ, hScard, hiso⟩
  have hn2 : 2 ≤ Fintype.card V := by have := Finset.card_le_univ S; omega
  have hG_conn : G.Connected := (isUnicyclic_iff.mp hG).1
  have hG_edges : G.edgeFinset.card = Fintype.card W := (isUnicyclic_iff.mp hG).2
  have hdeg_succ : ∀ v : S, G.degree (φ v).1 = T.degree v.1 + 1 :=
    fun v ↦ degree_commonCard_eq_add_one hT hG hcard (hiso v)
  by_contra! hno
  have hU_ge3 : ∀ w ∈ U, 3 ≤ G.degree w := fun w hw ↦ by
    let v := φ.symm ⟨w, hw⟩
    have hvw : (φ v).1 = w := congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)
    have h1 := one_le_degree_of_connected hT.connected hn2 v.1
    have hne1 : T.degree v.1 ≠ 1 := fun h1' ↦ hno v h1' (by rw [hdeg_succ v, h1'])
    rw [← hvw, hdeg_succ v]; omega
  have hU_card : U.card = k := by
    have := Fintype.card_congr φ; simp only [Fintype.card_coe] at this; omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ w : W, G.degree w =
      ∑ w ∈ U, G.degree w + ∑ w ∈ Finset.univ \ U, G.degree w := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext w; simp
  have hsum_U : 3 * U.card ≤ ∑ w ∈ U, G.degree w := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦ hU_ge3 w hw
  have hsum_rest : Fintype.card W - U.card ≤ ∑ w ∈ Finset.univ \ U, G.degree w := by
    have hc : (Finset.univ \ U).card = Fintype.card W - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    rw [← hc]
    calc (Finset.univ \ U).card = ∑ _w ∈ Finset.univ \ U, 1 := by simp
      _ ≤ ∑ w ∈ Finset.univ \ U, G.degree w :=
          Finset.sum_le_sum fun w _ ↦ one_le_degree_of_connected hG_conn (by omega) w
  have hU_le : U.card ≤ Fintype.card W := Finset.card_le_univ U
  omega

/-- Convenience `HasCommonCards` form of `exists_commonCard_leaf`. -/
theorem exists_commonCard_leaf_of_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    ∃ (v : V) (w : W), T.degree v = 1 ∧ G.degree w = 2 ∧
      Nonempty (T.deleteVertex v ≃g G.deleteVertex w) := by
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  obtain ⟨v, hv1, hw2⟩ := exists_commonCard_leaf hT hG φ hScard hk hiso
  exact ⟨v.1, (φ v).1, hv1, hw2, hiso v⟩

private lemma degree_deleteVertex_eq_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v x : V} (hx : x ≠ v) (hnadj : ¬ G.Adj v x)
    [DecidableRel (G.deleteVertex v).Adj] :
    (G.deleteVertex v).degree ⟨x, hx⟩ = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
  · intro z hz
    rw [mem_neighborFinset] at hz
    have hzv : z ≠ v := fun h ↦ hnadj (h ▸ hz.symm)
    exact ⟨⟨z, hzv⟩, (mem_neighborFinset (G.deleteVertex v) ⟨x, hx⟩ ⟨z, hzv⟩).mpr hz, rfl⟩

private lemma leafCount_le_leafCount_deleteVertex_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.Connected) (hcard : 3 ≤ Fintype.card V)
    {v : V} (hv : T.degree v = 1) :
    leafCount T ≤ leafCount (T.deleteVertex v) + 1 := by
  classical
  obtain ⟨u, hu_mem⟩ : (T.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, hv]; exact Nat.one_pos
  have hadj_vu : T.Adj v u := (mem_neighborFinset T v u).mp hu_mem
  have hu_deg2 : 2 ≤ T.degree u := two_le_degree_adj_of_degree_eq_one hT hcard hv hadj_vu
  have huniq : ∀ x : V, T.Adj v x → x = u := fun x hx ↦ by
    have hle1 : (T.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree, hv]
    exact Finset.card_le_one.mp hle1 x ((mem_neighborFinset T v x).mpr hx) u hu_mem
  let L_T := Finset.univ.filter fun x : V ↦ T.degree x = 1
  let L_del := Finset.univ.filter fun x : {z : V // z ≠ v} ↦ (T.deleteVertex v).degree x = 1
  have hsub : L_T.erase v ⊆ L_del.map ⟨Subtype.val, Subtype.val_injective⟩ := fun x hx ↦ by
    obtain ⟨hxv, hxT⟩ := Finset.mem_erase.mp hx
    have hx_deg1 : T.degree x = 1 := (Finset.mem_filter.mp hxT).2
    have hxu : x ≠ u := fun h ↦ by rw [h] at hx_deg1; omega
    have hnadj : ¬ T.Adj v x := fun hadj ↦ hxu (huniq x hadj)
    refine Finset.mem_map.mpr ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [degree_deleteVertex_eq_of_not_adj hxv hnadj, hx_deg1]
  have hle_er := (Finset.card_le_card hsub).trans (Finset.card_map _).le
  have hc_er := Finset.pred_card_le_card_erase (s := L_T) (a := v)
  rw [leafCount_def T, leafCount_def (T.deleteVertex v)]
  dsimp only [L_T, L_del] at hle_er hc_er
  omega

private lemma leafCount_deleteVertex_le_add_degree {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w : W) :
    leafCount (G.deleteVertex w) ≤ leafCount G + G.degree w := by
  classical
  let L_del := Finset.univ.filter fun x : {z : W // z ≠ w} ↦ (G.deleteVertex w).degree x = 1
  let L_G := Finset.univ.filter fun x : W ↦ G.degree x = 1
  have hsub : L_del.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ L_G ∪ G.neighborFinset w := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
    dsimp at hxy; subst hxy
    have hx1 : (G.deleteVertex w).degree x = 1 := (Finset.mem_filter.mp hx).2
    by_cases hadj : G.Adj w x.1
    · exact Finset.mem_union_right _ ((mem_neighborFinset G w x.1).mpr hadj)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← degree_deleteVertex_eq_of_not_adj x.2 hadj, hx1]
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
  rwa [← leafCount_def (G.deleteVertex w), ← leafCount_def G] at hle

private lemma four_mul_leafCount_add_four_ge_aux {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    Fintype.card W ≤ 4 * leafCount G + 4 := by
  classical
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  by_contra! hlt
  have hn5 : 5 ≤ Fintype.card V := by omega
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  obtain ⟨v₀, hv₀_deg, hw₀_deg⟩ := exists_commonCard_leaf hT hG φ hScard hk hiso
  obtain ⟨e₀⟩ := hiso v₀
  have hL_del_eq : leafCount (T.deleteVertex v₀.1) = leafCount (G.deleteVertex (φ v₀).1) :=
    leafCount_eq_of_iso e₀
  have hLT_le : leafCount T ≤ leafCount G + 3 := by
    have h1 := leafCount_le_leafCount_deleteVertex_add_one hT.connected (by omega) hv₀_deg
    have h2 := leafCount_deleteVertex_le_add_degree G (φ v₀).1
    omega
  let S₁ := S.filter fun v : V ↦ T.degree v = 1
  let S₂ := S.filter fun v : V ↦ 2 ≤ T.degree v
  have hS_split : S = S₁ ∪ S₂ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h1 := one_le_degree_of_connected hT.connected (by omega) v
    by_cases h : T.degree v = 1 <;> [exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, by omega⟩]
  have hS₁_le : S₁.card ≤ leafCount T := by
    rw [leafCount_def T]
    exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  have hS₂_card : S.card - leafCount T ≤ S₂.card := by
    have hle := (congrArg Finset.card hS_split).le.trans (Finset.card_union_le S₁ S₂)
    omega
  let U₃ : Finset W := Finset.univ.filter fun w : W ↦
    ∃ hw : w ∈ U, 2 ≤ T.degree (φ.symm ⟨w, hw⟩).1
  have hU₃_eq : U₃.card = S₂.card := by
    refine Finset.card_bij (fun w hw ↦ (φ.symm ⟨w, (Finset.mem_filter.mp hw).2.1⟩).1)
      (fun w hw ↦ Finset.mem_filter.mpr
        ⟨(φ.symm ⟨w, (Finset.mem_filter.mp hw).2.1⟩).2, (Finset.mem_filter.mp hw).2.2⟩)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ congrArg (Subtype.val : ↥U → W)
        (φ.symm.injective (Subtype.ext heq))) ?_
    intro v hv
    obtain ⟨hvS, hdeg⟩ := Finset.mem_filter.mp hv
    let w := (φ ⟨v, hvS⟩).1
    have hwU : w ∈ U := (φ ⟨v, hvS⟩).2
    have hsym : (φ.symm ⟨w, hwU⟩).1 = v := congrArg Subtype.val (φ.symm_apply_apply ⟨v, hvS⟩)
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, hsym ▸ hdeg⟩, hsym⟩
  have hG_conn : G.Connected := (isUnicyclic_iff.mp hG).1
  have hG_edges : G.edgeFinset.card = Fintype.card W := (isUnicyclic_iff.mp hG).2
  have hU₃_deg : ∀ w ∈ U₃, 3 ≤ G.degree w := fun w hw ↦ by
    obtain ⟨hwU, hdeg⟩ := (Finset.mem_filter.mp hw).2
    let v := φ.symm ⟨w, hwU⟩
    have hsucc := degree_commonCard_eq_add_one hT hG hcard (hiso v)
    have hvw : (φ v).1 = w := congrArg Subtype.val (φ.apply_symm_apply ⟨w, hwU⟩)
    rw [hvw] at hsucc; dsimp only [v] at hsucc; omega
  let W₁ := Finset.univ.filter fun w : W ↦ G.degree w = 1
  have hW₁_card : W₁.card = leafCount G := (leafCount_def G).symm
  have hdisj : Disjoint U₃ W₁ := by
    rw [Finset.disjoint_left]; intro w hw3 hw1
    have := hU₃_deg w hw3; have := (Finset.mem_filter.mp hw1).2; omega
  let W₂ := Finset.univ \ (U₃ ∪ W₁)
  have hW₂_deg : ∀ w ∈ W₂, 2 ≤ G.degree w := fun w hw ↦ by
    have hnot : w ∉ U₃ ∧ w ∉ W₁ := by
      simpa [W₂, Finset.mem_sdiff, Finset.mem_union, not_or] using hw
    have h1 := one_le_degree_of_connected hG_conn (by omega) w
    have hne1 : G.degree w ≠ 1 := fun h ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega
  have hpart : (U₃ ∪ W₁) ∪ W₂ = Finset.univ := by ext w; simp [W₂]
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ w : W, G.degree w =
      ∑ w ∈ U₃, G.degree w + ∑ w ∈ W₁, G.degree w + ∑ w ∈ W₂, G.degree w := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff, hpart]
  have hsum_U₃ : 3 * U₃.card ≤ ∑ w ∈ U₃, G.degree w := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦ hU₃_deg w hw
  have hsum_W₁ : W₁.card ≤ ∑ w ∈ W₁, G.degree w :=
    calc W₁.card = ∑ _w ∈ W₁, 1 := by simp
      _ ≤ ∑ w ∈ W₁, G.degree w := Finset.sum_le_sum fun w hw ↦ by
          have := (Finset.mem_filter.mp hw).2; omega
  have hsum_W₂ : 2 * W₂.card ≤ ∑ w ∈ W₂, G.degree w := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw ↦ hW₂_deg w hw
  have hW₂_card : W₂.card = Fintype.card W - (U₃.card + W₁.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj]
  have hUW_le : U₃.card + W₁.card ≤ Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hdeg_ineq : 3 * U₃.card + W₁.card + 2 * W₂.card ≤ 2 * G.edgeFinset.card := by linarith
  omega

/-- In the tree-vs-unicyclic common-card setting (`k ≥ n / 2 + 2`), `G` has at least `n / 4 - 1`
leaves, written integrally as `n ≤ 4 * leafCount G + 4`. -/
theorem four_mul_leafCount_add_four_ge {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    Fintype.card W ≤ 4 * leafCount G + 4 := by
  classical
  exact four_mul_leafCount_add_four_ge_aux hT hG hk hcomm

/-- Partition of the vertices of a unicyclic graph `G` into `cycleSet G`, leaves, and non-cycle
vertices of degree `≥ 2`. -/
theorem cycleLen_add_leafCount_add_branchDeg2Count_eq_card {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    cycleLen G + leafCount G + branchDeg2Count G = Fintype.card W := by
  classical
  have hL3 := three_le_cycleLen_of_isUnicyclic hG
  have hW3 : 3 ≤ Fintype.card W := hL3.trans (cycleLen_le_card G)
  have hG_conn : G.Connected := (isUnicyclic_iff.mp hG).1
  let C := Finset.univ.filter fun w : W ↦ w ∈ cycleSet G
  let L_G := Finset.univ.filter fun w : W ↦ G.degree w = 1
  let B := Finset.univ.filter fun w : W ↦ w ∉ cycleSet G ∧ 2 ≤ G.degree w
  have hC : C.card = cycleLen G := by
    rw [cycleLen_def, ← Set.ncard_coe_finset C]; congr 1; ext w; simp [C]
  have hL : L_G.card = leafCount G := (leafCount_def G).symm
  have hB : B.card = branchDeg2Count G := (branchDeg2Count_def G).symm
  have hC_deg2 : ∀ w ∈ C, 2 ≤ G.degree w := fun w hw ↦ by
    obtain ⟨c, hc⟩ := mem_cycleSet_iff.mp (Finset.mem_filter.mp hw).2
    exact two_le_degree_of_mem_cycle_support hc c.start_mem_support
  have hdisj_CL : Disjoint C L_G := by
    rw [Finset.disjoint_left]; intro w hwC hwL
    have := hC_deg2 w hwC; have := (Finset.mem_filter.mp hwL).2; omega
  have hdisj_CLB : Disjoint (C ∪ L_G) B := by
    rw [Finset.disjoint_left]; intro w hwCL hwB
    have hB' := (Finset.mem_filter.mp hwB).2
    rcases Finset.mem_union.mp hwCL with hwC | hwL
    · exact hB'.1 (Finset.mem_filter.mp hwC).2
    · have := (Finset.mem_filter.mp hwL).2; omega
  have hunion : (C ∪ L_G) ∪ B = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C, L_G, B]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hwc : w ∈ cycleSet G
    · exact Or.inl (Or.inl hwc)
    · have h1 := one_le_degree_of_connected hG_conn (by omega) w
      by_cases hd : G.degree w = 1 <;> [exact Or.inl (Or.inr hd); exact Or.inr ⟨hwc, by omega⟩]
  calc cycleLen G + leafCount G + branchDeg2Count G
      = (C ∪ L_G ∪ B).card := by
        rw [Finset.card_union_of_disjoint hdisj_CLB, Finset.card_union_of_disjoint hdisj_CL,
          hC, hL, hB]
    _ = Fintype.card W := by rw [hunion, Finset.card_univ]

/-- Upper bound on the number of non-cycle vertices of degree at least `2` in `G`:
`4 * branchDeg2Count G + 4 * cycleLen G ≤ 3 * Fintype.card W + 4`. -/
theorem four_mul_branchDeg2Count_le {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    4 * branchDeg2Count G + 4 * cycleLen G ≤ 3 * Fintype.card W + 4 := by
  have hleaves := four_mul_leafCount_add_four_ge hT hG hk hcomm
  have hpart := cycleLen_add_leafCount_add_branchDeg2Count_eq_card hG
  omega

/-! ### 3. Shared Cycle-Coloring Selection and Tree Longest-Path Bound (Coloring 1) -/

/-- Rotate a cycle isomorphism `cycIso` by shift `i₀`. -/
noncomputable def rotateCycleIso {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i₀ : Fin (cycleLen G)) : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G) :=
  have := neZero_cycleLen hG
  let rot : cycleGraph (cycleLen G) ≃g cycleGraph (cycleLen G) :=
    { toEquiv := ⟨fun i ↦ i + i₀, fun i ↦ i - i₀, fun i ↦ by simp, fun i ↦ by simp⟩
      map_rel_iff' := fun {i j} ↦ by
        have h1 : (i + i₀) - (j + i₀) = i - j := by abel
        have h2 : (j + i₀) - (i + i₀) = j - i := by abel
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', h1, h2] }
  rot.trans cycIso

@[simp]
theorem rotateCycleIso_apply {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i₀ i : Fin (cycleLen G)) :
    rotateCycleIso hG cycIso i₀ i = cycIso (i + i₀) := by rfl

/-- Reverse the orientation of a cycle isomorphism `cycIso`. -/
noncomputable def flipCycleIso {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) :
    cycleGraph (cycleLen G) ≃g G.induce (cycleSet G) :=
  have := neZero_cycleLen hG
  let flip : cycleGraph (cycleLen G) ≃g cycleGraph (cycleLen G) :=
    { toEquiv := ⟨fun i ↦ -i, fun i ↦ -i, fun i ↦ neg_neg i, fun i ↦ neg_neg i⟩
      map_rel_iff' := fun {i j} ↦ by
        have h1 : (-i) - (-j) = j - i := by abel
        have h2 : (-j) - (-i) = i - j := by abel
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', h1, h2]
        exact or_comm }
  flip.trans cycIso

@[simp]
theorem flipCycleIso_apply {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i : Fin (cycleLen G)) :
    flipCycleIso hG cycIso i = cycIso (-i) := by rfl

/-- Existence of a white common-card vertex on the cycle for any red coloring of size
`≤ 2 * branchDeg2Count G`. -/
theorem exists_commonCard_notMem_red {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {S : Finset V} {U : Finset W} (φ : S ≃ U)
    {k : ℕ} (hScard : S.card = k) (hk : Fintype.card V / 2 + 2 ≤ k)
    (hiso : ∀ v : S, Nonempty (T.deleteVertex v.1 ≃g G.deleteVertex (φ v).1))
    (red : (cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) → Finset (Fin (cycleLen G)))
    (hred_card : ∀ c, (red c).card ≤ 2 * branchDeg2Count G)
    (hred_rot : ∀ c i₀, i₀ ∉ red c → ⟨0, cycleLen_pos hG⟩ ∉ red (rotateCycleIso hG c i₀)) :
    ∃ (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (v' : V),
      (cycIso ⟨0, cycleLen_pos hG⟩).1 ∈ U ∧ v' ∈ S ∧
      Nonempty (T.deleteVertex v' ≃g G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1) ∧
      ⟨0, cycleLen_pos hG⟩ ∉ red cycIso := by
  classical
  have := neZero_cycleLen hG
  have hcard : Fintype.card V = Fintype.card W :=
    HasCommonCards.card_vert_eq (by omega) ⟨S, U, φ, hScard, hiso⟩
  obtain ⟨cycIso0⟩ := exists_cycleGraph_iso_induce_cycleSet hG
  obtain ⟨hU_sub, hU_card⟩ := commonCard_subset_cycleSet hT.isAcyclic hG φ hScard hiso
  let U_fin := Finset.univ.filter fun i : Fin (cycleLen G) ↦ (cycIso0 i).1 ∈ U
  have hU_fin_card : U_fin.card = k := (card_filter_cycIso_eq cycIso0 hU_sub).trans hU_card
  have hred_lt : (red cycIso0).card < U_fin.card := by
    have h1 := hred_card cycIso0
    have h2 := four_mul_branchDeg2Count_le hT hG hk ⟨S, U, φ, hScard, hiso⟩
    have h3 := cycleLen_ge_of_isTree_hasCommonCards hT hG ⟨S, U, φ, hScard, hiso⟩
    omega
  have hex : (U_fin \ red cycIso0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp; omega
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨hi₀_U, hi₀_not⟩ := Finset.mem_sdiff.mp hi₀
  have hw'U : (cycIso0 i₀).1 ∈ U := (Finset.mem_filter.mp hi₀_U).2
  let v_sub := φ.symm ⟨(cycIso0 i₀).1, hw'U⟩
  have hv'_iso := hiso v_sub
  rw [congrArg Subtype.val (φ.apply_symm_apply ⟨(cycIso0 i₀).1, hw'U⟩)] at hv'_iso
  let cycIso := rotateCycleIso hG cycIso0 i₀
  have h0_val : cycIso ⟨0, cycleLen_pos hG⟩ = cycIso0 i₀ := by
    rw [rotateCycleIso_apply]; congr 1; exact zero_add i₀
  exact ⟨cycIso, v_sub.1, h0_val ▸ hw'U, v_sub.2, h0_val ▸ hv'_iso, hred_rot cycIso0 i₀ hi₀_not⟩

private noncomputable def redColoring1 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) : Finset (Fin (cycleLen G)) :=
  have hLpos := cycleLen_pos hG
  Finset.univ.biUnion fun a : Fin (cycleLen G) ↦
    ((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦ a + finMod _ hLpos t) ∪
    ((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦ a - finMod _ hLpos (t + 1))

private lemma card_redColoring1_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) :
    (redColoring1 hG cycIso).card ≤ 2 * branchDeg2Count G := by
  have hLpos := cycleLen_pos hG
  calc (redColoring1 hG cycIso).card
      ≤ ∑ a : Fin (cycleLen G),
          (((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦
              a + finMod _ hLpos t) ∪
           ((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦
              a - finMod _ hLpos (t + 1))).card := Finset.card_biUnion_le
    _ ≤ ∑ a : Fin (cycleLen G), 2 * branchDeg2At G (cycIso a).1 :=
        Finset.sum_le_sum fun a _ ↦ by
          have h1 := Finset.card_union_le
            ((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦ a + finMod _ hLpos t)
            ((Finset.range (branchDeg2At G (cycIso a).1)).image fun t ↦
              a - finMod _ hLpos (t + 1))
          have h2 := Finset.card_image_le (s := Finset.range (branchDeg2At G (cycIso a).1))
            (f := fun t ↦ a + finMod _ hLpos t)
          have h3 := Finset.card_image_le (s := Finset.range (branchDeg2At G (cycIso a).1))
            (f := fun t ↦ a - finMod _ hLpos (t + 1))
          rw [Finset.card_range] at h2 h3; omega
    _ = 2 * branchDeg2Count G := by
        rw [← Finset.mul_sum, sum_branchDeg2At_eq_branchDeg2Count hG cycIso]

private lemma zero_notMem_redColoring1_rotate {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i₀ : Fin (cycleLen G)) (hi₀ : i₀ ∉ redColoring1 hG cycIso) :
    (⟨0, cycleLen_pos hG⟩ : Fin (cycleLen G)) ∉
      redColoring1 hG (rotateCycleIso hG cycIso i₀) := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  let z : Fin (cycleLen G) := 0
  intro hz
  rw [redColoring1, Finset.mem_biUnion] at hz
  obtain ⟨a, _, ha⟩ := hz
  apply hi₀
  rw [redColoring1, Finset.mem_biUnion]
  refine ⟨a + i₀, Finset.mem_univ _, ?_⟩
  rw [rotateCycleIso_apply] at ha
  have h0 : z + i₀ = i₀ := zero_add i₀
  rcases Finset.mem_union.mp ha with ha1 | ha2
  · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp ha1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
    calc a + i₀ + finMod _ hLpos t = a + finMod _ hLpos t + i₀ := by abel
      _ = z + i₀ := congrArg (· + i₀) hteq
      _ = i₀ := h0
  · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp ha2
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
    calc a + i₀ - finMod _ hLpos (t + 1) = a - finMod _ hLpos (t + 1) + i₀ := by abel
      _ = z + i₀ := congrArg (· + i₀) hteq
      _ = i₀ := h0

private lemma branchDeg2At_zero_eq_zero_of_notMem_red1 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring1 hG cycIso) :
    branchDeg2At G (cycIso ⟨0, cycleLen_pos hG⟩).1 = 0 := by
  have := neZero_cycleLen hG
  by_contra hne
  apply hnot
  rw [redColoring1, Finset.mem_biUnion]
  exact ⟨0, Finset.mem_univ _, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hne),
      by ext; simp [finMod]⟩)⟩

private lemma branchDeg2At_bounds_of_notMem_red1 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring1 hG cycIso)
    {a : Fin (cycleLen G)} (ha : 1 ≤ a.1) :
    branchDeg2At G (cycIso a).1 + 1 ≤ a.1 ∧ branchDeg2At G (cycIso a).1 ≤ cycleLen G - a.1 := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  constructor
  · by_contra! hlt
    apply hnot
    rw [redColoring1, Finset.mem_biUnion]
    refine ⟨a, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨a.1 - 1, Finset.mem_range.mpr (by omega), ?_⟩)⟩
    have ha_eq : finMod _ hLpos (a.1 - 1 + 1) = a := by
      ext; simp [finMod, show a.1 - 1 + 1 = a.1 by omega, Nat.mod_eq_of_lt a.2]
    rw [ha_eq, sub_self]; rfl
  · by_contra! hlt
    apply hnot
    rw [redColoring1, Finset.mem_biUnion]
    refine ⟨a, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨cycleLen G - a.1, Finset.mem_range.mpr hlt, ?_⟩)⟩
    have hm : (cycleLen G - a.1) % cycleLen G = cycleLen G - a.1 :=
      Nat.mod_eq_of_lt (by have := a.2; omega)
    rw [Fin.ext_iff, Fin.val_add, finMod_val, hm,
      show a.1 + (cycleLen G - a.1) = cycleLen G by have := a.2; omega, Nat.mod_self]

/-- When `branchDeg2At G w' = 0`, all edges of `T.deleteVertex v'` lie in one component. -/
theorem reachable_of_adj_in_deleteVertex_branchDeg2_zero {V W : Type*} [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {v' : V} {w' : W} (hw' : w' ∈ cycleSet G) (hk0 : branchDeg2At G w' = 0)
    (e : T.deleteVertex v' ≃g G.deleteVertex w')
    {x₁ y₁ x₂ y₂ : {u : V // u ≠ v'}}
    (hx : (T.deleteVertex v').Adj x₁ y₁) (hy : (T.deleteVertex v').Adj x₂ y₂) :
    (T.deleteVertex v').Reachable x₁ x₂ := by
  have hx_G : (G.deleteVertex w').Adj (e x₁) (e y₁) := e.map_adj_iff.mpr hx
  have hy_G : (G.deleteVertex w').Adj (e x₂) (e y₂) := e.map_adj_iff.mpr hy
  have hx_ne : cycRoot G (e x₁).1 ≠ w' := fun hcr ↦
    (adj_and_degree_eq_one_of_branchDeg2At_eq_zero hG hw' hk0
      (mem_branchNonRoot_iff.mpr ⟨hcr, (e x₁).2⟩)).2.2 (e y₁) hx_G
  have hy_ne : cycRoot G (e x₂).1 ≠ w' := fun hcr ↦
    (adj_and_degree_eq_one_of_branchDeg2At_eq_zero hG hw' hk0
      (mem_branchNonRoot_iff.mpr ⟨hcr, (e x₂).2⟩)).2.2 (e y₂) hy_G
  obtain ⟨q⟩ := (isTree_induce_cycRoot_ne hG hw').connected.preconnected ⟨_, hx_ne⟩ ⟨_, hy_ne⟩
  have hq_not : w' ∉ (q.map ⟨Subtype.val, fun h ↦ h⟩).support := fun hwm ↦ by
    rw [Walk.support_map] at hwm
    rcases List.mem_map.mp hwm with ⟨u, _, huw⟩
    change u.1 = w' at huw
    exact u.2 (by rw [huw, cycRoot_of_mem_cycleSet hG hw'])
  let q_del := liftWalkDeleteVertex (q.map ⟨Subtype.val, fun h ↦ h⟩) (e x₁).2 (e x₂).2 hq_not
  exact ⟨(q_del.map e.symm.toHom).copy (e.symm_apply_apply x₁) (e.symm_apply_apply x₂)⟩

/-- Deleting a vertex `v'` whose card has one non-isolated component shortens paths by at most 2. -/
theorem walk_avoid_split_at_vertex {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) (v' : V)
    (hconn : ∀ x₁ y₁ x₂ y₂ : {u : V // u ≠ v'},
      (T.deleteVertex v').Adj x₁ y₁ → (T.deleteVertex v').Adj x₂ y₂ →
      (T.deleteVertex v').Reachable x₁ x₂)
    {u₁ u₂ : V} {P : T.Walk u₁ u₂} (hP : P.IsPath) (hv' : v' ∈ P.support) :
    P.length ≤ 1 ∨
      ∃ (a b : V) (Q : T.Walk a b),
        Q.IsPath ∧ v' ∉ Q.support ∧ (∀ z ∈ Q.support, z ∈ P.support) ∧ P.length ≤ Q.length + 2 := by
  classical
  let P₁ := P.takeUntil v' hv'
  let P₂ := P.dropUntil v' hv'
  have hP₁ : P₁.IsPath := hP.takeUntil hv'
  have hP₂ : P₂.IsPath := hP.dropUntil hv'
  have hP_len : P₁.length + P₂.length = P.length := by
    rw [← Walk.length_append, Walk.take_spec P hv']
  have hnot_both : ¬ (2 ≤ P₁.length ∧ 2 ≤ P₂.length) := by
    rintro ⟨h1, h2⟩
    have hP₁_rev : P₁.reverse.IsPath := hP₁.reverse
    have hrev_len : P₁.reverse.length = P₁.length := Walk.length_reverse P₁
    cases hrev : P₁.reverse with
    | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
    | @cons _ b₁ _ hadj₁ r₁ =>
      cases hr₁ : r₁ with
      | nil => rw [hrev, hr₁] at hrev_len; simp at hrev_len; omega
      | @cons _ a₁ _ hadj₁' _ =>
        cases h2c : P₂ with
        | nil => rw [h2c] at h2; simp at h2
        | @cons _ b₂ _ hadj₂ r₂ =>
          cases hr₂ : r₂ with
          | nil => rw [h2c, hr₂] at h2; simp at h2
          | @cons _ a₂ _ hadj₂' _ =>
            have hb₁_ne : b₁ ≠ v' := (T.ne_of_adj hadj₁).symm
            have ha₁_ne : a₁ ≠ v' := by
              rw [hrev, hr₁] at hP₁_rev
              have hnd := hP₁_rev.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
            have hb₂_ne : b₂ ≠ v' := (T.ne_of_adj hadj₂).symm
            have ha₂_ne : a₂ ≠ v' := by
              rw [h2c, hr₂] at hP₂
              have hnd := hP₂.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
            obtain ⟨Q⟩ := hconn ⟨b₁, hb₁_ne⟩ ⟨a₁, ha₁_ne⟩ ⟨b₂, hb₂_ne⟩ ⟨a₂, ha₂_ne⟩ hadj₁' hadj₂'
            let Q₀ := Q.toPath.1
            let Q_T : T.Walk b₁ b₂ := Q₀.map ⟨Subtype.val, fun h ↦ h⟩
            have hQ_path : Q_T.IsPath := Q.toPath.2.map Subtype.val_injective
            have hv'_not_Q : v' ∉ Q_T.support := fun hm ↦ by
              rw [Walk.support_map] at hm
              rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.2 hz
            have hb₁_ne_b₂ : b₁ ≠ b₂ := by
              have hb₁_P₁ : b₁ ∈ P₁.support := by
                have : b₁ ∈ P₁.reverse.support := by rw [hrev]; simp
                rwa [Walk.support_reverse, List.mem_reverse] at this
              have hb₂_P₂_tail : b₂ ∈ P₂.support.tail := by rw [h2c]; simp
              have hP_sup : P.support = P₁.support ++ P₂.support.tail := by
                conv_lhs => rw [← Walk.take_spec P hv']
                rw [Walk.support_append]
              have hnd := hP.support_nodup
              rw [hP_sup, List.nodup_append] at hnd
              exact fun heq ↦ hnd.2.2 b₁ hb₁_P₁ b₂ hb₂_P₂_tail heq
            let W_cyc : T.Walk v' v' := Walk.cons hadj₁ (Q_T.concat hadj₂.symm)
            have hQ_cat_path : (Q_T.concat hadj₂.symm).IsPath := by
              rw [← Walk.reverse_reverse (Q_T.concat hadj₂.symm), Walk.isPath_reverse_iff,
                Walk.reverse_concat, Walk.cons_isPath_iff]
              exact ⟨hQ_path.reverse, fun hvq ↦ hv'_not_Q (by rwa [Walk.support_reverse,
                List.mem_reverse] at hvq)⟩
            have hW_cyc : W_cyc.IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨hQ_cat_path, fun hmem ↦ ?_⟩
              rw [Walk.edges_concat, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hmem
              rcases hmem with hq | heq
              · exact hv'_not_Q (Walk.fst_mem_support_of_mem_edges Q_T hq)
              · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;>
                  [exact hb₁_ne h; exact hb₁_ne_b₂ h]
            exact hT W_cyc hW_cyc
  by_cases h1 : 2 ≤ P₁.length
  · have h2 : P₂.length ≤ 1 := by omega
    have hrev_len : P₁.reverse.length = P₁.length := Walk.length_reverse P₁
    cases h1c : P₁.reverse with
    | nil => rw [h1c] at hrev_len; simp at hrev_len; omega
    | @cons _ b₁ _ hadj₁ q₁ =>
      have hP₁_rev : P₁.reverse.IsPath := hP₁.reverse
      rw [h1c] at hP₁_rev
      have hv'_not : v' ∉ q₁.support :=
        (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hP₁_rev.support_nodup)).1
      refine Or.inr ⟨b₁, u₁, q₁, hP₁_rev.of_cons, hv'_not, fun z hz ↦ ?_, ?_⟩
      · have hz_rev : z ∈ P₁.reverse.support := by
          rw [h1c, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        rw [Walk.support_reverse, List.mem_reverse] at hz_rev
        exact Walk.support_takeUntil_subset_support P hv' hz_rev
      · rw [h1c, Walk.length_cons] at hrev_len; omega
  · have h1le : P₁.length ≤ 1 := by omega
    by_cases h2 : P₂.length = 0
    · exact Or.inl (by omega)
    · cases h2c : P₂ with
      | nil => rw [h2c] at h2; simp at h2
      | @cons _ b₂ _ hadj₂ q₂ =>
        rw [h2c] at hP₂
        have hv'_not : v' ∉ q₂.support :=
          (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hP₂.support_nodup)).1
        refine Or.inr ⟨b₂, u₂, q₂, hP₂.of_cons, hv'_not, fun z hz ↦ ?_, ?_⟩
        · have hz_P₂ : z ∈ P₂.support := by
            rw [h2c, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          exact Walk.support_dropUntil_subset_support P hv' hz_P₂
        · have hq₂_len : P₂.length = q₂.length + 1 := by rw [h2c, Walk.length_cons]
          omega

private lemma maxPathEdges_deleteVertex_white1_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring1 hG cycIso) :
    maxPathEdges (G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1) ≤ cycleLen G + 1 := by
  classical
  have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
  let i₀ : Fin (cycleLen G) := ⟨0, cycleLen_pos hG⟩
  let w' := (cycIso i₀).1
  have hw' : w' ∈ cycleSet G := (cycIso i₀).2
  have hk0 : branchDeg2At G w' = 0 := branchDeg2At_zero_eq_zero_of_notMem_red1 hG cycIso hnot
  have hne_del : Nonempty {z : W // z ≠ w'} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl]; simp
    have := cycleLen_le_card G; omega
  rw [maxPathEdges_le_iff]
  intro u v P hP
  let P_G : G.Walk u.1 v.1 := P.map ⟨Subtype.val, fun h ↦ h⟩
  have hPG_path : P_G.IsPath := hP.map Subtype.val_injective
  have hw'_not : w' ∉ P_G.support := fun hm ↦ by
    rw [Walk.support_map] at hm
    rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.2 hz
  rw [show P.length = P_G.length from (Walk.length_map _ P).symm]
  rcases unicyclic_path_decomp_avoiding hG cycIso hPG_path hw'_not with
    ⟨i, hi⟩ | ⟨a, b, ha1, hab, u_end, v_end, pa, pb, hpa, hpa_br, hpb, hpb_br, hlen, _⟩
  · by_cases hi0 : i = i₀
    · subst hi0
      cases hcons : P with
      | nil => simp [P_G, hcons]
      | @cons _ y _ hadj _ =>
        have hx_br : u.1 ∈ branchNonRoot G w' :=
          mem_branchNonRoot_iff.mpr ⟨mem_branchSet_iff.mp (hi u.1 P_G.start_mem_support), u.2⟩
        exact ((adj_and_degree_eq_one_of_branchDeg2At_eq_zero hG hw' hk0 hx_br).2.2 y hadj).elim
    · have ha1 : 1 ≤ i.1 := by
        by_contra! h0; exact hi0 (Fin.ext (by dsimp [i₀]; omega))
      have hlen_i := length_le_branchDeg2At_add_two_of_isPath_branchSet hPG_path hi
      have hbnd := (branchDeg2At_bounds_of_notMem_red1 hG cycIso hnot (a := i) ha1).1
      have := i.2; omega
  · have ha_bnd := (branchDeg2At_bounds_of_notMem_red1 hG cycIso hnot (a := a) ha1).1
    have hb_bnd := (branchDeg2At_bounds_of_notMem_red1 hG cycIso hnot (a := b) (by omega)).2
    have hpa_le := (length_le_branchHeight_of_isPath hpa hpa_br).trans
      (branchHeight_le_branchDeg2At_add_one hG (cycIso a).2)
    have hpb_le := (length_le_branchHeight_of_isPath hpb hpb_br).trans
      (branchHeight_le_branchDeg2At_add_one hG (cycIso b).2)
    have := b.2; omega

/-- In the tree-vs-unicyclic setting (`k ≥ n / 2 + 2`), every simple path in `T` has edge length
at most `cycleLen G + 3`. -/
theorem maxPathEdges_tree_le_cycleLen_add_three {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    maxPathEdges T ≤ cycleLen G + 3 := by
  classical
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  obtain ⟨cycIso, v', _, _, ⟨e⟩, hnot⟩ := exists_commonCard_notMem_red hT hG φ hScard hk
    hiso (redColoring1 hG) (card_redColoring1_le hG) (zero_notMem_redColoring1_rotate hG)
  let w' := (cycIso ⟨0, cycleLen_pos hG⟩).1
  have hw' : w' ∈ cycleSet G := (cycIso ⟨0, cycleLen_pos hG⟩).2
  have hk0 : branchDeg2At G w' = 0 := branchDeg2At_zero_eq_zero_of_notMem_red1 hG cycIso hnot
  have hdel_le : maxPathEdges (T.deleteVertex v') ≤ cycleLen G + 1 := by
    rw [maxPathEdges_eq_of_iso e]
    exact maxPathEdges_deleteVertex_white1_le hG cycIso hnot
  have : Nonempty V := hT.nonempty
  rw [maxPathEdges_le_iff]
  intro u₁ u₂ P hP
  by_cases hv' : v' ∈ P.support
  · have hconn : ∀ x₁ y₁ x₂ y₂ : {u : V // u ≠ v'},
        (T.deleteVertex v').Adj x₁ y₁ → (T.deleteVertex v').Adj x₂ y₂ →
        (T.deleteVertex v').Reachable x₁ x₂ := fun _ _ _ _ hx hy ↦
      reachable_of_adj_in_deleteVertex_branchDeg2_zero hG hw' hk0 e hx hy
    rcases walk_avoid_split_at_vertex hT.isAcyclic v' hconn hP hv' with
      hle1 | ⟨a, b, Q, hQ, hv'_not, _, hlen⟩
    · omega
    · have ha : a ≠ v' := fun h ↦ hv'_not (h ▸ Q.start_mem_support)
      have hb : b ≠ v' := fun h ↦ hv'_not (h ▸ Q.end_mem_support)
      have hQ_del := length_le_maxPathEdges_of_isPath (liftWalkDeleteVertex_isPath hQ ha hb hv'_not)
      rw [liftWalkDeleteVertex_length] at hQ_del; omega
  · have hu₁ : u₁ ≠ v' := fun h ↦ hv' (h ▸ P.start_mem_support)
    have hu₂ : u₂ ≠ v' := fun h ↦ hv' (h ▸ P.end_mem_support)
    have hP_del := length_le_maxPathEdges_of_isPath (liftWalkDeleteVertex_isPath hP hu₁ hu₂ hv')
    rw [liftWalkDeleteVertex_length] at hP_del; omega

/-- In the tree-vs-unicyclic setting (`k ≥ n / 2 + 2`), every simple path in `T` has vertex length
at most `cycleLen G + 4`. -/
theorem maxPathVerts_tree_le_cycleLen_add_four {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    maxPathVerts T ≤ cycleLen G + 4 := by
  have : Nonempty V := hT.nonempty
  rw [maxPathVerts_eq_add_one]
  exact Nat.add_le_add_right (maxPathEdges_tree_le_cycleLen_add_three hT hG hk hcomm) 1

/-- Every common card `G.deleteVertex w` (`T.deleteVertex v ≃g G.deleteVertex w`) has
`maxPathEdges (G.deleteVertex w) ≤ cycleLen G + 3`. -/
theorem maxPathEdges_deleteVertex_le_cycleLen_add_three {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {v : V} {w : W}
    (hiso : Nonempty (T.deleteVertex v ≃g G.deleteVertex w)) :
    maxPathEdges (G.deleteVertex w) ≤ cycleLen G + 3 := by
  obtain ⟨e⟩ := hiso
  rw [← maxPathEdges_eq_of_iso e]
  exact (maxPathEdges_deleteVertex_le T v).trans
    (maxPathEdges_tree_le_cycleLen_add_three hT hG hk hcomm)


end Papers.arxiv_2311_16665
