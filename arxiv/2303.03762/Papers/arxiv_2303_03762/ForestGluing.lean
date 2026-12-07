module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning Good Forest Assembly and Core-to-Forest Gluing

Combinatorial assembly of spanning `(k, U)`-good forests and core-to-forest `[2, k]`-spanning tree
gluing across a vertex subset `S` and connected components of `G - S`.

## Main declarations

- `exists_spanningGoodForest_of_singletonGoodTree`,
  `exists_spanningGoodForestPartition_of_forest`,
  `exists_spanningGoodForest_of_star_and_components`
- `exists_isSpanningStemFreeTree_of_coreTree_and_forest`,
  `exists_isSpanningStemFreeTree_of_coreTree_and_componentForests`,
  `exists_isSpanningStemFreeTree_of_coreTree_and_componentGoodTrees`

## Source correspondence

Corresponds to the forest-partition and core-to-component tree-gluing constructions in
`arXiv:2303.03762v4` (`Part2_202412.tex`, `\label{lem-3-2}` lines
465–479, `\label{cl-3-case1-largedeg}` lines 758–770, Section 3 Case 2 lines 918–1046, and
Section 4 lines 1225–1241).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Rooted-Tree Parent-Pointer Helpers -/

private def induceEqIso {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S = T) :
    G.induce S ≃g G.induce T :=
  { toFun x := ⟨x.1, h ▸ x.2⟩, invFun y := ⟨y.1, h.symm ▸ y.2⟩,
    left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }

private lemma parentTree_treeParent_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    parentTree r (hT.treeParent r) = T := by
  ext u v; rw [parentTree_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hu, rfl⟩ ↦ (hT.adj_treeParent hu).symm)
    fun ⟨hv, rfl⟩ ↦ hT.adj_treeParent hv, fun hadj ↦ ⟨T.ne_of_adj hadj, ?_⟩⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
  · exact Or.inr ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩
  · exact Or.inl ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩

private lemma treeParent_vertexLength_lt {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∀ w ≠ r, T.vertexLength r (hT.treeParent r w) < T.vertexLength r w := fun w hw ↦ by
  have := hT.vertexLength_treeParent_add_one (o := r) hw; omega

private lemma ncard_neighborSet_tree_root {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r : W) : (T.neighborSet r).ncard = {z : W | z ≠ r ∧ hT.treeParent r z = r}.ncard := by
  conv_lhs => rw [← parentTree_treeParent_eq hT r]
  exact ncard_neighborSet_parentTree_root r (hT.treeParent r)

private lemma ncard_neighborSet_tree_of_ne {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {r w : W} (hwr : w ≠ r) :
    (T.neighborSet w).ncard = 1 + {z : W | z ≠ r ∧ hT.treeParent r z = w}.ncard := by
  conv_lhs => rw [← parentTree_treeParent_eq hT r]
  exact ncard_neighborSet_parentTree_of_ne (treeParent_vertexLength_lt hT r) hwr

/-! ### 2. Parent-Pointer Good Forest Representation -/

private structure GoodForestData (k : ℕ) {W : Type*} (G : SimpleGraph W) (U : Set W) where
  part : W → U
  part_id : ∀ u : U, part u.1 = u
  parent : W → W
  part_parent : ∀ w : W, part (parent w) = part w
  adj_parent : ∀ w : W, w ≠ (part w).1 → G.Adj w (parent w)
  height : W → ℕ
  height_lt : ∀ w : W, w ≠ (part w).1 → height (parent w) < height w
  root_children : ∀ u : U, k ≤ {z : W | z ≠ (part z).1 ∧ parent z = u.1}.ncard
  nonroot_children : ∀ w : W, w ∉ U →
    {z : W | z ≠ (part z).1 ∧ parent z = w}.ncard = 0 ∨
      k ≤ {z : W | z ≠ (part z).1 ∧ parent z = w}.ncard

private def GoodForestData.mono {k : ℕ} {W : Type*} {G₁ G₂ : SimpleGraph W} {U : Set W}
    (hle : G₁ ≤ G₂) (d : GoodForestData k G₁ U) : GoodForestData k G₂ U :=
  { d with adj_parent := fun w hw ↦ hle (d.adj_parent w hw) }

private def GoodForestData.toGraph {k : ℕ} {W : Type*} {G : SimpleGraph W} {U : Set W}
    (d : GoodForestData k G U) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ((x ≠ (d.part x).1 ∧ d.parent x = y) ∨ (y ≠ (d.part y).1 ∧ d.parent y = x))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma GoodForestData.mem_U_iff_eq_part {k : ℕ} {W : Type*} {G : SimpleGraph W} {U : Set W}
    (d : GoodForestData k G U) (w : W) : w ∈ U ↔ w = (d.part w).1 :=
  ⟨fun hw ↦ (congrArg Subtype.val (d.part_id ⟨w, hw⟩)).symm, fun h ↦ h ▸ (d.part w).2⟩

private lemma GoodForestData.fiberTree_eq {k : ℕ} {W : Type*} {G : SimpleGraph W} {U : Set W}
    (d : GoodForestData k G U) (u : U) :
    d.toGraph.induce {w : W | d.part w = u} = parentTree ⟨u.1, d.part_id u⟩
      (fun x : {w : W | d.part w = u} ↦ ⟨d.parent x.1, (d.part_parent x.1).trans x.2⟩) := by
  ext a b; simp only [induce_adj, GoodForestData.toGraph, parentTree_adj]
  rw [congrArg Subtype.val a.2, congrArg Subtype.val b.2]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun hab ↦ hne (congrArg Subtype.val hab),
      h.imp (fun ⟨h1, h2⟩ ↦ ⟨fun ha ↦ h1 (congrArg Subtype.val ha), Subtype.ext h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨fun hb ↦ h1 (congrArg Subtype.val hb), Subtype.ext h2⟩)⟩,
    fun ⟨hne, h⟩ ↦ ⟨fun hab ↦ hne (Subtype.ext hab),
      h.imp (fun ⟨h1, h2⟩ ↦ ⟨fun ha ↦ h1 (Subtype.ext ha), congrArg Subtype.val h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨fun hb ↦ h1 (Subtype.ext hb), congrArg Subtype.val h2⟩)⟩⟩

private lemma GoodForestData.fiber_isSpanningGoodTree {k : ℕ} {W : Type*} [Finite W]
    {G : SimpleGraph W} {U : Set W} (d : GoodForestData k G U) (u : U) :
    IsSpanningGoodTree k {⟨u.1, d.part_id u⟩} (G.induce {w : W | d.part w = u})
      (d.toGraph.induce {w : W | d.part w = u}) := by
  let S_u : Set W := {w : W | d.part w = u}
  let r_u : S_u := ⟨u.1, d.part_id u⟩
  let p_u : S_u → S_u := fun x ↦ ⟨d.parent x.1, (d.part_parent x.1).trans x.2⟩
  let ρ_u : S_u → ℕ := fun x ↦ d.height x.1
  have hρ : ∀ x : S_u, x ≠ r_u → ρ_u (p_u x) < ρ_u x := fun x hxr ↦
    d.height_lt x.1 (by rw [x.2]; exact fun h ↦ hxr (Subtype.ext h))
  have hle : parentTree r_u p_u ≤ G.induce S_u := parentTree_le fun x hxr ↦
    d.adj_parent x.1 (by rw [x.2]; exact fun h ↦ hxr (Subtype.ext h))
  have hch_nc : ∀ x : S_u, {z : S_u | z ≠ r_u ∧ p_u z = x}.ncard =
      {z : W | z ≠ (d.part z).1 ∧ d.parent z = x.1}.ncard := fun x ↦ by
    have hch_eq : Subtype.val '' {z : S_u | z ≠ r_u ∧ p_u z = x} =
        {z : W | z ≠ (d.part z).1 ∧ d.parent z = x.1} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred, r_u, p_u]
      refine ⟨fun ⟨y, ⟨hyr, hyp⟩, hyz⟩ ↦ ?_, fun ⟨hzr, hzp⟩ ↦ ?_⟩
      · subst hyz; rw [y.2]; exact ⟨fun h ↦ hyr (Subtype.ext h), congrArg Subtype.val hyp⟩
      · have hzu : d.part z = u := by rw [← d.part_parent z, hzp, x.2]
        exact ⟨⟨z, hzu⟩, ⟨fun h ↦ hzr ((congrArg Subtype.val h).trans
          (congrArg Subtype.val hzu.symm)), Subtype.ext hzp⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hch_eq]
  rw [d.fiberTree_eq u]
  refine isSpanningGoodTree_iff.mpr ⟨hle, isGoodTree_iff.mpr
    ⟨isTree_parentTree_of_lt hρ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hxr : x ≠ r_u := Set.mem_singleton_iff.not.mp hx
    have hxU : x.1 ∉ U := fun hm ↦ hxr (Subtype.ext
      (((d.mem_U_iff_eq_part x.1).mp hm).trans (congrArg Subtype.val x.2)))
    rw [ncard_neighborSet_parentTree_of_ne hρ hxr, hch_nc x]
    rcases d.nonroot_children x.1 hxU with h0 | hk_le <;> [exact Or.inl (by omega);
      exact Or.inr (by omega)]
  · rw [Set.mem_singleton_iff.mp hx, ncard_neighborSet_parentTree_root, hch_nc r_u]
    exact d.root_children u

private lemma GoodForestData.ofSingletonGoodTree {k : ℕ} {W : Type*} [Finite W]
    {G T : SimpleGraph W} {u₀ : W} (hT : IsSpanningGoodTree k {u₀} G T) :
    Nonempty (GoodForestData k G {u₀}) := by
  obtain ⟨hT_le, hT_good⟩ := isSpanningGoodTree_iff.mp hT
  obtain ⟨hT_tree, hT_out, hT_in⟩ := isGoodTree_iff.mp hT_good
  refine ⟨{
    part := fun _ ↦ ⟨u₀, rfl⟩
    part_id := fun u ↦ Subtype.ext (Set.mem_singleton_iff.mp u.2).symm
    parent := hT_tree.treeParent u₀, part_parent := fun _ ↦ rfl
    adj_parent := fun w hw ↦ hT_le (hT_tree.adj_treeParent hw).symm
    height := T.vertexLength u₀
    height_lt := fun w hw ↦ treeParent_vertexLength_lt hT_tree u₀ w hw
    root_children := fun u ↦ by
      change k ≤ {z : W | z ≠ u₀ ∧ hT_tree.treeParent u₀ z = u.1}.ncard
      rw [Set.mem_singleton_iff.mp u.2, ← ncard_neighborSet_tree_root hT_tree u₀]
      exact hT_in u₀ rfl
    nonroot_children := fun w hw ↦ by
      have hout := hT_out w hw
      rw [ncard_neighborSet_tree_of_ne hT_tree (Set.mem_singleton_iff.not.mp hw)] at hout
      change {z : W | z ≠ u₀ ∧ hT_tree.treeParent u₀ z = w}.ncard = 0 ∨
        k ≤ {z : W | z ≠ u₀ ∧ hT_tree.treeParent u₀ z = w}.ncard
      omega }⟩

private lemma GoodForestData.ofComponents {k : ℕ} {W : Type*} {H : SimpleGraph W} {U : Set W}
    (dQ : ∀ Q : H.ConnectedComponent, GoodForestData k (H.induce Q.supp) {z : Q.supp | z.1 ∈ U}) :
    Nonempty (GoodForestData k H U) := by
  let part : W → U := fun w ↦
    let q := (dQ (H.connectedComponentMk w)).part ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
    ⟨q.1.1, q.2⟩
  let parent : W → W := fun w ↦
    ((dQ (H.connectedComponentMk w)).parent ⟨w, ConnectedComponent.connectedComponentMk_mem⟩).1
  let height : W → ℕ := fun w ↦
    (dQ (H.connectedComponentMk w)).height ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
  have hpart_eq : ∀ (Q : H.ConnectedComponent) (x : Q.supp),
      (part x.1).1 = ((dQ Q).part x).1.1 := by
    rintro Q ⟨x, hx⟩; cases (ConnectedComponent.mem_supp_iff Q x).mp hx; rfl
  have hparent_eq : ∀ (Q : H.ConnectedComponent) (x : Q.supp),
      parent x.1 = ((dQ Q).parent x).1 := by
    rintro Q ⟨x, hx⟩; cases (ConnectedComponent.mem_supp_iff Q x).mp hx; rfl
  have hheight_eq : ∀ (Q : H.ConnectedComponent) (x : Q.supp),
      height x.1 = (dQ Q).height x := by
    rintro Q ⟨x, hx⟩; cases (ConnectedComponent.mem_supp_iff Q x).mp hx; rfl
  have hch_Q : ∀ (Q : H.ConnectedComponent) (wQ : Q.supp),
      {z : W | z ≠ (part z).1 ∧ parent z = wQ.1}.ncard =
        {z : Q.supp | z ≠ ((dQ Q).part z).1 ∧ (dQ Q).parent z = wQ}.ncard := fun Q wQ ↦ by
    have heq : {z : W | z ≠ (part z).1 ∧ parent z = wQ.1} =
        Subtype.val '' {z : Q.supp | z ≠ ((dQ Q).part z).1 ∧ (dQ Q).parent z = wQ} := by
      ext z; simp only [Set.mem_ofPred, Set.mem_image]
      refine ⟨fun ⟨hzr, hpEq⟩ ↦ ?_, fun ⟨q, ⟨hqr, hqp⟩, hqz⟩ ↦ ?_⟩
      · let Qz := H.connectedComponentMk z
        let zQ : Qz.supp := ⟨z, ConnectedComponent.connectedComponentMk_mem⟩
        have hne : zQ ≠ ((dQ Qz).part zQ).1 := fun h ↦
          hzr ((congrArg Subtype.val h).trans (hpart_eq Qz zQ).symm)
        have hadj : H.Adj z wQ.1 := hpEq ▸ hparent_eq Qz zQ ▸ (dQ Qz).adj_parent zQ hne
        let z' : Q.supp := ⟨z, Q.mem_supp_of_adj_mem_supp wQ.2 hadj.symm⟩
        exact ⟨z', ⟨fun h ↦ hzr ((congrArg Subtype.val h).trans (hpart_eq Q z').symm),
          Subtype.ext ((hparent_eq Q z').symm.trans hpEq)⟩, rfl⟩
      · subst hqz
        exact ⟨fun h ↦ hqr (Subtype.ext (h.trans (hpart_eq Q q))),
          (hparent_eq Q q).trans (congrArg Subtype.val hqp)⟩
    rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨{
    part := part
    part_id := fun u ↦ Subtype.ext (congrArg (fun q ↦ q.1.1)
      ((dQ (H.connectedComponentMk u.1)).part_id
        ⟨⟨u.1, ConnectedComponent.connectedComponentMk_mem⟩, u.2⟩))
    parent := parent
    part_parent := fun w ↦ by
      let Q := H.connectedComponentMk w
      let wQ : Q.supp := ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
      apply Subtype.ext
      rw [hparent_eq Q wQ, hpart_eq Q ((dQ Q).parent wQ), hpart_eq Q wQ, (dQ Q).part_parent wQ]
    adj_parent := fun w hwr ↦
      (dQ (H.connectedComponentMk w)).adj_parent ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
        fun h ↦ hwr (congrArg Subtype.val h)
    height := height
    height_lt := fun w hwr ↦ by
      let Q := H.connectedComponentMk w
      let wQ : Q.supp := ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
      rw [hparent_eq Q wQ, hheight_eq Q ((dQ Q).parent wQ), hheight_eq Q wQ]
      exact (dQ Q).height_lt wQ fun h ↦ hwr (congrArg Subtype.val h)
    root_children := fun u ↦ by
      let Q := H.connectedComponentMk u.1
      let uQ : Q.supp := ⟨u.1, ConnectedComponent.connectedComponentMk_mem⟩
      rw [show u.1 = uQ.1 from rfl, hch_Q Q uQ]; exact (dQ Q).root_children ⟨uQ, u.2⟩
    nonroot_children := fun w hwU ↦ by
      let Q := H.connectedComponentMk w
      let wQ : Q.supp := ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
      rw [show w = wQ.1 from rfl, hch_Q Q wQ]; exact (dQ Q).nonroot_children wQ hwU }⟩

private lemma GoodForestData.ofSingletonComponents {k : ℕ} {W : Type*} [Finite W]
    {F H : SimpleGraph W} (hle : F ≤ H) {U : Set W}
    (hcomp : ∀ C : F.ConnectedComponent,
      (C.supp ∩ U).ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U} (F.induce C.supp)) :
    Nonempty (GoodForestData k H U) := by
  classical
  have hdC : ∀ C : F.ConnectedComponent,
      Nonempty (GoodForestData k (F.induce C.supp) {z : C.supp | z.1 ∈ U}) := fun C ↦ by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hcomp C).1
    have hw_in : w ∈ C.supp ∩ U := hw ▸ Set.mem_singleton w
    let u0 : C.supp := ⟨w, hw_in.1⟩
    have hset : ({z : C.supp | z.1 ∈ U} : Set C.supp) = {u0} := by
      ext z; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      exact ⟨fun hzU ↦ Subtype.ext (Set.mem_singleton_iff.mp (hw ▸ ⟨z.2, hzU⟩)),
        fun hzu ↦ hzu ▸ hw_in.2⟩
    have hspan : IsSpanningGoodTree k {u0} (F.induce C.supp) (F.induce C.supp) :=
      isSpanningGoodTree_iff.mpr ⟨le_rfl, hset ▸ (hcomp C).2⟩
    exact hset.symm ▸ GoodForestData.ofSingletonGoodTree hspan
  obtain ⟨d_F⟩ := GoodForestData.ofComponents (H := F) (U := U) fun C ↦ Classical.choice (hdC C)
  exact ⟨d_F.mono hle⟩

private lemma part_eq_of_toGraphWalk {k : ℕ} {W : Type*} {G : SimpleGraph W} {U : Set W}
    (d : GoodForestData k G U) : ∀ {x y : W}, d.toGraph.Walk x y → d.part x = d.part y
  | _, _, .nil => rfl
  | x, _, .cons (v := z) ⟨_, h⟩ q => by
    have hxz : d.part x = d.part z := h.elim (fun ⟨_, hpy⟩ ↦ by rw [← hpy, d.part_parent x])
      fun ⟨_, hpx⟩ ↦ by rw [← hpx, d.part_parent z]
    exact hxz.trans (part_eq_of_toGraphWalk d q)

private lemma GoodForestData.toGraph_props {k : ℕ} {W : Type*} [Finite W] {H : SimpleGraph W}
    {U : Set W} (d : GoodForestData k H U) :
    d.toGraph ≤ H ∧ d.toGraph.IsAcyclic ∧ Nat.card d.toGraph.ConnectedComponent = U.ncard ∧
      ∀ C : d.toGraph.ConnectedComponent,
        (C.supp ∩ U).ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U} (d.toGraph.induce C.supp) := by
  classical
  have hle : d.toGraph ≤ H := fun x y ⟨_, h⟩ ↦
    h.elim (fun ⟨hxr, hpy⟩ ↦ hpy ▸ d.adj_parent x hxr)
      fun ⟨hyr, hpx⟩ ↦ (hpx ▸ d.adj_parent y hyr).symm
  have hacyc : d.toGraph.IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq d.height fun v x y ⟨_, hx⟩ ⟨_, hy⟩ hlex hley ↦
      (hx.resolve_right fun ⟨hxr, hpx⟩ ↦ Nat.not_lt.mpr hlex (hpx ▸ d.height_lt x hxr)).2.symm.trans
        (hy.resolve_right fun ⟨hyr, hpy⟩ ↦ Nat.not_lt.mpr hley (hpy ▸ d.height_lt y hyr)).2
  have hreach : ∀ x y : W, d.toGraph.Reachable x y ↔ d.part x = d.part y := fun x y ↦ by
    refine ⟨fun ⟨p⟩ ↦ part_eq_of_toGraphWalk d p, fun h ↦ ?_⟩
    obtain ⟨p⟩ := (isGoodTree_iff.mp (isSpanningGoodTree_iff.mp
      (d.fiber_isSpanningGoodTree (d.part x))).2).1.connected ⟨x, rfl⟩ ⟨y, h.symm⟩
    exact (p.map (Embedding.induce {w : W | d.part w = d.part x}).toHom).reachable
  have hbij : Function.Bijective (fun u : U ↦ d.toGraph.connectedComponentMk u.1) :=
    ⟨fun u₁ u₂ hEq ↦ by
      have hr := (hreach u₁.1 u₂.1).mp (ConnectedComponent.exact hEq)
      rwa [d.part_id u₁, d.part_id u₂] at hr,
    fun C ↦ by
      obtain ⟨w, rfl⟩ := C.exists_rep
      exact ⟨d.part w, ConnectedComponent.sound ((hreach _ _).mpr (d.part_id (d.part w)))⟩⟩
  have hcard : Nat.card d.toGraph.ConnectedComponent = U.ncard := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_coe_set_eq]
  refine ⟨hle, hacyc, hcard, fun C ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hbij.2 C
  have hsupp : (d.toGraph.connectedComponentMk u.1).supp = {w : W | d.part w = u} := by
    ext w; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hreach, d.part_id u]
  have hinter : (d.toGraph.connectedComponentMk u.1).supp ∩ U = {u.1} := by
    ext w; simp only [hsupp, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp, hwU⟩ ↦ congrArg Subtype.val ((d.part_id ⟨w, hwU⟩).symm.trans hp),
      fun hwu ↦ hwu ▸ ⟨d.part_id u, u.2⟩⟩
  refine ⟨by rw [hinter, Set.ncard_singleton], ?_⟩
  let eIso := induceEqIso d.toGraph hsupp.symm
  have himg : eIso '' ({⟨u.1, d.part_id u⟩} : Set {w : W | d.part w = u}) =
      {x : (d.toGraph.connectedComponentMk u.1).supp | x.1 ∈ U} := by
    ext x; simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_ofPred, eIso, induceEqIso]
    refine ⟨fun ⟨_, h, hxe⟩ ↦ ?_, fun hxU ↦ ⟨⟨u.1, d.part_id u⟩, rfl, Subtype.ext ?_⟩⟩
    · subst h; have hx1 : x.1 = u.1 := congrArg Subtype.val hxe.symm; rw [hx1]; exact u.2
    · exact (Set.mem_singleton_iff.mp (hinter ▸ ⟨x.2, hxU⟩)).symm
  have hg := (isGoodTree_iff_of_iso eIso).mp
    (isSpanningGoodTree_iff.mp (d.fiber_isSpanningGoodTree u)).2
  rwa [himg] at hg

/-! ### 3. Spanning Good Forest Partition and Star-Component Assembly -/

/-- A spanning `(k, {u₀})`-good tree forms a `1`-component spanning `(k, {u₀})`-good forest. -/
theorem exists_spanningGoodForest_of_singletonGoodTree {W : Type*} [Finite W] {k : ℕ}
    {H T : SimpleGraph W} {u₀ : W} (hT : IsSpanningGoodTree k {u₀} H T) :
    ∃ F : SimpleGraph W, F ≤ H ∧ F.IsAcyclic ∧
      Nat.card F.ConnectedComponent = ({u₀} : Set W).ncard ∧
      ∀ C : F.ConnectedComponent, (C.supp ∩ {u₀}).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1 ∈ ({u₀} : Set W)} (F.induce C.supp) := by
  obtain ⟨d⟩ := GoodForestData.ofSingletonGoodTree hT; exact ⟨d.toGraph, d.toGraph_props⟩

/-- Any subgraph `F ≤ G` whose connected components `C` each meet `U` in one vertex and induce a
`(k, V(C) ∩ U)`-good tree induces a `U`-indexed vertex partition into spanning good trees. -/
theorem exists_spanningGoodForestPartition_of_forest {V : Type*} [Finite V] {k : ℕ}
    {G F : SimpleGraph V} (hFG : F ≤ G) {U : Set V}
    (hcomp : ∀ C : F.ConnectedComponent,
      (C.supp ∩ U).ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U} (F.induce C.supp)) :
    ∃ (part : V → U) (hpart : ∀ u : U, part u.1 = u)
      (F_part : ∀ u : U, SimpleGraph {v : V | part v = u}),
      ∀ u : U, IsSpanningGoodTree k {⟨u.1, hpart u⟩}
        (G.induce {v : V | part v = u}) (F_part u) := by
  obtain ⟨d⟩ := GoodForestData.ofSingletonComponents hFG hcomp
  exact ⟨d.part, d.part_id, fun u ↦ d.toGraph.induce {v : V | d.part v = u},
    d.fiber_isSpanningGoodTree⟩

/-- Inductive star-and-component assembly for Lemma 6: combining `{u_t} ∪ X` (`|X| = k`,
`X ⊆ N_H(u_t) \ U'`) with good forests on components of `H - ({u_t} ∪ X)` meeting `U'` and
neighbor-rooted good forests on components disjoint from `U'` yields a spanning `(k, U')`-good
forest of `H`. -/
theorem exists_spanningGoodForest_of_star_and_components {W : Type*} [Finite W] {k : ℕ}
    {H : SimpleGraph W} {U' : Set W} {u_t : W} (hu_t : u_t ∈ U') {X : Set W}
    (hX_sdiff : X ⊆ H.neighborSet u_t \ U') (hX_card : X.ncard = k)
    (hC1 : ∀ C : (H.induce (insert u_t X)ᶜ).ConnectedComponent,
      ({z : C.supp | z.1.1 ∈ U'}).Nonempty →
      ∃ F_C : SimpleGraph C.supp, F_C ≤ (H.induce (insert u_t X)ᶜ).induce C.supp ∧
        ∀ Q : F_C.ConnectedComponent, (Q.supp ∩ {z : C.supp | z.1.1 ∈ U'}).ncard = 1 ∧
          IsGoodTree k {y : Q.supp | y.1.1.1 ∈ U'} (F_C.induce Q.supp))
    (hC2 : ∀ C : (H.induce (insert u_t X)ᶜ).ConnectedComponent,
      ¬ ({z : C.supp | z.1.1 ∈ U'}).Nonempty →
      ∃ (vC : C.supp) (F_C : SimpleGraph C.supp), H.Adj u_t vC.1.1 ∧
        F_C ≤ (H.induce (insert u_t X)ᶜ).induce C.supp ∧
        ∀ Q : F_C.ConnectedComponent, (Q.supp ∩ {vC}).ncard = 1 ∧
          IsGoodTree k {y : Q.supp | y.1 ∈ ({vC} : Set C.supp)} (F_C.induce Q.supp)) :
    ∃ F : SimpleGraph W, F ≤ H ∧ F.IsAcyclic ∧ Nat.card F.ConnectedComponent = U'.ncard ∧
      ∀ C : F.ConnectedComponent,
        (C.supp ∩ U').ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U'} (F.induce C.supp) := by
  classical
  have hu_notMem_X : u_t ∉ X := fun h ↦ (hX_sdiff h).2 hu_t
  let D : Set W := insert u_t X
  let R : Set W := Dᶜ
  let H_R : SimpleGraph R := H.induce R
  let U_C : ∀ C : H_R.ConnectedComponent, Set C.supp := fun C ↦ {z : C.supp | z.1.1 ∈ U'}
  let vC := fun C (hn : ¬ (U_C C).Nonempty) ↦ (hC2 C hn).choose
  let U_aug : Set R := {x : R | x.1 ∈ U' ∨
    ∃ hn : ¬ (U_C (H_R.connectedComponentMk x)).Nonempty,
      (⟨x, ConnectedComponent.connectedComponentMk_mem⟩ : _) = vC _ hn}
  have hUaug_C : ∀ C : H_R.ConnectedComponent,
      {z : C.supp | z.1 ∈ U_aug} = if hne : (U_C C).Nonempty then U_C C else {vC C hne} := by
    intro C; ext ⟨x, hxC⟩; cases (ConnectedComponent.mem_supp_iff C x).mp hxC
    by_cases hne : (U_C (H_R.connectedComponentMk x)).Nonempty
    · simp only [hne, ↓reduceDIte]
      exact ⟨fun h ↦ h.elim id fun ⟨hn, _⟩ ↦ absurd hne hn, Or.inl⟩
    · simp only [hne, ↓reduceDIte, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun hxU ↦ absurd ⟨⟨x, hxC⟩, hxU⟩ hne) fun ⟨_, hxv⟩ ↦ hxv,
        fun hxv ↦ Or.inr ⟨hne, hxv⟩⟩
  have hd_C : ∀ C : H_R.ConnectedComponent,
      Nonempty (GoodForestData k (H_R.induce C.supp) {z : C.supp | z.1 ∈ U_aug}) := fun C ↦ by
    rw [hUaug_C C]; split_ifs with hne
    · obtain ⟨F_C, hle, hcomp⟩ := hC1 C hne
      exact GoodForestData.ofSingletonComponents hle hcomp
    · obtain ⟨F_C, _, hle, hcomp⟩ := (hC2 C hne).choose_spec
      exact GoodForestData.ofSingletonComponents hle hcomp
  obtain ⟨d_R⟩ := GoodForestData.ofComponents (H := H_R) (U := U_aug)
    fun C ↦ Classical.choice (hd_C C)
  have hUaug_adj : ∀ r : U_aug, r.1.1 ∉ U' → H.Adj u_t r.1.1 := fun r hrU ↦ by
    obtain ⟨hn, hrv⟩ := r.2.resolve_left hrU
    obtain ⟨_, hadj, _, _⟩ := (hC2 (H_R.connectedComponentMk r.1) hn).choose_spec
    rwa [← congrArg (fun q ↦ q.1.1) hrv] at hadj
  let part : W → U' := fun w ↦
    if hwD : w ∈ D then ⟨u_t, hu_t⟩
    else if hrU : (d_R.part ⟨w, hwD⟩).1.1 ∈ U' then ⟨(d_R.part ⟨w, hwD⟩).1.1, hrU⟩
    else ⟨u_t, hu_t⟩
  let parent : W → W := fun w ↦
    if hwD : w ∈ D then u_t
    else if (d_R.part ⟨w, hwD⟩).1.1 ∈ U' then (d_R.parent ⟨w, hwD⟩).1
    else if (⟨w, hwD⟩ : R) = (d_R.part ⟨w, hwD⟩).1 then u_t else (d_R.parent ⟨w, hwD⟩).1
  let height : W → ℕ := fun w ↦
    if w = u_t then 0 else if hwD : w ∈ D then 1
    else if (d_R.part ⟨w, hwD⟩).1.1 ∈ U' then d_R.height ⟨w, hwD⟩ else 1 + d_R.height ⟨w, hwD⟩
  have hpart_D : ∀ {w}, w ∈ D → part w = ⟨u_t, hu_t⟩ :=
    fun hw ↦ by simp only [part, hw, ↓reduceDIte]
  have hpart_R_in : ∀ {w} (hw : w ∉ D) (hr : (d_R.part ⟨w, hw⟩).1.1 ∈ U'),
      part w = ⟨(d_R.part ⟨w, hw⟩).1.1, hr⟩ := fun hw hr ↦ by simp only [part, hw, hr, ↓reduceDIte]
  have hpart_R_out : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∉ U' → part w = ⟨u_t, hu_t⟩ :=
    fun hw hr ↦ by simp only [part, hw, hr, ↓reduceDIte]
  have hpar_D : ∀ {w}, w ∈ D → parent w = u_t := fun hw ↦ by simp only [parent, hw, ↓reduceDIte]
  have hpar_R_in : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∈ U' →
      parent w = (d_R.parent ⟨w, hw⟩).1 :=
    fun hw hr ↦ by simp only [parent, hw, ↓reduceDIte, hr, ↓reduceIte]
  have hpar_R_root : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∉ U' →
      (⟨w, hw⟩ : R) = (d_R.part ⟨w, hw⟩).1 → parent w = u_t :=
    fun hw hr hx ↦ by simp only [parent, hw, ↓reduceDIte, hr, eq_true hx, ↓reduceIte]
  have hpar_R_nonroot : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∉ U' →
      (⟨w, hw⟩ : R) ≠ (d_R.part ⟨w, hw⟩).1 → parent w = (d_R.parent ⟨w, hw⟩).1 :=
    fun hw hr hx ↦ by simp only [parent, hw, ↓reduceDIte, hr, hx, ↓reduceIte]
  have hht_ut : height u_t = 0 := by simp only [height, ↓reduceIte]
  have hht_D : ∀ {w}, w ≠ u_t → w ∈ D → height w = 1 :=
    fun hwu hw ↦ by simp only [height, hwu, ↓reduceIte, hw, ↓reduceDIte]
  have hht_R_in : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∈ U' →
      height w = d_R.height ⟨w, hw⟩ := by
    intro w hw hr; simp only [height, show w ≠ u_t from fun h ↦ hw (Or.inl h), ↓reduceIte,
      hw, ↓reduceDIte, hr]
  have hht_R_out : ∀ {w} (hw : w ∉ D), (d_R.part ⟨w, hw⟩).1.1 ∉ U' →
      height w = 1 + d_R.height ⟨w, hw⟩ := by
    intro w hw hr; simp only [height, show w ≠ u_t from fun h ↦ hw (Or.inl h), ↓reduceIte,
      hw, ↓reduceDIte, hr]
  have hch_R : ∀ x : R, {z : W | z ≠ (part z).1 ∧ parent z = x.1}.ncard =
      {z : R | z ≠ (d_R.part z).1 ∧ d_R.parent z = x}.ncard := fun x ↦ by
    have hxu : x.1 ≠ u_t := fun h ↦ x.2 (Or.inl h)
    have heq : {z : W | z ≠ (part z).1 ∧ parent z = x.1} =
        Subtype.val '' {z : R | z ≠ (d_R.part z).1 ∧ d_R.parent z = x} := by
      ext z; constructor
      · rintro ⟨hzr, hpz⟩
        by_cases hzD : z ∈ D
        · rw [hpar_D hzD] at hpz; exact absurd hpz.symm hxu
        · let y : R := ⟨z, hzD⟩; let ry := d_R.part y
          by_cases hry : ry.1.1 ∈ U'
          · rw [hpart_R_in hzD hry] at hzr; rw [hpar_R_in hzD hry] at hpz
            exact ⟨y, ⟨fun h ↦ hzr (congrArg Subtype.val h), Subtype.ext hpz⟩, rfl⟩
          · by_cases hyr : y = ry.1
            · rw [hpar_R_root hzD hry hyr] at hpz; exact absurd hpz.symm hxu
            · rw [hpar_R_nonroot hzD hry hyr] at hpz; exact ⟨y, ⟨hyr, Subtype.ext hpz⟩, rfl⟩
      · rintro ⟨y, ⟨hyr, hyp⟩, rfl⟩
        by_cases hry : (d_R.part y).1.1 ∈ U'
        · exact ⟨by rw [hpart_R_in y.2 hry]; exact fun h ↦ hyr (Subtype.ext h),
            by rw [hpar_R_in y.2 hry]; exact congrArg Subtype.val hyp⟩
        · exact ⟨by rw [hpart_R_out y.2 hry]; exact fun h ↦ y.2 (Or.inl h),
            by rw [hpar_R_nonroot y.2 hry hyr]; exact congrArg Subtype.val hyp⟩
    rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective]
  let d : GoodForestData k H U' := {
    part := part
    part_id := fun u ↦ by
      by_cases huD : u.1 ∈ D
      · exact huD.elim (fun h ↦ by subst h; exact hpart_D (Or.inl rfl))
          fun huX ↦ absurd u.2 (hX_sdiff huX).2
      · have hp := d_R.part_id ⟨⟨u.1, huD⟩, Or.inl u.2⟩
        have hrU : (d_R.part ⟨u.1, huD⟩).1.1 ∈ U' := by rw [hp]; exact u.2
        rw [hpart_R_in huD hrU]; exact Subtype.ext (congrArg (fun q ↦ q.1.1) hp)
    parent := parent
    part_parent := fun w ↦ by
      by_cases hwD : w ∈ D
      · rw [hpar_D hwD, hpart_D (Or.inl rfl), hpart_D hwD]
      · let x : R := ⟨w, hwD⟩; let r := d_R.part x
        have hpp : d_R.part (d_R.parent x) = r := d_R.part_parent x
        by_cases hrU : r.1.1 ∈ U'
        · have hrU' : (d_R.part (d_R.parent x)).1.1 ∈ U' := by rw [hpp]; exact hrU
          rw [hpar_R_in hwD hrU, hpart_R_in (d_R.parent x).2 hrU', hpart_R_in hwD hrU]
          exact Subtype.ext (congrArg (fun q ↦ q.1.1) hpp)
        · rw [hpart_R_out hwD hrU]
          by_cases hxr : x = r.1
          · rw [hpar_R_root hwD hrU hxr, hpart_D (Or.inl rfl)]
          · have hrU' : (d_R.part (d_R.parent x)).1.1 ∉ U' := by rw [hpp]; exact hrU
            rw [hpar_R_nonroot hwD hrU hxr, hpart_R_out (d_R.parent x).2 hrU']
    adj_parent := fun w hwr ↦ by
      by_cases hwD : w ∈ D
      · rcases hwD with rfl | hwX
        · rw [hpart_D (Or.inl rfl)] at hwr; exact absurd rfl hwr
        · rw [hpar_D (Or.inr hwX)]; exact (hX_sdiff hwX).1.symm
      · let x : R := ⟨w, hwD⟩; let r := d_R.part x
        by_cases hrU : r.1.1 ∈ U'
        · rw [hpart_R_in hwD hrU] at hwr; rw [hpar_R_in hwD hrU]
          exact d_R.adj_parent x fun h ↦ hwr (congrArg Subtype.val h)
        · by_cases hxr : x = r.1
          · rw [hpar_R_root hwD hrU hxr, show w = r.1.1 from congrArg Subtype.val hxr]
            exact (hUaug_adj r hrU).symm
          · rw [hpar_R_nonroot hwD hrU hxr]; exact d_R.adj_parent x hxr
    height := height
    height_lt := fun w hwr ↦ by
      by_cases hwD : w ∈ D
      · have hwu : w ≠ u_t := fun h ↦ by subst h; rw [hpart_D (Or.inl rfl)] at hwr; exact hwr rfl
        rw [hpar_D hwD, hht_ut, hht_D hwu hwD]; omega
      · let x : R := ⟨w, hwD⟩; let r := d_R.part x
        have hpp : d_R.part (d_R.parent x) = r := d_R.part_parent x
        by_cases hrU : r.1.1 ∈ U'
        · rw [hpart_R_in hwD hrU] at hwr
          have hrU' : (d_R.part (d_R.parent x)).1.1 ∈ U' := by rw [hpp]; exact hrU
          rw [hpar_R_in hwD hrU, hht_R_in (d_R.parent x).2 hrU', hht_R_in hwD hrU]
          exact d_R.height_lt x fun h ↦ hwr (congrArg Subtype.val h)
        · by_cases hxr : x = r.1
          · rw [hpar_R_root hwD hrU hxr, hht_ut, hht_R_out hwD hrU]; omega
          · have hrU' : (d_R.part (d_R.parent x)).1.1 ∉ U' := by rw [hpp]; exact hrU
            have hlt := d_R.height_lt x hxr
            rw [hpar_R_nonroot hwD hrU hxr, hht_R_out (d_R.parent x).2 hrU', hht_R_out hwD hrU]
            change 1 + d_R.height (d_R.parent x) < 1 + d_R.height x; omega
    root_children := fun u ↦ by
      by_cases hu_eq : u.1 = u_t
      · rw [hu_eq]
        have hX_sub_ch : X ⊆ {z : W | z ≠ (part z).1 ∧ parent z = u_t} := fun x hx ↦
          ⟨by rw [hpart_D (Or.inr hx)]; exact fun h ↦ hu_notMem_X ((show x = u_t from h) ▸ hx),
            hpar_D (Or.inr hx)⟩
        exact hX_card ▸ Set.ncard_le_ncard hX_sub_ch
      · have huD : u.1 ∉ D := fun h ↦ h.elim hu_eq fun hx ↦ (hX_sdiff hx).2 u.2
        rw [hch_R ⟨u.1, huD⟩]; exact d_R.root_children ⟨⟨u.1, huD⟩, Or.inl u.2⟩
    nonroot_children := fun w hwU ↦ by
      by_cases hwD : w ∈ D
      · have hwu : w ≠ u_t := fun h ↦ hwU (h ▸ hu_t)
        refine Or.inl ((Set.ncard_eq_zero).mpr (Set.eq_empty_of_forall_notMem fun z ⟨_, hpz⟩ ↦ ?_))
        by_cases hzD : z ∈ D
        · rw [hpar_D hzD] at hpz; exact hwu hpz.symm
        · let y : R := ⟨z, hzD⟩
          by_cases hry : (d_R.part y).1.1 ∈ U'
          · rw [hpar_R_in hzD hry] at hpz; exact (d_R.parent y).2 (hpz ▸ hwD)
          · by_cases hyr : y = (d_R.part y).1
            · rw [hpar_R_root hzD hry hyr] at hpz; exact hwu hpz.symm
            · rw [hpar_R_nonroot hzD hry hyr] at hpz; exact (d_R.parent y).2 (hpz ▸ hwD)
      · rw [hch_R ⟨w, hwD⟩]
        by_cases hx_aug : (⟨w, hwD⟩ : R) ∈ U_aug
        · exact Or.inr (d_R.root_children ⟨⟨w, hwD⟩, hx_aug⟩)
        · exact d_R.nonroot_children ⟨w, hwD⟩ hx_aug }
  exact ⟨d.toGraph, d.toGraph_props⟩

/-! ### 4. Core-to-Forest `[2, k]`-Spanning Tree Gluing -/

private lemma glueCoreAndGoodForestData {V : Type*} [Finite V] {k : ℕ} {G : SimpleGraph V}
    {S : Set V} (hS : S.Nonempty) {H_S : SimpleGraph S} (hHS_le : H_S ≤ G.induce S)
    (hHS : H_S.IsTree) {U : Set V} (hUS : U ⊆ Sᶜ) (attach : U → S)
    (hadj : ∀ u : U, G.Adj u.1 (attach u).1)
    (d : GoodForestData k (G.induce Sᶜ) (Subtype.val ⁻¹' U)) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (∀ s : S, (T.neighborSet s.1).ncard =
        (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard) ∧
      (∀ v : V, v ∉ S → (T.neighborSet v).ncard = 1 ∨ k + 1 ≤ (T.neighborSet v).ncard) := by
  classical
  obtain ⟨r₀_val, hr₀S⟩ := hS
  let r₀ : S := ⟨r₀_val, hr₀S⟩
  let toU : ↥(Subtype.val ⁻¹' U : Set ↥(Sᶜ : Set V)) → U := fun q ↦ ⟨q.1.1, q.2⟩
  let p : V → V := fun v ↦
    if hv : v ∈ S then (hHS.treeParent r₀ ⟨v, hv⟩).1
    else if ⟨v, hv⟩ = (d.part ⟨v, hv⟩).1 then (attach (toU (d.part ⟨v, hv⟩))).1
    else (d.parent ⟨v, hv⟩).1
  let ρ : V → ℕ := fun v ↦
    if hv : v ∈ S then H_S.vertexLength r₀ ⟨v, hv⟩
    else H_S.vertexLength r₀ (attach (toU (d.part ⟨v, hv⟩))) + 1 + d.height ⟨v, hv⟩
  have hp_S : ∀ {v} (hv : v ∈ S), p v = (hHS.treeParent r₀ ⟨v, hv⟩).1 :=
    fun hv ↦ by simp only [p, hv, ↓reduceDIte]
  have hp_root : ∀ {v} (hv : v ∉ S), ⟨v, hv⟩ = (d.part ⟨v, hv⟩).1 →
      p v = (attach (toU (d.part ⟨v, hv⟩))).1 :=
    fun hv hxr ↦ by simp only [p, hv, ↓reduceDIte, eq_true hxr, ↓reduceIte]
  have hp_nonroot : ∀ {v} (hv : v ∉ S), ⟨v, hv⟩ ≠ (d.part ⟨v, hv⟩).1 →
      p v = (d.parent ⟨v, hv⟩).1 := fun hv hxr ↦ by simp only [p, hv, ↓reduceDIte, hxr, ↓reduceIte]
  have hρ_S : ∀ {v} (hv : v ∈ S), ρ v = H_S.vertexLength r₀ ⟨v, hv⟩ :=
    fun hv ↦ by simp only [ρ, hv, ↓reduceDIte]
  have hρ_compl : ∀ {v} (hv : v ∉ S),
      ρ v = H_S.vertexLength r₀ (attach (toU (d.part ⟨v, hv⟩))) + 1 + d.height ⟨v, hv⟩ :=
    fun hv ↦ by simp only [ρ, hv, ↓reduceDIte]
  have hρ : ∀ v ≠ r₀.1, ρ (p v) < ρ v := fun v hvr ↦ by
    by_cases hv : v ∈ S
    · rw [hp_S hv, hρ_S (hHS.treeParent r₀ ⟨v, hv⟩).2, hρ_S hv]
      exact treeParent_vertexLength_lt hHS r₀ ⟨v, hv⟩ fun h ↦ hvr (congrArg Subtype.val h)
    · let x : ↥(Sᶜ : Set V) := ⟨v, hv⟩
      by_cases hxr : x = (d.part x).1
      · rw [hp_root hv hxr, hρ_S (attach (toU (d.part x))).2, hρ_compl hv]
        change H_S.vertexLength r₀ (attach (toU (d.part x))) <
          H_S.vertexLength r₀ (attach (toU (d.part x))) + 1 + d.height x; omega
      · have hpart_eq : toU (d.part (d.parent x)) = toU (d.part x) :=
          congrArg toU (d.part_parent x)
        have hlt := d.height_lt x hxr
        rw [hp_nonroot hv hxr, hρ_compl (d.parent x).2, hρ_compl hv]
        change H_S.vertexLength r₀ (attach (toU (d.part (d.parent x)))) + 1 +
            d.height (d.parent x) < H_S.vertexLength r₀ (attach (toU (d.part x))) + 1 + d.height x
        rw [hpart_eq]; omega
  have hle : parentTree r₀.1 p ≤ G := parentTree_le fun v hvr ↦ by
    by_cases hv : v ∈ S
    · rw [hp_S hv]
      have hadj_v := hHS.adj_treeParent (o := r₀) (v := ⟨v, hv⟩)
        fun h ↦ hvr (congrArg Subtype.val h)
      exact (hHS_le hadj_v).symm
    · let x : ↥(Sᶜ : Set V) := ⟨v, hv⟩
      by_cases hxr : x = (d.part x).1
      · rw [hp_root hv hxr]
        have hadj_u := hadj (toU (d.part x))
        rwa [← (congrArg Subtype.val hxr : v = (toU (d.part x)).1)] at hadj_u
      · rw [hp_nonroot hv hxr]; exact d.adj_parent x hxr
  refine ⟨parentTree r₀.1 p, hle, isTree_parentTree_of_lt hρ, fun s ↦ ?_, fun v hv ↦ ?_⟩
  · let C_H : Set S := {w | w ≠ r₀ ∧ hHS.treeParent r₀ w = s}
    let C_U : Set U := {u | attach u = s}
    have hch : {w : V | w ≠ r₀.1 ∧ p w = s.1} = Subtype.val '' C_H ∪ Subtype.val '' C_U := by
      ext w; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_image, C_H, C_U]
      by_cases hw : w ∈ S
      · rw [hp_S hw]
        exact ⟨fun ⟨hwr, hps⟩ ↦ Or.inl ⟨⟨w, hw⟩,
            ⟨fun h ↦ hwr (congrArg Subtype.val h), Subtype.ext hps⟩, rfl⟩,
          fun h ↦ h.elim (fun ⟨z, ⟨hzr, hzs⟩, hzw⟩ ↦
              ⟨fun hr ↦ hzr (Subtype.ext (hzw.trans hr)),
                by subst hzw; exact congrArg Subtype.val hzs⟩)
            fun ⟨u, _, huw⟩ ↦ absurd (huw ▸ hw) (hUS u.2)⟩
      · have hwr : w ≠ r₀.1 := fun h ↦ hw (h ▸ r₀.2)
        let x : ↥(Sᶜ : Set V) := ⟨w, hw⟩
        by_cases hxr : x = (d.part x).1
        · rw [hp_root hw hxr]
          refine ⟨fun ⟨_, hps⟩ ↦ Or.inr ⟨toU (d.part x), Subtype.ext hps,
              (congrArg Subtype.val hxr).symm⟩, fun h ↦ ⟨hwr, ?_⟩⟩
          rcases h with ⟨z, _, hzw⟩ | ⟨u', hu's, hu'w⟩
          · exact absurd (hzw ▸ z.2) hw
          · have heq_u : toU (d.part x) = u' :=
              Subtype.ext ((congrArg Subtype.val hxr).symm.trans hu'w.symm)
            exact congrArg Subtype.val ((congrArg attach heq_u).trans hu's)
        · rw [hp_nonroot hw hxr]
          refine ⟨fun ⟨_, hps⟩ ↦ absurd (hps ▸ s.2) (d.parent x).2, ?_⟩
          rintro (⟨z, _, hzw⟩ | ⟨u', _, hu'w⟩)
          · exact absurd (hzw ▸ z.2) hw
          · exact absurd ((d.mem_U_iff_eq_part x).mp (show w ∈ U from hu'w ▸ u'.2)) hxr
    have hdisj : Disjoint (Subtype.val '' C_H) (Subtype.val '' C_U) :=
      Set.disjoint_left.mpr fun _ ⟨z, _, hzx⟩ ⟨u, _, hux⟩ ↦ hUS u.2 (hux.trans hzx.symm ▸ z.2)
    have hnc_ch : {w : V | w ≠ r₀.1 ∧ p w = s.1}.ncard = C_H.ncard + C_U.ncard := by
      rw [hch, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hsr : s = r₀
    · subst hsr; rw [ncard_neighborSet_parentTree_root, hnc_ch, ncard_neighborSet_tree_root hHS r₀]
    · rw [ncard_neighborSet_parentTree_of_ne hρ (fun h ↦ hsr (Subtype.ext h)), hnc_ch,
        ncard_neighborSet_tree_of_ne hHS hsr]
      dsimp [C_H, C_U]; omega
  · have hvr : v ≠ r₀.1 := fun h ↦ hv (h ▸ r₀.2)
    let x : ↥(Sᶜ : Set V) := ⟨v, hv⟩
    let C_d : Set ↥(Sᶜ : Set V) := {z | z ≠ (d.part z).1 ∧ d.parent z = x}
    have hch : {w : V | w ≠ r₀.1 ∧ p w = v} = Subtype.val '' C_d := by
      ext w; constructor
      · rintro ⟨_, hpw⟩
        by_cases hw : w ∈ S
        · rw [hp_S hw] at hpw; exact absurd (hpw ▸ (hHS.treeParent r₀ ⟨w, hw⟩).2) hv
        · let y : ↥(Sᶜ : Set V) := ⟨w, hw⟩
          by_cases hyr : y = (d.part y).1
          · rw [hp_root hw hyr] at hpw; exact absurd (hpw ▸ (attach (toU (d.part y))).2) hv
          · rw [hp_nonroot hw hyr] at hpw; exact ⟨y, ⟨hyr, Subtype.ext hpw⟩, rfl⟩
      · rintro ⟨z, ⟨hzr, hzp⟩, rfl⟩
        exact ⟨fun h ↦ z.2 (h ▸ r₀.2), by rw [hp_nonroot z.2 hzr]; exact congrArg Subtype.val hzp⟩
    rw [ncard_neighborSet_parentTree_of_ne hρ hvr, hch,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hxU : x ∈ Subtype.val ⁻¹' U
    · have hk_le : k ≤ C_d.ncard := d.root_children ⟨x, hxU⟩; exact Or.inr (by omega)
    · have hnr : C_d.ncard = 0 ∨ k ≤ C_d.ncard := d.nonroot_children x hxU
      rcases hnr with h0 | hk_le <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

private lemma exists_isSpanningStemFreeTree_of_goodForestData {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {H_S : SimpleGraph S}
    (hHS_le : H_S ≤ G.induce S) (hHS : H_S.IsTree) {U : Set V} (hUS : U ⊆ Sᶜ) (attach : U → S)
    (hadj : ∀ u : U, G.Adj u.1 (attach u).1)
    (d : GoodForestData k (G.induce Sᶜ) (Subtype.val ⁻¹' U))
    (hcore : ∀ s : S, (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard = 1 ∨
      k + 1 ≤ (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  obtain ⟨T, hT_le, hT_tree, hT_S, hT_out⟩ :=
    glueCoreAndGoodForestData hS hHS_le hHS hUS attach hadj d
  refine ⟨T, isSpanningStemFreeTree_iff.mpr ⟨hT_le, isStemFreeTree_iff.mpr ⟨hT_tree, fun v ↦ ?_⟩⟩⟩
  by_cases hv : v ∈ S
  · have hc := hcore ⟨v, hv⟩
    have hs : (T.neighborSet v).ncard =
        (H_S.neighborSet ⟨v, hv⟩).ncard + {u : U | attach u = ⟨v, hv⟩}.ncard := hT_S ⟨v, hv⟩
    rw [← hs] at hc; omega
  · have ho := hT_out v hv; omega

/-- **Core-to-Forest Gluing**: given a core tree `H_S ≤ G.induce S` on nonempty `S ⊆ V`, a
subgraph `F_R ≤ G.induce Sᶜ` whose connected components `C` each intersect `U ⊆ Sᶜ` in a single
vertex and induce a `(k, V(C) ∩ U)`-good tree, and an attachment map `attach : U → S` along edges
of `G` giving every `s ∈ S` combined degree `1` or `≥ k + 1`, `G` admits a `[2, k]`-spanning
tree. -/
theorem exists_isSpanningStemFreeTree_of_coreTree_and_forest {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {H_S : SimpleGraph S}
    (hHS_le : H_S ≤ G.induce S) (hHS : H_S.IsTree) {F_R : SimpleGraph ↥(Sᶜ : Set V)}
    (hFR_le : F_R ≤ G.induce Sᶜ) {U : Set V} (hUS : U ⊆ Sᶜ) (attach : U → S)
    (hadj : ∀ u : U, G.Adj u.1 (attach u).1)
    (hFR_comp : ∀ C : F_R.ConnectedComponent,
      (C.supp ∩ (Subtype.val ⁻¹' U)).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1.1 ∈ U} (F_R.induce C.supp))
    (hcore : ∀ s : S, (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard = 1 ∨
      k + 1 ≤ (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  obtain ⟨d⟩ := GoodForestData.ofSingletonComponents hFR_le hFR_comp
  exact exists_isSpanningStemFreeTree_of_goodForestData hS hHS_le hHS hUS attach hadj d hcore

/-- **Component-wise Core-to-Forest Gluing**: given a core tree `H_S ≤ G.induce S` on nonempty
`S ⊆ V`, subgraphs `F_Q ≤ (G.induce Sᶜ).induce Q.supp` on each connected component `Q` of
`G.induce Sᶜ` whose connected components each meet `U ⊆ Sᶜ` in a single vertex and induce good
trees, and an attachment map `attach : U → S` along edges of `G` giving every `s ∈ S` combined
degree `1` or `≥ k + 1`, `G` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_coreTree_and_componentForests {V : Type*} [Finite V]
    {k : ℕ} {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {H_S : SimpleGraph S}
    (hHS_le : H_S ≤ G.induce S) (hHS : H_S.IsTree) {U : Set V} (hUS : U ⊆ Sᶜ) (attach : U → S)
    (hadj : ∀ u : U, G.Adj u.1 (attach u).1)
    (F_Q : ∀ Q : (G.induce Sᶜ).ConnectedComponent, SimpleGraph Q.supp)
    (hFQ_le : ∀ Q, F_Q Q ≤ (G.induce Sᶜ).induce Q.supp)
    (hFQ_comp : ∀ Q (C : (F_Q Q).ConnectedComponent),
      (C.supp ∩ {z : Q.supp | z.1.1 ∈ U}).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1.1.1 ∈ U} ((F_Q Q).induce C.supp))
    (hcore : ∀ s : S, (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard = 1 ∨
      k + 1 ≤ (H_S.neighborSet s).ncard + {u : U | attach u = s}.ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  obtain ⟨d⟩ := GoodForestData.ofComponents (H := G.induce Sᶜ) (U := Subtype.val ⁻¹' U) fun Q ↦
    Classical.choice (GoodForestData.ofSingletonComponents (hFQ_le Q) (hFQ_comp Q))
  exact exists_isSpanningStemFreeTree_of_goodForestData hS hHS_le hHS hUS attach hadj d hcore

/-- **Component-wise Core-to-Tree Gluing**: given a core tree `H_S ≤ G.induce S` on nonempty
`S ⊆ V`, one root `v_Q ∈ Q.supp` and a spanning `(k, {v_Q})`-good tree `T_Q` on each connected
component `Q` of `G.induce Sᶜ`, and an attachment map `attach : ConnectedComponent → S` along
edges of `G` giving every `s ∈ S` combined degree `1` or `≥ k + 1`, `G` admits a `[2, k]`-spanning
tree. -/
theorem exists_isSpanningStemFreeTree_of_coreTree_and_componentGoodTrees {V : Type*} [Finite V]
    {k : ℕ} {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {H_S : SimpleGraph S}
    (hHS_le : H_S ≤ G.induce S) (hHS : H_S.IsTree)
    (v_Q : ∀ Q : (G.induce Sᶜ).ConnectedComponent, Q.supp)
    (T_Q : ∀ Q : (G.induce Sᶜ).ConnectedComponent, SimpleGraph Q.supp)
    (hTQ : ∀ Q, IsSpanningGoodTree k {v_Q Q} ((G.induce Sᶜ).induce Q.supp) (T_Q Q))
    (attach : (G.induce Sᶜ).ConnectedComponent → S)
    (hadj : ∀ Q, G.Adj (v_Q Q).1.1 (attach Q).1)
    (hcore : ∀ s : S, (H_S.neighborSet s).ncard + {Q | attach Q = s}.ncard = 1 ∨
      k + 1 ≤ (H_S.neighborSet s).ncard + {Q | attach Q = s}.ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let U : Set V := Set.range fun Q ↦ (v_Q Q).1.1
  have hUS : U ⊆ Sᶜ := by rintro _ ⟨Q, rfl⟩; exact (v_Q Q).1.2
  have hinj : Function.Injective (fun Q ↦ (v_Q Q).1.1) := fun Q₁ Q₂ h ↦
    ((ConnectedComponent.mem_supp_iff Q₁ _).mp (v_Q Q₁).2).symm.trans
      (Subtype.ext h ▸ (ConnectedComponent.mem_supp_iff Q₂ _).mp (v_Q Q₂).2)
  let eUQ : (G.induce Sᶜ).ConnectedComponent ≃ U := Equiv.ofInjective _ hinj
  let attachU : U → S := fun u ↦ attach (eUQ.symm u)
  have hadjU : ∀ u : U, G.Adj u.1 (attachU u).1 := fun u ↦ by
    rw [← congrArg Subtype.val (eUQ.apply_symm_apply u)]; exact hadj (eUQ.symm u)
  have hUQ_eq : ∀ Q : (G.induce Sᶜ).ConnectedComponent,
      ({z : Q.supp | z.1.1 ∈ U} : Set Q.supp) = {v_Q Q} := fun Q ↦ by
    ext z; simp only [Set.mem_ofPred, Set.mem_singleton_iff, U, Set.mem_range]
    refine ⟨fun ⟨Q', hQ'⟩ ↦ Subtype.ext (Subtype.ext ?_), fun h ↦ ⟨Q, h ▸ rfl⟩⟩
    have hQQ' : Q' = Q := ((ConnectedComponent.mem_supp_iff Q' _).mp (v_Q Q').2).symm.trans
      (Subtype.ext hQ' ▸ (ConnectedComponent.mem_supp_iff Q _).mp z.2)
    subst hQQ'; exact hQ'.symm
  obtain ⟨d⟩ := GoodForestData.ofComponents (H := G.induce Sᶜ) (U := Subtype.val ⁻¹' U) fun Q ↦
    Classical.choice (hUQ_eq Q ▸ GoodForestData.ofSingletonGoodTree (hTQ Q))
  refine exists_isSpanningStemFreeTree_of_goodForestData hS hHS_le hHS hUS attachU hadjU d
    fun s ↦ ?_
  have himg : eUQ '' {Q | attach Q = s} = {u : U | attachU u = s} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred, attachU]
    exact ⟨fun ⟨Q, hQs, hQu⟩ ↦ by subst hQu; simpa using hQs,
      fun hus ↦ ⟨eUQ.symm u, hus, eUQ.apply_symm_apply u⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ eUQ.injective]; exact hcore s

end Papers.arxiv_2303_03762
