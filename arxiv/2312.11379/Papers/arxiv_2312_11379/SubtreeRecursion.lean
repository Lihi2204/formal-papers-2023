module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_11379.Defs

/-!
# Rooted Subtrees, Sector Truncations, Product Recursion, and Natural Power Bounds

Rooted subtree enumeration, sector subtrees, height truncations, product recursions, basic
LFOR-`i`-tree truncation properties, and the natural power bounds from Sections 2 and 3.1 of
Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`).

## Main declarations

- `Papers.arxiv_2312_11379.ORTree.rootedSubtrees`,
  `Papers.arxiv_2312_11379.ORTree.rootedSubtreesEquiv`,
  `Papers.arxiv_2312_11379.ORTree.subtreeCount`
- `Papers.arxiv_2312_11379.ORTree.sectorTree`, `Papers.arxiv_2312_11379.ORTree.trunc`,
  `Papers.arxiv_2312_11379.ORTree.truncSectorIso`
- `Papers.arxiv_2312_11379.ORTree.subtreeCount_eq_prod_children`,
  `Papers.arxiv_2312_11379.ORTree.trunc_succ_subtreeCount_eq_prod_childrenFinset`
- `Papers.arxiv_2312_11379.ORTree.IsLFORITree.trunc_leaves_eq`,
  `Papers.arxiv_2312_11379.ORTree.IsLFORITree.trunc_leafCount_eq`,
  `Papers.arxiv_2312_11379.ORTree.IsLFORITree.monotone_trunc_leafCount`
- `Papers.arxiv_2312_11379.ORTree.IsLFORITree.pow_trunc_leafCount_le_subtreeCount`,
  `Papers.arxiv_2312_11379.ORTree.IsLFORITree.subtreeCount_le_pow_trunc_leafCount`,
  `Papers.arxiv_2312_11379.ORTree.IsLFORITree.easy_subtreeCount_bounds`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- `\label{lmm:OR-subtrees}` (lines 405–411): `ORTree.rootedSubtrees`, `ORTree.subtreeCount`,
  `ORTree.sectorTree`, `ORTree.trunc`, `ORTree.subtreeCount_eq_prod_children`,
  `ORTree.trunc_succ_subtreeCount_eq_prod_childrenFinset`.
- `\label{obs:i-tree}` (lines 938–943): `ORTree.IsLFORITree.leaves_eq_empty`,
  `ORTree.IsLFORITree.trunc_leaves_eq`, `ORTree.IsLFORITree.trunc_leafCount_eq`,
  `ORTree.IsLFORITree.monotone_trunc_leafCount`.
- `\label{obs:easy-s-bounds}` (lines 1251–1255):
  `ORTree.IsLFORITree.pow_trunc_leafCount_le_subtreeCount`,
  `ORTree.IsLFORITree.subtreeCount_le_pow_trunc_leafCount`,
  `ORTree.IsLFORITree.easy_subtreeCount_bounds`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open SimpleGraph

namespace ORTree
section SubtreesAndRecursion
variable {V : Type*} (T : ORTree V)

/-- The set $S(T)$ of OR-subtrees of `T`: subgraphs containing `T.root` whose coercion is a tree. -/
def rootedSubtrees : Set T.graph.Subgraph :=
  {H : T.graph.Subgraph | T.root ∈ H.verts ∧ H.coe.IsTree}
theorem rootedSubtrees_def :
    T.rootedSubtrees = {H : T.graph.Subgraph | T.root ∈ H.verts ∧ H.coe.IsTree} := rfl
@[simp, grind =] theorem mem_rootedSubtrees_iff {H : T.graph.Subgraph} :
    H ∈ T.rootedSubtrees ↔ T.root ∈ H.verts ∧ H.coe.IsTree := Iff.rfl
/-- Characterization of rooted subtrees as induced subgraphs on ancestor-closed sets. -/
theorem isTree_coe_iff_induce_and_ancestorClosed {H : T.graph.Subgraph} (hr : T.root ∈ H.verts) :
    H.coe.IsTree ↔ H = (⊤ : T.graph.Subgraph).induce H.verts ∧
      ∀ ⦃v : V⦄, v ∈ H.verts → ∀ ⦃u : V⦄, T.IsAncestor u v → u ∈ H.verts := by
  refine ⟨fun hH ↦ ?_, fun ⟨hH_eq, hclosed⟩ ↦ ?_⟩
  · have hmap {a b : H.verts} (q : H.coe.Walk a b) (hq : q.IsPath) : (q.map H.hom).IsPath :=
      Walk.IsPath.mk' ((Walk.support_map H.hom q).symm ▸ hq.support_nodup.map Subtype.val_injective)
    refine ⟨?_, fun v hv u huv ↦ ?_⟩
    · ext u v; · rfl
      · simp only [Subgraph.induce_adj, Subgraph.top_adj]
        refine ⟨fun hadj ↦ ⟨H.edge_vert hadj, H.edge_vert hadj.symm, H.adj_sub hadj⟩, ?_⟩
        rintro ⟨hu, hv, hadj⟩
        let q := hH.uniquePath ⟨u, hu⟩ ⟨v, hv⟩
        have h1path : (Walk.cons hadj Walk.nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
        have heq : q.map H.hom = Walk.cons hadj Walk.nil :=
          (T.isTree.uniquePath_eq_of_isPath (hmap q (hH.uniquePath_isPath _ _))).trans
            (T.isTree.uniquePath_eq_of_isPath h1path).symm
        have hlen : q.length = 1 := by
          have hl : (q.map H.hom).length = 1 := by rw [heq]; rfl
          rwa [Walk.length_map] at hl
        cases hq : q with
        | nil => rw [hq] at hlen; simp at hlen
        | @cons _ _ _ hadj' rest =>
          cases hrest : rest with
          | nil => exact hadj'
          | cons _ _ => rw [hq, hrest] at hlen; simp at hlen
    · let q := hH.uniquePath ⟨T.root, hr⟩ ⟨v, hv⟩
      have hmem : u ∈ (q.map H.hom).support := by
        rw [T.isTree.uniquePath_eq_of_isPath (hmap q (hH.uniquePath_isPath _ _))]; exact huv
      rw [Walk.support_map] at hmem; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hmem; exact x.2
  · rw [hH_eq, ← SimpleGraph.induce_eq_coe_induce_top]
    exact isTree_induce_of_support_subset T.isTree hr fun _ hv _ hw ↦ hclosed hv hw
/-- Canonical equivalence between `T.rootedSubtrees` and root-containing ancestor-closed sets. -/
def rootedSubtreesEquiv :
    T.rootedSubtrees ≃
      {U : Set V // T.root ∈ U ∧ ∀ ⦃v : V⦄, v ∈ U → ∀ ⦃u : V⦄, T.IsAncestor u v → u ∈ U} :=
  ⟨fun H ↦ ⟨H.1.verts, H.2.1, ((T.isTree_coe_iff_induce_and_ancestorClosed H.2.1).mp H.2.2).2⟩,
    fun U ↦ ⟨(⊤ : T.graph.Subgraph).induce U.1, U.2.1,
      (T.isTree_coe_iff_induce_and_ancestorClosed U.2.1).mpr ⟨rfl, U.2.2⟩⟩,
    fun H ↦ Subtype.ext (((T.isTree_coe_iff_induce_and_ancestorClosed H.2.1).mp H.2.2).1.symm),
    fun _ ↦ Subtype.ext rfl⟩
@[simp] theorem rootedSubtreesEquiv_apply (H : T.rootedSubtrees) :
    (T.rootedSubtreesEquiv H).1 = H.1.verts := rfl
@[simp] theorem rootedSubtreesEquiv_symm_apply
    (U : {U : Set V // T.root ∈ U ∧ ∀ ⦃v : V⦄, v ∈ U → ∀ ⦃u : V⦄, T.IsAncestor u v → u ∈ U}) :
    (T.rootedSubtreesEquiv.symm U).1 = (⊤ : T.graph.Subgraph).induce U.1 := rfl
/-- The singleton root subgraph belongs to `T.rootedSubtrees`. -/
theorem rootSingleton_mem_rootedSubtrees :
    (⊤ : T.graph.Subgraph).induce {T.root} ∈ T.rootedSubtrees := by
  refine ⟨Set.mem_singleton T.root,
    (T.isTree_coe_iff_induce_and_ancestorClosed (Set.mem_singleton T.root)).mpr ⟨rfl, ?_⟩⟩
  intro v hv u huv; simp only [Subgraph.induce_verts, Set.mem_singleton_iff] at hv ⊢
  subst hv; exact T.isAncestor_root_iff.mp huv
/-- `T.rootedSubtrees` is always nonempty, witnessed by the root singleton subgraph. -/
instance instNonemptyRootedSubtrees : Nonempty T.rootedSubtrees :=
  ⟨⟨(⊤ : T.graph.Subgraph).induce {T.root}, T.rootSingleton_mem_rootedSubtrees⟩⟩
/-- When `V` is finite, `T.rootedSubtrees` is finite. -/
instance instFiniteRootedSubtrees [Finite V] : Finite T.rootedSubtrees :=
  Finite.of_equiv _ T.rootedSubtreesEquiv.symm
/-- Number $s(T) = |S(T)|$ of ordered rooted subtrees of `T`. -/
noncomputable def subtreeCount : ℕ := Nat.card T.rootedSubtrees
theorem subtreeCount_def : T.subtreeCount = Nat.card T.rootedSubtrees := rfl
/-- Every finite ordered rooted tree has at least one OR-subtree (`0 < s(T)`). -/
theorem subtreeCount_pos [Finite V] : 0 < T.subtreeCount := Nat.card_pos
/-- A single-vertex ordered rooted tree has `s(T) = 1`. -/
theorem subtreeCount_eq_one_of_subsingleton [Subsingleton V] : T.subtreeCount = 1 := by
  rw [subtreeCount_def, Nat.card_congr T.rootedSubtreesEquiv]
  let _ : Unique
      {U : Set V // T.root ∈ U ∧ ∀ ⦃v : V⦄, v ∈ U → ∀ ⦃u : V⦄, T.IsAncestor u v → u ∈ U} :=
    { default := ⟨Set.univ, Set.mem_univ T.root, fun _ _ _ _ ↦ Set.mem_univ _⟩
      uniq := fun U ↦ Subtype.ext <| Set.ext fun x ↦ by
        simpa [Subsingleton.elim x T.root] using U.2.1 }
  exact Nat.card_unique
/-- Graph-root isomorphism induces a canonical bijection between `rootedSubtrees`. -/
def rootedSubtreesEquivOfGraphIso {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂}
    (e : T₁.graph ≃g T₂.graph) (he : e T₁.root = T₂.root) :
    T₁.rootedSubtrees ≃ T₂.rootedSubtrees :=
  have hanc : ∀ {u v : V₁}, T₂.IsAncestor (e u) (e v) ↔ T₁.IsAncestor u v := fun {u v} ↦ by
    rw [isAncestor_iff_dist_add_dist_eq, isAncestor_iff_dist_add_dist_eq, ← he, e.dist_eq,
      e.dist_eq, e.dist_eq]
  (T₁.rootedSubtreesEquiv.trans
    { toFun := fun U ↦ ⟨e '' U.1, ⟨T₁.root, U.2.1, he⟩, by
        rintro _ ⟨v, hv, rfl⟩ u₂ hu₂
        exact ⟨e.symm u₂, U.2.2 hv (by rwa [← hanc, e.apply_symm_apply]), e.apply_symm_apply u₂⟩⟩
      invFun := fun U ↦ ⟨e ⁻¹' U.1, by simpa [he] using U.2.1, fun _ hv _ huv ↦
        U.2.2 hv (hanc.mpr huv)⟩
      left_inv := fun U ↦ Subtype.ext (e.toEquiv.preimage_image U.1)
      right_inv := fun U ↦ Subtype.ext (e.toEquiv.image_preimage U.1) }).trans
    T₂.rootedSubtreesEquiv.symm
/-- `subtreeCount` depends only on the underlying rooted graph isomorphism class. -/
theorem subtreeCount_eq_of_graphIso {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂}
    (e : T₁.graph ≃g T₂.graph) (he : e T₁.root = T₂.root) :
    T₁.subtreeCount = T₂.subtreeCount := Nat.card_congr (rootedSubtreesEquivOfGraphIso e he)
/-- Isomorphic ordered rooted trees have equal `subtreeCount`. -/
theorem Iso.subtreeCount_eq {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂}
    (f : Iso T₁ T₂) : T₁.subtreeCount = T₂.subtreeCount :=
  subtreeCount_eq_of_graphIso f.toGraphIso f.map_root

/-! #### Sector Subtree $T(u)$ and Height Truncation $T_h$ -/

/-- In `T`, `T.isTree.uniquePath u v` stays inside `T.closedDescendants u` for `v` in it. -/
theorem support_uniquePath_subset_closedDescendants (u : V) :
    ∀ ⦃v : V⦄, v ∈ T.closedDescendants u →
      ∀ ⦃w : V⦄, w ∈ (T.isTree.uniquePath u v).support → w ∈ T.closedDescendants u := by
  intro v hv w hw
  have huv := T.isAncestor_iff_dist_add_dist_eq.mp hv
  have huwv := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hw
  have htri₁ : T.graph.dist T.root w ≤ T.graph.dist T.root u + T.graph.dist u w := by
    simpa [Walk.length_append, T.isTree.uniquePath_length_eq_dist] using
      T.graph.dist_le ((T.isTree.uniquePath T.root u).append (T.isTree.uniquePath u w))
  have htri₂ : T.graph.dist T.root v ≤ T.graph.dist T.root w + T.graph.dist w v := by
    simpa [Walk.length_append, T.isTree.uniquePath_length_eq_dist] using
      T.graph.dist_le ((T.isTree.uniquePath T.root w).append (T.isTree.uniquePath w v))
  rw [mem_closedDescendants_iff, isAncestor_iff_dist_add_dist_eq]; omega
/-- Induced sector OR-tree $T(u)$ on $D_T[u] = \mathrm{closedDescendants}\ u$, rooted at `u`. -/
noncomputable def sectorTree (u : V) : ORTree (T.closedDescendants u) :=
  ⟨T.graph.induce (T.closedDescendants u), ⟨u, T.self_mem_closedDescendants u⟩,
    isTree_induce_of_support_subset T.isTree (T.self_mem_closedDescendants u)
      (T.support_uniquePath_subset_closedDescendants u), fun d ↦
      let _ := T.levelOrder (T.level u + d)
      LinearOrder.lift' (fun x ↦ (⟨x.1.1, by
        have hd := (dist_induce_of_support_subset T.isTree (T.self_mem_closedDescendants u)
          (T.support_uniquePath_subset_closedDescendants u) x.1.2).symm.trans x.2
        rw [← T.isAncestor_iff_dist_add_dist_eq.mp x.1.2, ← T.level_eq_dist u, hd]⟩ :
        {z : V // T.graph.dist T.root z = T.level u + d}))
        (fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hxy)))⟩
@[simp] theorem sectorTree_root_val (u : V) : ((T.sectorTree u).root : V) = u := rfl
@[simp] theorem sectorTree_adj_iff (u : V) {x y : T.closedDescendants u} :
    (T.sectorTree u).graph.Adj x y ↔ T.graph.Adj x.1 y.1 := Iff.rfl
theorem sectorTree_level_add (u : V) (x : T.closedDescendants u) :
    (T.sectorTree u).level x + T.level u = T.level x.1 := by
  rw [level_eq_dist, level_eq_dist, level_eq_dist]
  have hd : (T.sectorTree u).graph.dist (T.sectorTree u).root x = T.graph.dist u x.1 :=
    dist_induce_of_support_subset T.isTree (T.self_mem_closedDescendants u)
      (T.support_uniquePath_subset_closedDescendants u) x.2
  have hanc := T.isAncestor_iff_dist_add_dist_eq.mp x.2; omega
@[simp] theorem sectorTree_level (u : V) (x : T.closedDescendants u) :
    (T.sectorTree u).level x = T.level x.1 - T.level u := by
  have := T.sectorTree_level_add u x; omega
@[simp] theorem sectorTree_isAncestor_iff (u : V) {x y : T.closedDescendants u} :
    (T.sectorTree u).IsAncestor x y ↔ T.IsAncestor x.1 y.1 := by
  change (isTree_induce_of_support_subset T.isTree (T.self_mem_closedDescendants u)
    (T.support_uniquePath_subset_closedDescendants u)).IsAncestor
      ⟨u, T.self_mem_closedDescendants u⟩ x y ↔ T.IsAncestor x.1 y.1
  rw [isAncestor_induce_iff T.isTree (T.self_mem_closedDescendants u)
    (T.support_uniquePath_subset_closedDescendants u)]
  have huy := T.isAncestor_iff_dist_add_dist_eq.mp y.2
  have hux := T.isAncestor_iff_dist_add_dist_eq.mp x.2
  refine ⟨fun hx ↦ ?_, fun hxy ↦ ?_⟩
  · have hxy := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
    rw [isAncestor_iff_dist_add_dist_eq]; omega
  · have hxy' := T.isAncestor_iff_dist_add_dist_eq.mp hxy
    let w := (T.isTree.uniquePath u x.1).append (T.isTree.uniquePath x.1 y.1)
    have hlen : w.length = T.graph.dist u y.1 := by
      rw [Walk.length_append, T.isTree.uniquePath_length_eq_dist,
        T.isTree.uniquePath_length_eq_dist]; omega
    rw [← T.isTree.uniquePath_eq_of_isPath (w.isPath_of_length_eq_dist hlen)]
    exact (Walk.mem_support_append_iff _ _).mpr
      (Or.inl (T.isTree.uniquePath u x.1).end_mem_support)
@[simp] theorem sectorTree_isChild_iff (u : V) {x y : T.closedDescendants u} :
    (T.sectorTree u).IsChild x y ↔ T.IsChild x.1 y.1 := by
  rw [isChild_def, IsTree.isChild_def, ← isAncestor_def, sectorTree_isAncestor_iff,
    sectorTree_adj_iff, isChild_def, IsTree.isChild_def, ← isAncestor_def]
/-- In `T`, the unique path from `T.root` to any vertex of level `≤ h` stays within level `≤ h`. -/
theorem support_uniquePath_subset_level_le (h : ℕ) :
    ∀ ⦃v : V⦄, v ∈ {x : V | T.level x ≤ h} →
      ∀ ⦃w : V⦄, w ∈ (T.isTree.uniquePath T.root v).support → w ∈ {x : V | T.level x ≤ h} :=
  fun _ hv _ hw ↦ (T.level_le_of_isAncestor hw).trans hv
/-- Height-`h` truncation $T_h$ ($\mathbf{T}_h$) of `T` on `{v : V // T.level v ≤ h}`. -/
noncomputable def trunc (h : ℕ) : ORTree {v : V // T.level v ≤ h} :=
  ⟨T.graph.induce {v : V | T.level v ≤ h}, ⟨T.root, by simp⟩,
    isTree_induce_of_support_subset T.isTree (by simp : T.root ∈ {v : V | T.level v ≤ h})
      (T.support_uniquePath_subset_level_le h), fun d ↦
      let _ := T.levelOrder d
      LinearOrder.lift' (fun x ↦ (⟨x.1.1, (dist_induce_of_support_subset T.isTree
        (by simp : T.root ∈ {v : V | T.level v ≤ h})
        (T.support_uniquePath_subset_level_le h) x.1.2).symm.trans x.2⟩ :
        {z : V // T.graph.dist T.root z = d}))
        (fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hxy)))⟩
@[simp] theorem trunc_root_val (h : ℕ) : ((T.trunc h).root : V) = T.root := rfl
@[simp] theorem trunc_adj_iff (h : ℕ) {x y : {v : V // T.level v ≤ h}} :
    (T.trunc h).graph.Adj x y ↔ T.graph.Adj x.1 y.1 := Iff.rfl
@[simp] theorem trunc_level (h : ℕ) (x : {v : V // T.level v ≤ h}) :
    (T.trunc h).level x = T.level x.1 := by
  rw [level_eq_dist, level_eq_dist]
  exact dist_induce_of_support_subset T.isTree (by simp : T.root ∈ {v : V | T.level v ≤ h})
    (T.support_uniquePath_subset_level_le h) x.2
@[simp] theorem trunc_isAncestor_iff (h : ℕ) {x y : {v : V // T.level v ≤ h}} :
    (T.trunc h).IsAncestor x y ↔ T.IsAncestor x.1 y.1 :=
  isAncestor_induce_iff T.isTree (by simp : T.root ∈ {v : V | T.level v ≤ h})
    (T.support_uniquePath_subset_level_le h)
@[simp] theorem trunc_isChild_iff (h : ℕ) {x y : {v : V // T.level v ≤ h}} :
    (T.trunc h).IsChild x y ↔ T.IsChild x.1 y.1 := by
  rw [isChild_def, IsTree.isChild_def, ← isAncestor_def, trunc_isAncestor_iff, trunc_adj_iff,
    isChild_def, IsTree.isChild_def, ← isAncestor_def]
/-- Level-`0` vertices `{v : V // T.level v ≤ 0}` form a subsingleton containing only `T.root`. -/
private lemma subsingleton_truncZero : Subsingleton {v : V // T.level v ≤ 0} :=
  ⟨fun x y ↦ Subtype.ext <| (T.level_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.2)).trans
    (T.level_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.2)).symm⟩
@[simp] theorem trunc_zero_subtreeCount : (T.trunc 0).subtreeCount = 1 :=
  let _ := T.subsingleton_truncZero
  (T.trunc 0).subtreeCount_eq_one_of_subsingleton
/-- Any `f : Iso T₁ T₂` induces `Iso (T₁.trunc h) (T₂.trunc h)` on height-`h` truncations. -/
noncomputable def Iso.truncIso {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂}
    (f : Iso T₁ T₂) (h : ℕ) : Iso (T₁.trunc h) (T₂.trunc h) :=
  ⟨⟨⟨fun x ↦ ⟨f x.1, by rw [f.map_level]; exact x.2⟩,
    fun y ↦ ⟨f.symm y.1, by rw [f.symm.map_level]; exact y.2⟩,
    fun x ↦ Subtype.ext (f.symm_apply_apply x.1), fun y ↦ Subtype.ext (f.apply_symm_apply y.1)⟩,
    f.map_adj_iff⟩, Subtype.ext f.apply_root, fun x y ↦ f.map_levelOrder_le_iff
      ⟨x.1.1, by rw [← T₁.level_eq_dist, ← T₁.trunc_level h x.1, level_eq_dist, x.2]⟩
      ⟨y.1.1, by rw [← T₁.level_eq_dist, ← T₁.trunc_level h y.1, level_eq_dist, y.2]⟩⟩
/-- Canonical OR-tree isomorphism between `((T.trunc h).sectorTree ⟨u, hu⟩)` and
`((T.sectorTree u).trunc (h - T.level u))` for `T.level u ≤ h`. -/
noncomputable def truncSectorIso {u : V} {h : ℕ} (hu : T.level u ≤ h) :
    Iso ((T.trunc h).sectorTree ⟨u, hu⟩) ((T.sectorTree u).trunc (h - T.level u)) :=
  ⟨⟨⟨fun x ↦ ⟨⟨x.1.1, (T.trunc_isAncestor_iff h).mp x.2⟩, by
      rw [sectorTree_level]; exact Nat.sub_le_sub_right x.1.2 (T.level u)⟩,
    fun y ↦ ⟨⟨y.1.1, by
      have hle := T.level_le_of_isAncestor y.1.2
      have hsub : T.level y.1.1 - T.level u ≤ h - T.level u := by
        simpa only [sectorTree_level] using y.2
      omega⟩, (T.trunc_isAncestor_iff h).mpr y.1.2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩, Iff.rfl⟩,
    Subtype.ext (Subtype.ext rfl), fun {d} x y ↦ by
      have hx₁ : T.graph.dist T.root x.1.1.1 = (T.trunc h).level ⟨u, hu⟩ + d := by
        have hd := (dist_induce_of_support_subset (T.trunc h).isTree
          ((T.trunc h).self_mem_closedDescendants ⟨u, hu⟩)
          ((T.trunc h).support_uniquePath_subset_closedDescendants ⟨u, hu⟩) x.1.2).symm.trans x.2
        have hanc := ((T.trunc h).isAncestor_iff_dist_add_dist_eq.mp x.1.2)
        have hdr : (T.trunc h).graph.dist (T.trunc h).root x.1 = T.graph.dist T.root x.1.1 := by
          rw [← level_eq_dist, trunc_level, level_eq_dist]
        have hdu : (T.trunc h).graph.dist (T.trunc h).root ⟨u, hu⟩ = (T.trunc h).level ⟨u, hu⟩ :=
          ((T.trunc h).level_eq_dist ⟨u, hu⟩).symm
        omega
      have hy₁ : T.graph.dist T.root y.1.1.1 = (T.trunc h).level ⟨u, hu⟩ + d := by
        have hd := (dist_induce_of_support_subset (T.trunc h).isTree
          ((T.trunc h).self_mem_closedDescendants ⟨u, hu⟩)
          ((T.trunc h).support_uniquePath_subset_closedDescendants ⟨u, hu⟩) y.1.2).symm.trans y.2
        have hanc := ((T.trunc h).isAncestor_iff_dist_add_dist_eq.mp y.1.2)
        have hdr : (T.trunc h).graph.dist (T.trunc h).root y.1 = T.graph.dist T.root y.1.1 := by
          rw [← level_eq_dist, trunc_level, level_eq_dist]
        have hdu : (T.trunc h).graph.dist (T.trunc h).root ⟨u, hu⟩ = (T.trunc h).level ⟨u, hu⟩ :=
          ((T.trunc h).level_eq_dist ⟨u, hu⟩).symm
        omega
      have hx₂ : T.graph.dist T.root x.1.1.1 = T.level u + d := by
        rwa [T.trunc_level h ⟨u, hu⟩] at hx₁
      have hy₂ : T.graph.dist T.root y.1.1.1 = T.level u + d := by
        rwa [T.trunc_level h ⟨u, hu⟩] at hy₁
      exact (T.levelOrder_cast_le_iff (by rw [T.trunc_level h ⟨u, hu⟩]) hx₁ hy₁ hx₂ hy₂).symm⟩
/-- Compatibility of `subtreeCount` with height truncation and sector restriction. -/
theorem trunc_sectorTree_subtreeCount {u : V} {h : ℕ} (hu : T.level u ≤ h) :
    ((T.trunc h).sectorTree ⟨u, hu⟩).subtreeCount =
      ((T.sectorTree u).trunc (h - T.level u)).subtreeCount :=
  (T.truncSectorIso hu).subtreeCount_eq

/-! #### Product Formula for Rooted Subtrees -/

private theorem mem_closedDescendants_child_of_isAncestor_ne_root {c v u : V}
    (hc : T.IsChild T.root c) (hcv : T.IsAncestor c v) (huv : T.IsAncestor u v) (hur : u ≠ T.root) :
    T.IsAncestor c u := by
  rcases T.isAncestor_or_isAncestor_of_isAncestor hcv huv with hcu | huc; · exact hcu
  · have hlt := T.level_le_of_isAncestor huc
    have hlc : T.level c = 1 := by rw [hc.level_eq, T.level_root]
    have hpos := T.level_pos_of_ne hur
    have huc_eq : u = c := by by_contra hne; have := T.level_lt_of_isAncestor_ne huc hne; omega
    exact huc_eq ▸ T.isAncestor_refl c
/-- Canonical equivalence decomposing `T.rootedSubtrees` over root children `c ∈ C_T(r)`. -/
noncomputable def rootedSubtreesPiOptionEquiv :
    T.rootedSubtrees ≃ ∀ c : T.children T.root, Option (T.sectorTree c.1).rootedSubtrees := by
  classical
  let fibre (f : ∀ c : T.children T.root, Option (T.sectorTree c.1).rootedSubtrees)
      (c : T.children T.root) : Set V :=
    {x : V | ∃ (hx : T.IsAncestor c.1 x) (Hc : (T.sectorTree c.1).rootedSubtrees),
      f c = some Hc ∧ ⟨x, hx⟩ ∈ ((T.sectorTree c.1).rootedSubtreesEquiv Hc).1}
  refine T.rootedSubtreesEquiv.trans
    { toFun := fun U c ↦ if hcU : c.1 ∈ U.1 then
          some ((T.sectorTree c.1).rootedSubtreesEquiv.symm
            ⟨{w : T.closedDescendants c.1 | w.1 ∈ U.1}, hcU, fun _ hv _ huv ↦
              U.2.2 hv ((T.sectorTree_isAncestor_iff c.1).mp huv)⟩)
        else none
      invFun := fun f ↦ ⟨{T.root} ∪ ⋃ c : T.children T.root, fibre f c,
        Set.mem_union_left _ (Set.mem_singleton T.root), fun v hv u huv ↦ by
          by_cases hur : u = T.root
          · exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr hur)
          · rcases hv with hv_root | hv_union
            · exact (hur (T.isAncestor_root_iff.mp (Set.mem_singleton_iff.mp hv_root ▸ huv))).elim
            · obtain ⟨c, hcv, Hc, hfc, hw⟩ := Set.mem_iUnion.mp hv_union
              have hcu := T.mem_closedDescendants_child_of_isAncestor_ne_root c.2 hcv huv hur
              exact Set.mem_union_right _ <| Set.mem_iUnion.mpr ⟨c, hcu, Hc, hfc,
                ((T.sectorTree c.1).rootedSubtreesEquiv Hc).2.2 hw
                  ((T.sectorTree_isAncestor_iff c.1).mpr huv)⟩⟩
      left_inv := fun U ↦ Subtype.ext <| Set.ext fun x ↦ ⟨fun hx ↦ by
        rcases hx with rfl | hx_union; · exact U.2.1
        · obtain ⟨c, _, Hc, hfc, hw⟩ := Set.mem_iUnion.mp hx_union
          by_cases hcU : c.1 ∈ U.1
          · simp only [hcU, ↓reduceDIte, Option.some.injEq] at hfc; subst hfc; simpa using hw
          · simp [hcU] at hfc, fun hxU ↦ by
        by_cases hxr : x = T.root
        · exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr hxr)
        · obtain ⟨c, ⟨hc_child, hxc⟩, -⟩ := T.mem_strictDescendants_iff_existsUnique_child.mp
            (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root x, hxr⟩)
          have hcU : c ∈ U.1 := U.2.2 hxU hxc
          let Hc : (T.sectorTree c).rootedSubtrees := (T.sectorTree c).rootedSubtreesEquiv.symm
            ⟨{w : T.closedDescendants c | w.1 ∈ U.1}, hcU, fun _ hv _ huv ↦
              U.2.2 hv ((T.sectorTree_isAncestor_iff c).mp huv)⟩
          exact Set.mem_union_right _ (Set.mem_iUnion.mpr
            ⟨⟨c, hc_child⟩, hxc, Hc, dite_eq_left hcU, by simpa [Hc] using hxU⟩)⟩
      right_inv := fun f ↦ funext fun c ↦ by
        have hc_disj : ∀ c' : T.children T.root, c' ≠ c →
            ∀ {x : V}, T.IsAncestor c.1 x → x ∉ fibre f c' := fun c' hne _ hx ⟨hx', _, _, _⟩ ↦
          Set.disjoint_left.mp
            (T.disjoint_closedDescendants_of_isChild_ne c'.2 c.2 (fun h ↦ hne (Subtype.ext h)))
            hx' hx
        cases hfc : f c with
        | none =>
          refine dite_eq_right fun hmem ↦ ?_
          rcases hmem with heq | hunion; · exact c.2.ne_root (Set.mem_singleton_iff.mp heq)
          · obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp hunion
            by_cases hcc' : c' = c
            · subst hcc'; obtain ⟨_, _, hfc', _⟩ := hc'; simp [hfc] at hfc'
            · exact hc_disj c' hcc' (T.isAncestor_refl c.1) hc'
        | some Hc =>
          have hc_in : c.1 ∈ ({T.root} ∪ ⋃ c', fibre f c') := Set.mem_union_right _ <|
            Set.mem_iUnion.mpr ⟨c, T.isAncestor_refl c.1, Hc, hfc,
              ((T.sectorTree c.1).rootedSubtreesEquiv Hc).2.1⟩
          dsimp only; rw [dite_eq_left hc_in, Option.some.injEq]
          apply (T.sectorTree c.1).rootedSubtreesEquiv.injective
          rw [Equiv.apply_symm_apply]; apply Subtype.ext; ext w; refine ⟨?_, fun hw ↦ ?_⟩
          · rintro (hw_root | hw_union)
            · have hw_mem : w.1 ∈ T.closedDescendants c.1 := w.2
              rw [Set.mem_singleton_iff.mp hw_root] at hw_mem
              exact (T.notMem_closedDescendants_of_isChild c.2 hw_mem).elim
            · obtain ⟨c', hw_c'⟩ := Set.mem_iUnion.mp hw_union
              by_cases hcc' : c' = c
              · subst hcc'; obtain ⟨_, Hc', hfc', hw'⟩ := hw_c'
                rw [hfc, Option.some.injEq] at hfc'; subst hfc'; exact hw'
              · exact (hc_disj c' hcc' w.2 hw_c').elim
          · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨c, w.2, Hc, hfc, hw⟩) }

/-- Product recursion for OR-subtrees: `s(T) = ∏ c ∈ C_T(r), (1 + s(T(c)))`. -/
theorem subtreeCount_eq_prod_children [Finite V] :
    T.subtreeCount =
      ∏ c ∈ (Set.toFinite (T.children T.root)).toFinset, (1 + (T.sectorTree c).subtreeCount) := by
  classical
  have := Fintype.ofFinite V
  rw [subtreeCount_def, Nat.card_congr T.rootedSubtreesPiOptionEquiv]
  let F := (Set.toFinite (T.children T.root)).toFinset
  let eF : {x : V // x ∈ F} ≃ T.children T.root :=
    Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← subtreeCount_def, Nat.add_comm _ 1]
  rw [← Finset.prod_attach F]
  exact Fintype.prod_equiv eF.symm (fun y ↦ 1 + (T.sectorTree y.1).subtreeCount)
    (fun x ↦ 1 + (T.sectorTree x.1).subtreeCount) fun _ ↦ rfl
/-- Product recursion for `T.subtreeCount` indexed by `T.isTree.childrenFinset T.root T.root`. -/
theorem subtreeCount_eq_prod_childrenFinset [Finite V] [T.graph.LocallyFinite] :
    T.subtreeCount =
      ∏ c ∈ T.isTree.childrenFinset T.root T.root, (1 + (T.sectorTree c).subtreeCount) := by
  rw [T.subtreeCount_eq_prod_children]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext c
  simp only [Set.Finite.mem_toFinset, mem_children_iff, IsTree.mem_childrenFinset_iff, isChild_def]
/-- Truncation recursion: `s(T_{h+1}) = ∏ c ∈ C_T(r), (1 + s(T(c)_h))`. -/
theorem trunc_succ_subtreeCount_eq_prod_childrenFinset [T.graph.LocallyFinite] (h : ℕ) :
    (T.trunc (h + 1)).subtreeCount = ∏ c ∈ T.isTree.childrenFinset T.root T.root,
      (1 + ((T.sectorTree c).trunc h).subtreeCount) := by
  classical
  have : Finite {v : V // T.level v ≤ h + 1} :=
    (T.isTree.finite_vertexLength_le T.root (h + 1)).to_subtype
  rw [(T.trunc (h + 1)).subtreeCount_eq_prod_children]
  refine Finset.prod_bij (fun c _ ↦ c.1)
    (fun c hc ↦ T.isTree.mem_childrenFinset_iff.mpr
      ((T.trunc_isChild_iff (h + 1)).mp ((Set.Finite.mem_toFinset _).mp hc)))
    (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · have hchild : T.IsChild T.root c := T.isTree.mem_childrenFinset_iff.mp hc
    exact ⟨⟨c, by rw [hchild.level_eq, T.level_root]; omega⟩,
      (Set.Finite.mem_toFinset _).mpr ((T.trunc_isChild_iff (h + 1)).mpr hchild), rfl⟩
  · have hchild : T.IsChild T.root c.1 :=
      (T.trunc_isChild_iff (h + 1)).mp ((Set.Finite.mem_toFinset _).mp hc)
    rw [T.trunc_sectorTree_subtreeCount c.2, show T.level c.1 = 1 by
      rw [hchild.level_eq, T.level_root], Nat.add_sub_cancel]

/-! ### Basic LFOR-Tree / LFOR-`i`-Tree Truncation Properties and Simple Power Bounds -/

/-- On a single-vertex tree, `T.leaves = {T.root}`. -/
theorem leaves_eq_singleton_root [Subsingleton V] : T.leaves = {T.root} := by
  ext u; rw [Subsingleton.elim u T.root]
  simp only [mem_leaves_iff, Set.eq_empty_iff_forall_notMem, mem_children_iff,
    Set.mem_singleton_iff, iff_true]
  exact fun v hv ↦ hv.ne (Subsingleton.elim T.root v)
/-- On a single-vertex tree, `T.leafCount = 1`. -/
@[simp] theorem leafCount_eq_one_of_subsingleton [Subsingleton V] : T.leafCount = 1 := by
  rw [leafCount_def, T.leaves_eq_singleton_root, Nat.card_unique]
theorem trunc_zero_leafCount : (T.trunc 0).leafCount = 1 :=
  let _ := T.subsingleton_truncZero
  (T.trunc 0).leafCount_eq_one_of_subsingleton
/-- Every LFOR-tree has a countable vertex carrier. -/
theorem IsLFORTree.countable {T : ORTree V} (hT : T.IsLFORTree) : Countable V := by
  let _ := hT.locallyFinite; exact T.isTree.countable_of_locallyFinite
/-- In an LFOR-tree, `{v : V // T.level v ≤ h}` is finite for every `h : ℕ`. -/
theorem IsLFORTree.finite_level_le {T : ORTree V} (hT : T.IsLFORTree) (h : ℕ) :
    Finite {v : V // T.level v ≤ h} := (hT.2 h).to_subtype
/-- In an LFOR-tree, every level set `T.levelSet h` is finite. -/
theorem IsLFORTree.finite_levelSet {T : ORTree V} (hT : T.IsLFORTree) (h : ℕ) :
    (T.levelSet h).Finite := (hT.2 h).subset fun _ hu ↦ hu.le
/-- `u` is an `i`-vertex iff `T.strictDescendants u` is infinite. -/
theorem isIVertex_iff_strictDescendants_infinite {u : V} :
    T.IsIVertex u ↔ (T.strictDescendants u).Infinite := by
  rw [isIVertex_def, T.closedDescendants_eq_insert_strictDescendants u,
    ← Set.not_finite, ← Set.not_finite, Set.finite_insert]
/-- Every ancestor of an `i`-vertex is an `i`-vertex. -/
theorem isIVertex_of_isAncestor {T : ORTree V} {u v : V}
    (h : T.IsAncestor u v) (hv : T.IsIVertex v) : T.IsIVertex u :=
  hv.mono fun _ hw ↦ T.isAncestor_trans h hw
/-- Every descendant of an `f`-vertex is an `f`-vertex. -/
theorem isFVertex_of_isDescendant {T : ORTree V} {v u : V}
    (h : T.IsDescendant v u) (hu : T.IsFVertex u) : T.IsFVertex v :=
  hu.subset fun _ hw ↦ T.isAncestor_trans (T.isDescendant_iff_isAncestor.mp h) hw
/-- The root of an LFOR-tree is an `i`-vertex. -/
theorem IsLFORTree.isIVertex_root {T : ORTree V} (hT : T.IsLFORTree) : T.IsIVertex T.root := by
  have := hT.1; rw [isIVertex_def, T.closedDescendants_root]; exact Set.infinite_univ
/-- Kőnig branching step: in an LFOR-tree, every `i`-vertex has at least one `i`-vertex child. -/
theorem IsLFORTree.exists_child_isIVertex {T : ORTree V} (hT : T.IsLFORTree) {u : V}
    (hu : T.IsIVertex u) : ∃ c ∈ T.children u, T.IsIVertex c := by
  let _ := hT.locallyFinite; by_contra hno; push Not at hno
  have hfin_union : (⋃ c ∈ T.children u, T.closedDescendants c).Finite :=
    (T.isTree.finite_children T.root u).biUnion fun c hc ↦ Set.not_infinite.mp (hno c hc)
  exact hu (T.closedDescendants_eq_insert_biUnion_children u ▸ hfin_union.insert u)
/-- Every LFOR-tree contains infinitely many `i`-vertices. -/
theorem IsLFORTree.infinite_iVertices {T : ORTree V} (hT : T.IsLFORTree) :
    {u : V | T.IsIVertex u}.Infinite := by
  let step : {u : V // T.IsIVertex u} → {u : V // T.IsIVertex u} := fun x ↦
    ⟨(hT.exists_child_isIVertex x.2).choose, (hT.exists_child_isIVertex x.2).choose_spec.2⟩
  have hstep_child : ∀ x, T.IsChild x.1 (step x).1 := fun x ↦
    (hT.exists_child_isIVertex x.2).choose_spec.1
  let seq : ℕ → {u : V // T.IsIVertex u} := fun n ↦ step^[n] ⟨T.root, hT.isIVertex_root⟩
  have hlev : ∀ n, T.level (seq n).1 = n := fun n ↦ by
    induction n with
    | zero => exact T.level_root
    | succ n ih =>
      have heq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      rw [heq, (hstep_child (seq n)).level_eq, ih]
  exact Set.infinite_of_injective_forall_mem (f := fun n ↦ (seq n).1)
    (fun m n hmn ↦ by have := congrArg T.level hmn; rwa [hlev m, hlev n] at this)
    (fun n ↦ (seq n).2)
@[simp] theorem sectorTree_isIVertex_iff (u : V) (w : T.closedDescendants u) :
    (T.sectorTree u).IsIVertex w ↔ T.IsIVertex w.1 := by
  have himg : Subtype.val '' (T.sectorTree u).closedDescendants w = T.closedDescendants w.1 := by
    ext x; refine ⟨?_, fun hx ↦ ⟨⟨x, T.isAncestor_trans w.2 hx⟩,
      (T.sectorTree_isAncestor_iff u).mpr hx, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩; exact (T.sectorTree_isAncestor_iff u).mp hz
  rw [isIVertex_def, isIVertex_def, ← himg, Set.infinite_image_iff Subtype.val_injective.injOn]
/-- For an LFOR-tree `T` and an `i`-vertex `u`, `T.sectorTree u` is again an LFOR-tree. -/
theorem IsLFORTree.sectorTree {T : ORTree V} (hT : T.IsLFORTree) {u : V} (hu : T.IsIVertex u) :
    (T.sectorTree u).IsLFORTree := by
  refine ⟨hu.to_subtype, fun h ↦ Set.Finite.of_finite_image (f := Subtype.val) ?_
    Subtype.val_injective.injOn⟩
  refine (hT.2 (T.level u + h)).subset ?_; rintro _ ⟨w, hw, rfl⟩
  simp only [Set.mem_ofPred_eq, sectorTree_level] at hw ⊢; omega
/-- If `T` is an LFOR-tree and every vertex in `T.closedDescendants u` is an `i`-vertex, then
`T.sectorTree u` is an LFOR-`i`-tree. -/
theorem IsLFORTree.isLFORITree_sectorTree_of_forall {T : ORTree V} (hT : T.IsLFORTree) {u : V}
    (hu : ∀ v ∈ T.closedDescendants u, T.IsIVertex v) : (T.sectorTree u).IsLFORITree :=
  ⟨hT.sectorTree (hu u (T.self_mem_closedDescendants u)),
    fun w ↦ (T.sectorTree_isIVertex_iff u w).mpr (hu w.1 w.2)⟩
/-- Every sector subtree `T.sectorTree u` of an LFOR-`i`-tree is an LFOR-`i`-tree. -/
theorem IsLFORITree.sectorTree {T : ORTree V} (hT : T.IsLFORITree) (u : V) :
    (T.sectorTree u).IsLFORITree := hT.1.isLFORITree_sectorTree_of_forall fun v _ ↦ hT.2 v
/-- In an LFOR-`i`-tree, every vertex has at least one child. -/
theorem IsLFORITree.children_nonempty {T : ORTree V} (hT : T.IsLFORITree) (u : V) :
    (T.children u).Nonempty := let ⟨c, hc, _⟩ := hT.1.exists_child_isIVertex (hT.2 u); ⟨c, hc⟩
/-- Every LFOR-`i`-tree has no leaves (`T.leaves = ∅`). -/
theorem IsLFORITree.leaves_eq_empty {T : ORTree V} (hT : T.IsLFORITree) : T.leaves = ∅ := by
  ext u; simp [(hT.children_nonempty u).ne_empty]
/-- Leaves of `T.trunc h` on an LFOR-`i`-tree are the vertices at level `h`. -/
theorem IsLFORITree.trunc_leaves_eq {T : ORTree V} (hT : T.IsLFORITree) (h : ℕ) :
    (T.trunc h).leaves = {v : {x : V // T.level x ≤ h} | T.level v.1 = h} := by
  ext v; simp only [mem_leaves_iff, Set.eq_empty_iff_forall_notMem, mem_children_iff,
    trunc_isChild_iff, Set.mem_ofPred_eq]
  refine ⟨fun hno ↦ ?_, fun hlev w (hw : T.IsChild v.1 w.1) ↦ ?_⟩
  · by_contra hne; have hlt : T.level v.1 < h := lt_of_le_of_ne v.2 hne
    obtain ⟨c, hc : T.IsChild v.1 c⟩ := hT.children_nonempty v.1
    exact hno ⟨c, by rw [hc.level_eq]; omega⟩ hc
  · have hl := hw.level_eq; have := w.2; omega
/-- On an LFOR-`i`-tree, `(T.trunc h).leafCount` equals `Nat.card (T.levelSet h)`. -/
theorem IsLFORITree.trunc_leafCount_eq {T : ORTree V} (hT : T.IsLFORITree) (h : ℕ) :
    (T.trunc h).leafCount = Nat.card (T.levelSet h) := by
  rw [leafCount_def, hT.trunc_leaves_eq h]
  exact Nat.card_congr ⟨fun v ↦ ⟨v.1.1, v.2⟩, fun x ↦ ⟨⟨x.1, x.2.le⟩, x.2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
/-- On an LFOR-`i`-tree, `h ↦ (T.trunc h).leafCount` is monotone. -/
theorem IsLFORITree.monotone_trunc_leafCount {T : ORTree V} (hT : T.IsLFORITree) :
    Monotone (fun h : ℕ ↦ (T.trunc h).leafCount) :=
  monotone_nat_of_le_succ fun h ↦ by
    rw [hT.trunc_leafCount_eq h, hT.trunc_leafCount_eq (h + 1)]
    have : Finite (T.levelSet (h + 1)) := (hT.1.finite_levelSet (h + 1)).to_subtype
    let nextVert : T.levelSet h → T.levelSet (h + 1) := fun u ↦
      ⟨(hT.children_nonempty u.1).choose, by
        have hc : T.IsChild u.1 _ := (hT.children_nonempty u.1).choose_spec
        rw [mem_levelSet_iff, hc.level_eq, T.mem_levelSet_iff.mp u.2]⟩
    refine Nat.card_le_card_of_injective nextVert fun u₁ u₂ heq ↦ ?_
    have hc₁ : T.IsChild u₁.1 (nextVert u₁).1 := (hT.children_nonempty u₁.1).choose_spec
    have hc₂ : T.IsChild u₂.1 (nextVert u₂).1 := (hT.children_nonempty u₂.1).choose_spec
    exact Subtype.ext (hc₁.parent_eq.symm.trans (congrArg Subtype.val heq ▸ hc₂.parent_eq))

/-- Positive leaf count at every truncation height of an LFOR-`i`-tree (`1 ≤ λ(T_h)`). -/
theorem IsLFORITree.one_le_trunc_leafCount {T : ORTree V} (hT : T.IsLFORITree) (h : ℕ) :
    1 ≤ (T.trunc h).leafCount :=
  T.trunc_zero_leafCount ▸ hT.monotone_trunc_leafCount (Nat.zero_le h)

/-- Level decomposition across root children on an LFOR-`i`-tree:
`λ(T_{h+1}) = ∑ c ∈ C_T(r), λ(T(c)_h)`. -/
theorem IsLFORITree.trunc_succ_leafCount_eq_sum_childrenFinset {T : ORTree V}
    [T.graph.LocallyFinite] (hT : T.IsLFORITree) (h : ℕ) :
    (T.trunc (h + 1)).leafCount =
      ∑ c ∈ T.isTree.childrenFinset T.root T.root, ((T.sectorTree c).trunc h).leafCount := by
  classical
  rw [hT.trunc_leafCount_eq (h + 1)]
  simp_rw [fun c ↦ (hT.sectorTree c).trunc_leafCount_eq h]
  let F := T.isTree.childrenFinset T.root T.root
  have : ∀ c : F, Finite ((T.sectorTree c.1).levelSet h) :=
    fun c ↦ ((hT.sectorTree c.1).1.finite_levelSet h).to_subtype
  have : Finite (T.levelSet (h + 1)) := (hT.1.finite_levelSet (h + 1)).to_subtype
  let e : (Σ c : F, (T.sectorTree c.1).levelSet h) ≃ T.levelSet (h + 1) :=
    { toFun := fun ⟨c, x⟩ ↦ ⟨x.1.1, by
        have hc : T.IsChild T.root c.1 := T.isTree.mem_childrenFinset_iff.mp c.2
        have hl := T.sectorTree_level_add c.1 x.1
        have hx : (T.sectorTree c.1).level x.1 = h := x.2
        rw [mem_levelSet_iff, ← hl, hx, hc.level_eq, T.level_root]⟩
      invFun := fun y ↦
        have hy_ne : y.1 ≠ T.root := by
          intro hr; have := y.2; rw [mem_levelSet_iff, hr] at this; simp at this
        let c := (T.mem_strictDescendants_iff_existsUnique_child.mp
          (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root y.1, hy_ne⟩)).choose
        have hc_spec := (T.mem_strictDescendants_iff_existsUnique_child.mp
          (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root y.1, hy_ne⟩)).choose_spec.1
        ⟨⟨c, T.isTree.mem_childrenFinset_iff.mpr hc_spec.1⟩, ⟨⟨y.1, hc_spec.2⟩, by
          rw [mem_levelSet_iff, sectorTree_level, T.mem_levelSet_iff.mp y.2,
            hc_spec.1.level_eq, T.level_root, Nat.add_sub_cancel]⟩⟩
      left_inv := fun ⟨c, x⟩ ↦ by
        have hc : T.IsChild T.root c.1 := T.isTree.mem_childrenFinset_iff.mp c.2
        have hy_ne : x.1.1 ≠ T.root := by
          intro hr; exact T.notMem_closedDescendants_of_isChild hc (hr ▸ x.1.2)
        have huniq := (T.mem_strictDescendants_iff_existsUnique_child.mp
          (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root x.1.1, hy_ne⟩)).choose_spec
        have hce : (T.mem_strictDescendants_iff_existsUnique_child.mp
            (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root x.1.1, hy_ne⟩)).choose = c.1 :=
          (huniq.2 c.1 ⟨hc, x.1.2⟩).symm
        have hsigma : ∀ {p q : Σ c : F, (T.sectorTree c.1).levelSet h},
            p.1 = q.1 → p.2.1.1 = q.2.1.1 → p = q := by
          rintro ⟨c₁, _⟩ ⟨_, _⟩ rfl hval
          exact congrArg (Sigma.mk c₁) (Subtype.ext (Subtype.ext hval))
        exact hsigma (Subtype.ext hce) rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let _ : ∀ c : F, Fintype ((T.sectorTree c.1).levelSet h) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (T.levelSet (h + 1)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_attach F]
  exact Finset.sum_congr rfl fun c _ ↦ (Nat.card_eq_fintype_card).symm

/-- For any LFOR-`i`-tree `T` and `h : ℕ`, `s(T_h) ≤ (h + 1) ^ λ(T_h)`. -/
theorem IsLFORITree.subtreeCount_le_pow_trunc_leafCount {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) : ∀ h : ℕ, (T.trunc h).subtreeCount ≤ (h + 1) ^ (T.trunc h).leafCount
  | 0 => by simp
  | h + 1 => by
    classical
    let _ := hT.1.locallyFinite
    rw [T.trunc_succ_subtreeCount_eq_prod_childrenFinset h,
      hT.trunc_succ_leafCount_eq_sum_childrenFinset h, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun c _ ↦ ?_
    have ih := (hT.sectorTree c).subtreeCount_le_pow_trunc_leafCount h
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt ((hT.sectorTree c).one_le_trunc_leafCount h))
    have hstep : ∀ n : ℕ, 1 + (h + 1) ^ (n + 1) ≤ (h + 1 + 1) ^ (n + 1)
      | 0 => by rw [pow_one, pow_one]; omega
      | n + 1 => by
        have hpos : 1 ≤ (h + 1 + 1) ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        have hle : (h + 1) ^ (n + 1) ≤ (h + 1 + 1) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
        calc 1 + (h + 1) ^ (n + 1 + 1) = 1 + (h + 1) ^ (n + 1) * (h + 1) := by rw [pow_succ]
          _ ≤ (h + 1 + 1) ^ (n + 1) + (h + 1 + 1) ^ (n + 1) * (h + 1) :=
              Nat.add_le_add hpos (Nat.mul_le_mul_right (h + 1) hle)
          _ = (h + 1 + 1) ^ (n + 1 + 1) :=
              (Nat.add_comm _ _).trans ((Nat.mul_succ _ (h + 1)).symm.trans (pow_succ _ _).symm)
    exact (Nat.add_le_add_left ih 1).trans (hm_eq ▸ hstep m)

/-- For any LFOR-`i`-tree `T` and `k ≤ h`, `(h - k + 1) ^ λ(T_k) ≤ s(T_h)`. -/
theorem IsLFORITree.pow_trunc_leafCount_le_subtreeCount {T : ORTree V}
    (hT : T.IsLFORITree) {k h : ℕ} (hkh : k ≤ h) :
    (h - k + 1) ^ (T.trunc k).leafCount ≤ (T.trunc h).subtreeCount := by
  classical
  have : Finite (T.levelSet k) := (hT.1.finite_levelSet k).to_subtype
  have : Finite {v : V // T.level v ≤ h} := hT.1.finite_level_le h
  let step : V → V := fun x ↦ (hT.children_nonempty x).choose
  have hstep : ∀ x : V, T.IsChild x (step x) := fun x ↦ (hT.children_nonempty x).choose_spec
  have hiter_anc : ∀ (x : V) (m : ℕ), T.IsAncestor x (step^[m] x) := fun x m ↦ by
    induction m with
    | zero => exact T.isAncestor_refl x
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact T.isAncestor_trans ih (hstep _).isAncestor
  have hiter_lev : ∀ (x : V) (m : ℕ), T.level (step^[m] x) = T.level x + m := fun x m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', (hstep _).level_eq, ih, Nat.add_assoc]
  have hiter_pred : ∀ (x : V) {m : ℕ} {w : V}, T.IsAncestor w (step^[m] x) →
      T.IsAncestor w x ∨ ∃ j ≤ m, w = step^[j] x := fun x m ↦ by
    induction m with
    | zero => intro w hw; exact Or.inl hw
    | succ m ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw
      have hne : step (step^[m] x) ≠ T.root := (hstep _).ne_root
      rw [T.isAncestor_iff_eq_or_isAncestor_parent hne, (hstep _).parent_eq] at hw
      rcases hw with rfl | hw'
      · exact Or.inr ⟨m + 1, le_rfl, (Function.iterate_succ_apply' step m x).symm⟩
      · rcases ih hw' with hwx | ⟨j, hj, rfl⟩
        · exact Or.inl hwx
        · exact Or.inr ⟨j, Nat.le_succ_of_le hj, rfl⟩
  let buildSet (f : T.levelSet k → Fin (h - k + 1)) : Set {v : V // T.level v ≤ h} :=
    {v | v.1 ∈ {z | T.level z ≤ k} ∪ ⋃ u : T.levelSet k, ⋃ j ≤ (f u).1, {step^[j] u.1}}
  let φ : (T.levelSet k → Fin (h - k + 1)) → (T.trunc h).rootedSubtrees := fun f ↦
    (T.trunc h).rootedSubtreesEquiv.symm ⟨buildSet f, Or.inl (by simp), by
      intro v hv w hvw
      have hvw' : T.IsAncestor w.1 v.1 := (T.trunc_isAncestor_iff h).mp hvw
      rcases hv with hvk | hv_ray
      · exact Or.inl ((T.level_le_of_isAncestor hvw').trans hvk)
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hv_ray
        obtain ⟨j, hj_le, hj_mem⟩ := Set.mem_iUnion₂.mp hu
        rw [Set.mem_singleton_iff] at hj_mem
        rw [hj_mem] at hvw'
        rcases hiter_pred u.1 hvw' with hwu | ⟨i, hi, hwi⟩
        · exact Or.inl ((T.level_le_of_isAncestor hwu).trans u.2.le)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion₂.mpr ⟨i, hi.trans hj_le, hwi⟩⟩)⟩
  have hφ_inj : Function.Injective φ := fun f₁ f₂ heq ↦ funext fun u ↦ Fin.ext <| by
    have hset : buildSet f₁ = buildSet f₂ :=
      congrArg Subtype.val (Equiv.symm_apply_eq (T.trunc h).rootedSubtreesEquiv |>.mp heq)
    have hmem_iff : ∀ (f : T.levelSet k → Fin (h - k + 1)) (m : ℕ) (hm : m ≤ h - k),
        (⟨step^[m] u.1, by rw [hiter_lev, u.2]; omega⟩ : {v : V // T.level v ≤ h}) ∈ buildSet f ↔
          m ≤ (f u).1 := fun f m hm ↦ by
      refine ⟨fun hmem ↦ ?_, fun hm_le ↦
        Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion₂.mpr ⟨m, hm_le, rfl⟩⟩)⟩
      rcases hmem with hle_k | hray
      · change T.level (step^[m] u.1) ≤ k at hle_k
        rw [hiter_lev, T.mem_levelSet_iff.mp u.2] at hle_k; omega
      · obtain ⟨u', hu'⟩ := Set.mem_iUnion.mp hray
        obtain ⟨j, hj_le, hj_eq⟩ := Set.mem_iUnion₂.mp hu'
        rw [Set.mem_singleton_iff] at hj_eq
        have hj_eq' : step^[m] u.1 = step^[j] u'.1 := hj_eq
        have hanc1 : T.IsAncestor u.1 (step^[m] u.1) := hiter_anc u.1 m
        have hanc2 : T.IsAncestor u'.1 (step^[m] u.1) := hj_eq'.symm ▸ hiter_anc u'.1 j
        have huu' : u = u' := Subtype.ext <| by
          rcases T.isAncestor_or_isAncestor_of_isAncestor hanc1 hanc2 with h12 | h21
          · by_contra hne; have := T.level_lt_of_isAncestor_ne h12 hne
            rw [u.2, u'.2] at this; exact lt_irrefl k this
          · by_contra hne; have := T.level_lt_of_isAncestor_ne h21 (Ne.symm hne)
            rw [u.2, u'.2] at this; exact lt_irrefl k this
        subst huu'
        have hmj : m = j := by
          have hl := congrArg T.level hj_eq'
          rw [hiter_lev, hiter_lev] at hl; omega
        omega
    have h1 : (f₁ u).1 ≤ (f₂ u).1 :=
      (hmem_iff f₂ (f₁ u).1 (Nat.le_of_lt_succ (f₁ u).2)).mp
        (hset ▸ (hmem_iff f₁ (f₁ u).1 (Nat.le_of_lt_succ (f₁ u).2)).mpr le_rfl)
    have h2 : (f₂ u).1 ≤ (f₁ u).1 :=
      (hmem_iff f₁ (f₂ u).1 (Nat.le_of_lt_succ (f₂ u).2)).mp
        (hset.symm ▸ (hmem_iff f₂ (f₂ u).1 (Nat.le_of_lt_succ (f₂ u).2)).mpr le_rfl)
    omega
  rw [hT.trunc_leafCount_eq k, subtreeCount_def]
  have hcard : Nat.card (T.levelSet k → Fin (h - k + 1)) =
      (h - k + 1) ^ Nat.card (T.levelSet k) := by
    rw [Nat.card_fun, Nat.card_fin]
  rw [← hcard]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- Combined natural power bounds: for any LFOR-`i`-tree `T` and `k ≤ h`,
`(h - k + 1) ^ λ(T_k) ≤ s(T_h) ≤ (h + 1) ^ λ(T_h)`. -/
theorem IsLFORITree.easy_subtreeCount_bounds {T : ORTree V} (hT : T.IsLFORITree)
    {k h : ℕ} (hkh : k ≤ h) :
    (h - k + 1) ^ (T.trunc k).leafCount ≤ (T.trunc h).subtreeCount ∧
      (T.trunc h).subtreeCount ≤ (h + 1) ^ (T.trunc h).leafCount :=
  ⟨hT.pow_trunc_leafCount_le_subtreeCount hkh, hT.subtreeCount_le_pow_trunc_leafCount h⟩

end SubtreesAndRecursion
end ORTree

end Papers.arxiv_2312_11379
