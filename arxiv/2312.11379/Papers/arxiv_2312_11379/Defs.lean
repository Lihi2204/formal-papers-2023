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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Order.UpperLower.Antichain
public import PaperLib.Order.UpperLower.CompactPoset

/-!
# Ordered Rooted Trees, Isomorphisms, Tree Poset Width, and LFOR-Tree Definitions

Core graph-theoretic and order-theoretic structures and predicates for `arXiv:2312.11379v1`:
ordered rooted trees (`ORTree`), ordered rooted tree isomorphisms (`ORTree.Iso`), extended poset
width (`posetWidth`), natural tree posets (`ORTree.ORTreePoset`, `ORTree.width`), leaves
(`ORTree.leaves`, `ORTree.leafCount`), and locally finite infinite OR-trees (`ORTree.IsLFORTree`,
`ORTree.IsIVertex`, `ORTree.IsFVertex`, `ORTree.IsLFORITree`).

## Main declarations

- `Papers.arxiv_2312_11379.ORTree`, `Papers.arxiv_2312_11379.ORTree.level`,
  `Papers.arxiv_2312_11379.ORTree.levelSet`, `Papers.arxiv_2312_11379.ORTree.closedDescendants`,
  `Papers.arxiv_2312_11379.ORTree.children`, `Papers.arxiv_2312_11379.ORTree.Iso`
- `Papers.arxiv_2312_11379.posetWidth`, `Papers.arxiv_2312_11379.ORTree.ORTreePoset`,
  `Papers.arxiv_2312_11379.ORTree.width`, `Papers.arxiv_2312_11379.ORTree.leaves`,
  `Papers.arxiv_2312_11379.ORTree.leafCount`
- `Papers.arxiv_2312_11379.ORTree.IsLFORTree`, `Papers.arxiv_2312_11379.ORTree.IsIVertex`,
  `Papers.arxiv_2312_11379.ORTree.IsFVertex`, `Papers.arxiv_2312_11379.ORTree.IsLFORITree`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- Section 2 conventions: `ORTree`, `ORTree.level`, `ORTree.levelSet`, `ORTree.children`,
  `ORTree.strictDescendants`, `ORTree.closedDescendants`, `ORTree.Iso`.
- `\label{def:inf-tree}`, `\label{def:i-tree}`:
  `posetWidth`, `ORTree.ORTreePoset`, `ORTree.width`, `ORTree.leaves`, `ORTree.leafCount`,
  `ORTree.IsLFORTree`, `ORTree.isLFORTree_iff_infinite_and_locallyFinite`, `ORTree.IsIVertex`,
  `ORTree.IsFVertex`, `ORTree.IsLFORITree`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open SimpleGraph

/-! ### Geodesic-Convex Induced Trees -/

/-- If `s` contains `u₀` and `(hG.uniquePath u₀ v).support` for all `v ∈ s`, `G.induce s` is a
tree. -/
theorem isTree_induce_of_support_subset {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {s : Set V} {u₀ : V} (hu₀ : u₀ ∈ s)
    (hs : ∀ ⦃v : V⦄, v ∈ s → ∀ ⦃w : V⦄, w ∈ (hG.uniquePath u₀ v).support → w ∈ s) :
    (G.induce s).IsTree := by
  have : Nonempty s := ⟨⟨u₀, hu₀⟩⟩
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hG.isAcyclic.induce s⟩
  exact Reachable.trans (Reachable.symm ⟨(hG.uniquePath u₀ x).induce s (fun _ hw ↦ hs hx hw)⟩)
    ⟨(hG.uniquePath u₀ y).induce s (fun _ hw ↦ hs hy hw)⟩

/-- Under geodesic convexity from `u₀`, unique paths from `⟨u₀, hu₀⟩` in `G.induce s` lift
`hG.uniquePath u₀ v`. -/
theorem uniquePath_induce_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {s : Set V} {u₀ : V} (hu₀ : u₀ ∈ s)
    (hs : ∀ ⦃v : V⦄, v ∈ s → ∀ ⦃w : V⦄, w ∈ (hG.uniquePath u₀ v).support → w ∈ s)
    {v : V} (hv : v ∈ s) :
    (isTree_induce_of_support_subset hG hu₀ hs).uniquePath ⟨u₀, hu₀⟩ ⟨v, hv⟩ =
      (hG.uniquePath u₀ v).induce s (fun _ hw ↦ hs hv hw) := by
  symm; apply (isTree_induce_of_support_subset hG hu₀ hs).uniquePath_eq_of_isPath
  refine Walk.IsPath.mk' ?_; rw [Walk.support_induce]; apply List.Nodup.of_map Subtype.val
  simpa using (hG.uniquePath_isPath u₀ v).support_nodup

/-- Under geodesic convexity from `u₀`, distances from `⟨u₀, hu₀⟩` in `G.induce s` equal
`G.dist`. -/
theorem dist_induce_of_support_subset {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {s : Set V} {u₀ : V} (hu₀ : u₀ ∈ s)
    (hs : ∀ ⦃v : V⦄, v ∈ s → ∀ ⦃w : V⦄, w ∈ (hG.uniquePath u₀ v).support → w ∈ s)
    {v : V} (hv : v ∈ s) : (G.induce s).dist ⟨u₀, hu₀⟩ ⟨v, hv⟩ = G.dist u₀ v := by
  let q := (hG.uniquePath u₀ v).induce s (fun _ hw ↦ hs hv hw)
  have h1 : q.length = (q.map (Embedding.induce s).toHom).length := (Walk.length_map _ _).symm
  have h2 : (q.map (Embedding.induce s).toHom).length = (hG.uniquePath u₀ v).length :=
    congrArg Walk.length (Walk.map_induce (hG.uniquePath u₀ v) (fun _ hw ↦ hs hv hw))
  rw [← (isTree_induce_of_support_subset hG hu₀ hs).uniquePath_length_eq_dist,
    uniquePath_induce_eq hG hu₀ hs hv, h1, h2, hG.uniquePath_length_eq_dist]

/-- Under geodesic convexity from `u₀`, `IsAncestor` in `G.induce s` is support membership. -/
theorem isAncestor_induce_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {s : Set V} {u₀ : V} (hu₀ : u₀ ∈ s)
    (hs : ∀ ⦃v : V⦄, v ∈ s → ∀ ⦃w : V⦄, w ∈ (hG.uniquePath u₀ v).support → w ∈ s) {x y : s} :
    (isTree_induce_of_support_subset hG hu₀ hs).IsAncestor ⟨u₀, hu₀⟩ x y ↔
      x.1 ∈ (hG.uniquePath u₀ y.1).support := by
  rw [IsTree.isAncestor_def, uniquePath_induce_eq hG hu₀ hs y.2, Walk.support_induce,
    List.mem_attachWith]

/-! ### Ordered Rooted Trees and Basic Graph/Order API -/

/-- An ordered rooted tree (`OR-tree`) on vertex type `V`: a connected acyclic simple graph
equipped with a designated root vertex and a left-to-right linear order on each level. -/
structure ORTree (V : Type*) where
  /-- Underlying simple graph of the ordered rooted tree. -/
  graph : SimpleGraph V
  /-- Designated root vertex. -/
  root : V
  /-- Proof that `graph` is a connected acyclic simple graph. -/
  isTree : graph.IsTree
  /-- Designated left-to-right linear order on the vertices at each level `h : ℕ`. -/
  levelOrder : ∀ h : ℕ, LinearOrder {u : V // graph.dist root u = h}

namespace ORTree
section Basic
variable {V : Type*} (T : ORTree V)

/-- Every ordered rooted tree has a nonempty vertex carrier, witnessed by `T.root`. -/
protected theorem nonempty (T : ORTree V) : Nonempty V := ⟨T.root⟩
/-- Level (distance from the root) of a vertex `u` in an ordered rooted tree `T`. -/
noncomputable def level (u : V) : ℕ := T.graph.vertexLength T.root u
theorem level_def (u : V) : T.level u = T.graph.vertexLength T.root u := rfl
theorem level_eq_dist (u : V) : T.level u = T.graph.dist T.root u :=
  T.graph.vertexLength_def T.root u
@[simp, grind =] theorem level_root : T.level T.root = 0 := T.graph.vertexLength_self T.root
@[simp] theorem level_eq_zero_iff {u : V} : T.level u = 0 ↔ u = T.root :=
  T.isTree.vertexLength_eq_zero_iff
theorem level_pos_of_ne {u : V} (hu : u ≠ T.root) : 0 < T.level u :=
  T.isTree.vertexLength_pos_of_ne hu
/-- The set $V_h(T)$ of vertices of `T` at level `h`. -/
def levelSet (h : ℕ) : Set V := {u : V | T.level u = h}
theorem levelSet_def (h : ℕ) : T.levelSet h = {u : V | T.level u = h} := rfl
@[simp, grind =] theorem mem_levelSet_iff {h : ℕ} {u : V} : u ∈ T.levelSet h ↔ T.level u = h :=
  Iff.rfl
@[simp] theorem levelSet_zero : T.levelSet 0 = {T.root} := by ext u; simp
/-- Distinct levels of `T` are disjoint. -/
theorem disjoint_levelSet {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) :
    Disjoint (T.levelSet h₁) (T.levelSet h₂) :=
  Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hne (hu₁.symm.trans hu₂)
/-- Canonical equivalence between `T.levelSet h` and `{u : V // T.graph.dist T.root u = h}`. -/
def levelSetEquiv (h : ℕ) : T.levelSet h ≃ {u : V // T.graph.dist T.root u = h} :=
  ⟨fun u ↦ ⟨u.1, (T.level_eq_dist u.1).symm.trans u.2⟩,
    fun u ↦ ⟨u.1, (T.level_eq_dist u.1).trans u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Left-to-right linear order on `T.levelSet h` induced by `T.levelOrder h`. -/
instance instLinearOrderLevelSet (h : ℕ) : LinearOrder (T.levelSet h) :=
  let _ := T.levelOrder h; LinearOrder.lift' (T.levelSetEquiv h) (T.levelSetEquiv h).injective
/-- Vertex `u` is an ancestor of `v` in `T` if `u` lies on the unique path from `T.root` to `v`. -/
def IsAncestor (u v : V) : Prop := T.isTree.IsAncestor T.root u v
/-- Vertex `v` is a descendant of `u` in `T` if `u` is an ancestor of `v`. -/
def IsDescendant (v u : V) : Prop := T.isTree.IsDescendant T.root v u
/-- Closed descendant set $D_T[u]$: `u` together with all descendants of `u` in `T`. -/
def closedDescendants (u : V) : Set V := T.isTree.sector T.root u
/-- Strict descendant set $D_T(u)$: all proper descendants of `u` in `T`. -/
def strictDescendants (u : V) : Set V := T.closedDescendants u \ {u}
/-- Vertex `v` is a child of `u` in `T` if `u` and `v` are adjacent and `T.IsAncestor u v`. -/
def IsChild (u v : V) : Prop := T.isTree.IsChild T.root u v
/-- The set $C_T(u)$ of children of `u` in `T`. -/
def children (u : V) : Set V := T.isTree.children T.root u
/-- The parent of `u` in `T` (mapping `T.root` to itself). -/
noncomputable def parent (u : V) : V := T.isTree.treeParent T.root u
theorem isAncestor_def (u v : V) : T.IsAncestor u v ↔ T.isTree.IsAncestor T.root u v := Iff.rfl
theorem isDescendant_def (v u : V) : T.IsDescendant v u ↔ T.isTree.IsDescendant T.root v u :=
  Iff.rfl
@[simp, grind =] theorem isDescendant_iff_isAncestor {v u : V} :
    T.IsDescendant v u ↔ T.IsAncestor u v := T.isTree.isDescendant_def T.root v u
theorem closedDescendants_def (u : V) : T.closedDescendants u = T.isTree.sector T.root u := rfl
@[simp, grind =] theorem mem_closedDescendants_iff {u v : V} :
    v ∈ T.closedDescendants u ↔ T.IsAncestor u v := Iff.rfl
theorem strictDescendants_def (u : V) : T.strictDescendants u = T.closedDescendants u \ {u} := rfl
@[simp, grind =] theorem mem_strictDescendants_iff {u v : V} :
    v ∈ T.strictDescendants u ↔ T.IsAncestor u v ∧ v ≠ u := by simp [strictDescendants_def]
theorem isChild_def (u v : V) : T.IsChild u v ↔ T.isTree.IsChild T.root u v := Iff.rfl
theorem children_def (u : V) : T.children u = T.isTree.children T.root u := rfl
@[simp, grind =] theorem mem_children_iff {u v : V} : v ∈ T.children u ↔ T.IsChild u v := Iff.rfl
theorem parent_def (u : V) : T.parent u = T.isTree.treeParent T.root u := rfl
@[simp] theorem isAncestor_refl (u : V) : T.IsAncestor u u := T.isTree.isAncestor_refl T.root u
@[simp] theorem isAncestor_root (u : V) : T.IsAncestor T.root u :=
  T.isTree.isAncestor_root T.root u
@[simp] theorem isAncestor_root_iff {u : V} : T.IsAncestor u T.root ↔ u = T.root :=
  T.isTree.isAncestor_root_iff
theorem isAncestor_antisymm {T : ORTree V} {u v : V}
    (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) : u = v :=
  T.isTree.isAncestor_antisymm huv hvu
theorem isAncestor_trans {T : ORTree V} {u v w : V}
    (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w :=
  T.isTree.isAncestor_trans huv hvw
theorem isAncestor_iff_dist_add_dist_eq {u v : V} :
    T.IsAncestor u v ↔ T.graph.dist T.root u + T.graph.dist u v = T.graph.dist T.root v :=
  T.isTree.isAncestor_iff_dist_add_dist_eq
theorem level_le_of_isAncestor {T : ORTree V} {u v : V} (h : T.IsAncestor u v) :
    T.level u ≤ T.level v := T.isTree.vertexLength_le_of_isAncestor h
theorem level_lt_of_isAncestor_ne {T : ORTree V} {u v : V} (h : T.IsAncestor u v) (hne : u ≠ v) :
    T.level u < T.level v := T.isTree.vertexLength_lt_of_isAncestor_ne h hne
private lemma isAncestor_of_isAncestor_of_dist_le {T : ORTree V} {u v w : V}
    (huw : T.IsAncestor u w) (hvw : T.IsAncestor v w)
    (hle : T.graph.dist T.root u ≤ T.graph.dist T.root v) : T.IsAncestor u v := by
  have h1 := T.isTree.uniquePath_append_of_mem_support huw
  have h2 := T.isTree.uniquePath_append_of_mem_support hvw
  have hlen_u := T.isTree.uniquePath_length_eq_dist T.root u
  have hlen_v := T.isTree.uniquePath_length_eq_dist T.root v
  have hu_eq : (T.isTree.uniquePath T.root w).getVert (T.graph.dist T.root u) = u := by
    rw [← h1, Walk.getVert_append]; simp [hlen_u]
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hv_eq : (T.isTree.uniquePath T.root w).getVert (T.graph.dist T.root v) = v := by
      rw [← h2, Walk.getVert_append]; simp [hlen_v]
    exact (by rw [← hu_eq, heq, hv_eq] : u = v) ▸ T.isAncestor_refl u
  · have hv_eq : (T.isTree.uniquePath T.root w).getVert (T.graph.dist T.root u) =
        (T.isTree.uniquePath T.root v).getVert (T.graph.dist T.root u) := by
      rw [← h2, Walk.getVert_append]; simp [hlen_v, hlt]
    rw [isAncestor_def, IsTree.isAncestor_def, ← hu_eq, hv_eq]; exact Walk.getVert_mem_support _ _
/-- Any two ancestors of a common vertex in an ordered rooted tree are comparable. -/
theorem isAncestor_or_isAncestor_of_isAncestor {T : ORTree V} {u v w : V}
    (huw : T.IsAncestor u w) (hvw : T.IsAncestor v w) : T.IsAncestor u v ∨ T.IsAncestor v u :=
  (le_total (T.graph.dist T.root u) (T.graph.dist T.root v)).imp
    (isAncestor_of_isAncestor_of_dist_le huw hvw) (isAncestor_of_isAncestor_of_dist_le hvw huw)
theorem self_mem_closedDescendants (u : V) : u ∈ T.closedDescendants u :=
  T.isTree.self_mem_sector T.root u
@[simp] theorem closedDescendants_root : T.closedDescendants T.root = Set.univ :=
  T.isTree.sector_root T.root
theorem closedDescendants_eq_insert_strictDescendants (u : V) :
    T.closedDescendants u = insert u (T.strictDescendants u) := by
  ext v; by_cases hvu : v = u <;> simp [hvu]
theorem closedDescendants_eq_insert_biUnion_children (u : V) :
    T.closedDescendants u = insert u (⋃ c ∈ T.children u, T.closedDescendants c) :=
  T.isTree.sector_eq_insert_biUnion_children T.root u
theorem IsChild.adj {T : ORTree V} {u v : V} (h : T.IsChild u v) : T.graph.Adj u v := h.1
theorem IsChild.ne {T : ORTree V} {u v : V} (h : T.IsChild u v) : u ≠ v := h.1.ne
theorem IsChild.isAncestor {T : ORTree V} {u v : V} (h : T.IsChild u v) : T.IsAncestor u v := h.2
theorem IsChild.level_eq {T : ORTree V} {u v : V} (h : T.IsChild u v) :
    T.level v = T.level u + 1 := IsTree.IsChild.vertexLength_eq h
theorem IsChild.ne_root {T : ORTree V} {u v : V} (h : T.IsChild u v) : v ≠ T.root :=
  IsTree.IsChild.ne_root h
theorem isChild_iff_adj_and_level_eq {u v : V} :
    T.IsChild u v ↔ T.graph.Adj u v ∧ T.level v = T.level u + 1 := by
  rw [isChild_def, T.isTree.isChild_iff_adj_and_dist_eq, level_eq_dist, level_eq_dist]
theorem adj_iff_isChild_or_isChild {u v : V} :
    T.graph.Adj u v ↔ T.IsChild u v ∨ T.IsChild v u := T.isTree.adj_iff_isChild_or_isChild
theorem notMem_closedDescendants_of_isChild {T : ORTree V} {u v : V} (h : T.IsChild u v) :
    u ∉ T.closedDescendants v := T.isTree.notMem_sector_of_isChild h
theorem disjoint_closedDescendants_of_isChild_ne {T : ORTree V} {u c₁ c₂ : V}
    (h₁ : T.IsChild u c₁) (h₂ : T.IsChild u c₂) (hne : c₁ ≠ c₂) :
    Disjoint (T.closedDescendants c₁) (T.closedDescendants c₂) :=
  T.isTree.disjoint_sector_of_isChild_ne h₁ h₂ hne
theorem mem_strictDescendants_iff_existsUnique_child {u v : V} :
    v ∈ T.strictDescendants u ↔ ∃! c, T.IsChild u c ∧ v ∈ T.closedDescendants c := by
  rw [mem_strictDescendants_iff, ← mem_closedDescendants_iff]
  exact T.isTree.mem_sector_ne_iff_existsUnique_child
@[simp] theorem parent_root : T.parent T.root = T.root := T.isTree.treeParent_root T.root
theorem isChild_parent {u : V} (hu : u ≠ T.root) : T.IsChild (T.parent u) u :=
  T.isTree.isChild_treeParent hu
theorem parent_eq_iff {u w : V} (hu : u ≠ T.root) : T.parent u = w ↔ T.IsChild w u :=
  T.isTree.treeParent_eq_iff hu
theorem IsChild.parent_eq {T : ORTree V} {w u : V} (h : T.IsChild w u) : T.parent u = w :=
  T.isTree.isAncestor_treeParent_of_isChild h
theorem level_parent_add_one {u : V} (hu : u ≠ T.root) : T.level (T.parent u) + 1 = T.level u :=
  T.isTree.vertexLength_treeParent_add_one hu
theorem isAncestor_iff_eq_or_isAncestor_parent {u v : V} (hv : v ≠ T.root) :
    T.IsAncestor u v ↔ u = v ∨ T.IsAncestor u (T.parent v) :=
  T.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv
/-- Transport of `T.levelOrder` across equal level indices. -/
theorem levelOrder_cast_le_iff {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a b : V}
    (ha₁ : T.graph.dist T.root a = n₁) (hb₁ : T.graph.dist T.root b = n₁)
    (ha₂ : T.graph.dist T.root a = n₂) (hb₂ : T.graph.dist T.root b = n₂) :
    @LE.le {z : V // T.graph.dist T.root z = n₁} (T.levelOrder n₁).toLE ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔
      @LE.le {z : V // T.graph.dist T.root z = n₂} (T.levelOrder n₂).toLE ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
  subst hn; rfl
end Basic

/-! ### Ordered Rooted Tree Isomorphisms -/

/-- Bundled isomorphism between two ordered rooted trees `T₁` and `T₂`. -/
structure Iso {V₁ V₂ : Type*} (T₁ : ORTree V₁) (T₂ : ORTree V₂) where
  /-- Underlying graph isomorphism `T₁.graph ≃g T₂.graph`. -/
  toGraphIso : T₁.graph ≃g T₂.graph
  /-- Preservation of the designated root vertex. -/
  map_root : toGraphIso T₁.root = T₂.root
  /-- Preservation and reflection of the left-to-right linear order at every level `h`. -/
  map_levelOrder_le_iff :
    ∀ {h : ℕ} (u v : {x : V₁ // T₁.graph.dist T₁.root x = h}),
      @LE.le {y : V₂ // T₂.graph.dist T₂.root y = h} (T₂.levelOrder h).toLE
        ⟨toGraphIso u.1, by rw [← map_root, toGraphIso.dist_eq, u.2]⟩
        ⟨toGraphIso v.1, by rw [← map_root, toGraphIso.dist_eq, v.2]⟩ ↔
      @LE.le {x : V₁ // T₁.graph.dist T₁.root x = h} (T₁.levelOrder h).toLE u v

namespace Iso
section API
variable {V₁ V₂ V₃ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂} {T₃ : ORTree V₃}

/-- `EquivLike` instance on `ORTree.Iso` via the underlying vertex bijection. -/
instance instEquivLike : EquivLike (Iso T₁ T₂) V₁ V₂ :=
  { coe := fun f ↦ f.toGraphIso, inv := fun f ↦ f.toGraphIso.symm
    left_inv := fun f ↦ f.toGraphIso.left_inv, right_inv := fun f ↦ f.toGraphIso.right_inv
    coe_injective' := fun f g hfg _ ↦ by cases f; cases g; congr; exact DFunLike.coe_injective hfg }
@[ext] theorem ext {f g : Iso T₁ T₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_toGraphIso (f : Iso T₁ T₂) : (f.toGraphIso : V₁ → V₂) = f := rfl
@[simp] theorem apply_root (f : Iso T₁ T₂) : f T₁.root = T₂.root := f.map_root
@[simp] theorem map_adj_iff (f : Iso T₁ T₂) {u v : V₁} :
    T₂.graph.Adj (f u) (f v) ↔ T₁.graph.Adj u v := f.toGraphIso.map_adj_iff
@[simp] theorem map_dist (f : Iso T₁ T₂) (u v : V₁) :
    T₂.graph.dist (f u) (f v) = T₁.graph.dist u v := f.toGraphIso.dist_eq u v
@[simp] theorem map_level (f : Iso T₁ T₂) (u : V₁) : T₂.level (f u) = T₁.level u := by
  rw [level_eq_dist, level_eq_dist, ← f.apply_root, f.map_dist]
@[simp] theorem map_isAncestor_iff (f : Iso T₁ T₂) {u v : V₁} :
    T₂.IsAncestor (f u) (f v) ↔ T₁.IsAncestor u v := by
  rw [isAncestor_iff_dist_add_dist_eq, isAncestor_iff_dist_add_dist_eq, ← f.apply_root,
    f.map_dist, f.map_dist, f.map_dist]
@[simp] theorem map_isChild_iff (f : Iso T₁ T₂) {u v : V₁} :
    T₂.IsChild (f u) (f v) ↔ T₁.IsChild u v := by
  rw [isChild_iff_adj_and_level_eq, isChild_iff_adj_and_level_eq, f.map_adj_iff, f.map_level,
    f.map_level]
/-- Identity isomorphism on an ordered rooted tree `T`. -/
def refl (T : ORTree V₁) : Iso T T := ⟨SimpleGraph.Iso.refl, rfl, fun _ _ ↦ Iff.rfl⟩
@[simp] theorem refl_apply (T : ORTree V₁) (u : V₁) : Iso.refl T u = u := rfl
/-- Inverse isomorphism of an ordered rooted tree isomorphism `f`. -/
def symm (f : Iso T₁ T₂) : Iso T₂ T₁ :=
  ⟨f.toGraphIso.symm, f.toGraphIso.symm_apply_eq.mpr f.map_root.symm, fun {h} u v ↦ by
    let u' : {x : V₁ // T₁.graph.dist T₁.root x = h} := ⟨f.toGraphIso.symm u.1, by
      rw [← f.toGraphIso.dist_eq, f.map_root, f.toGraphIso.apply_symm_apply, u.2]⟩
    let v' : {x : V₁ // T₁.graph.dist T₁.root x = h} := ⟨f.toGraphIso.symm v.1, by
      rw [← f.toGraphIso.dist_eq, f.map_root, f.toGraphIso.apply_symm_apply, v.2]⟩
    have hu : (⟨f.toGraphIso u'.1, by rw [← f.map_root, f.toGraphIso.dist_eq, u'.2]⟩ :
        {y : V₂ // T₂.graph.dist T₂.root y = h}) = u := Subtype.ext (f.toGraphIso.right_inv u.1)
    have hv : (⟨f.toGraphIso v'.1, by rw [← f.map_root, f.toGraphIso.dist_eq, v'.2]⟩ :
        {y : V₂ // T₂.graph.dist T₂.root y = h}) = v := Subtype.ext (f.toGraphIso.right_inv v.1)
    simpa only [hu, hv] using (f.map_levelOrder_le_iff u' v').symm⟩
@[simp] theorem symm_apply_apply (f : Iso T₁ T₂) (u : V₁) : f.symm (f u) = u :=
  f.toGraphIso.left_inv u
@[simp] theorem apply_symm_apply (f : Iso T₁ T₂) (v : V₂) : f (f.symm v) = v :=
  f.toGraphIso.right_inv v
/-- Composition of ordered rooted tree isomorphisms. -/
def trans (f : Iso T₁ T₂) (g : Iso T₂ T₃) : Iso T₁ T₃ :=
  ⟨f.toGraphIso.trans g.toGraphIso, by simp [f.map_root, g.map_root], fun u v ↦
    (g.map_levelOrder_le_iff ⟨f.toGraphIso u.1, by rw [← f.map_root, f.toGraphIso.dist_eq, u.2]⟩
      ⟨f.toGraphIso v.1, by rw [← f.map_root, f.toGraphIso.dist_eq, v.2]⟩).trans
      (f.map_levelOrder_le_iff u v)⟩
@[simp] theorem trans_apply (f : Iso T₁ T₂) (g : Iso T₂ T₃) (u : V₁) : (f.trans g) u = g (f u) :=
  rfl
/-- Order isomorphism `T₁.levelSet h ≃o T₂.levelSet h` induced by `f : Iso T₁ T₂`. -/
def levelSetOrderIso (f : Iso T₁ T₂) (h : ℕ) : T₁.levelSet h ≃o T₂.levelSet h :=
  ⟨⟨fun u ↦ ⟨f u.1, by rw [mem_levelSet_iff, f.map_level]; exact u.2⟩,
    fun v ↦ ⟨f.symm v.1, by rw [mem_levelSet_iff, f.symm.map_level]; exact v.2⟩,
    fun u ↦ Subtype.ext (f.symm_apply_apply u.1), fun v ↦ Subtype.ext (f.apply_symm_apply v.1)⟩,
    f.map_levelOrder_le_iff (T₁.levelSetEquiv h _) (T₁.levelSetEquiv h _)⟩
end API
end Iso
end ORTree

/-! ### Extended Poset Width, Tree Poset, Leaves, and LFOR-Tree Predicates -/

/-- Extended antichain width $w(P) \in \mathbb{N}_\infty$ of a type `P` equipped with `≤`. -/
noncomputable def posetWidth (P : Type*) [LE P] : ℕ∞ :=
  ⨆ A : Order.Antichain P, (A : Set P).encard
theorem posetWidth_def (P : Type*) [LE P] :
    posetWidth P = ⨆ A : Order.Antichain P, (A : Set P).encard := rfl
/-- Every antichain `s : Set P` has extended cardinality at most `posetWidth P`. -/
theorem encard_le_posetWidth {P : Type*} [LE P] {s : Set P} (hs : IsAntichain (· ≤ ·) s) :
    s.encard ≤ posetWidth P := le_iSup (fun A : Order.Antichain P ↦ (A : Set P).encard) ⟨s, hs⟩
@[simp, grind =] theorem posetWidth_le_iff {P : Type*} [LE P] {k : ℕ∞} :
    posetWidth P ≤ k ↔ ∀ A : Order.Antichain P, (A : Set P).encard ≤ k := iSup_le_iff
/-- On any finite partial order, `posetWidth P` equals `(Order.antichainWidth P : ℕ∞)`. -/
theorem posetWidth_eq_antichainWidth (P : Type*) [PartialOrder P] [Fintype P] :
    posetWidth P = (Order.antichainWidth P : ℕ∞) := by
  refine le_antisymm (iSup_le fun A ↦ ?_) ?_
  · let F : Finset P := (Set.toFinite (A : Set P)).toFinset
    have hF : (F : Set P) = (A : Set P) := Set.Finite.coe_toFinset _
    rw [← hF, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Order.card_le_antichainWidth (hF ▸ A.isAntichain))
  · obtain ⟨F, hF, hcard⟩ := Order.exists_isAntichain_card_eq_antichainWidth P
    rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard]; exact encard_le_posetWidth hF
/-- `posetWidth` is invariant under order isomorphism. -/
theorem posetWidth_eq_of_orderIso {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    posetWidth P = posetWidth Q := by
  rw [posetWidth_def, posetWidth_def, ← (Order.Antichain.map e).iSup_comp]
  exact iSup_congr fun A ↦ by rw [Order.Antichain.coe_map, e.injective.encard_image]

namespace ORTree
section PosetAndLFORTrees

/-- Vertex carrier `V` equipped with the natural partial order of `T` (`⊤ = T.root`). -/
structure ORTreePoset {V : Type*} (T : ORTree V) where
  /-- Underlying vertex of `T`. -/
  ofORTreePoset : V
  deriving DecidableEq
variable {V : Type*} (T : ORTree V)
/-- Canonical equivalence wrapping vertices of `V` into `T.ORTreePoset`. -/
def toORTreePoset : V ≃ T.ORTreePoset :=
  ⟨ORTreePoset.mk, ORTreePoset.ofORTreePoset, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem ofORTreePoset_toORTreePoset (u : V) :
    (T.toORTreePoset u).ofORTreePoset = u := rfl
@[simp] theorem toORTreePoset_ofORTreePoset (p : T.ORTreePoset) :
    T.toORTreePoset p.ofORTreePoset = p := rfl
@[simp] theorem toORTreePoset_symm_apply (p : T.ORTreePoset) :
    T.toORTreePoset.symm p = p.ofORTreePoset := rfl
/-- Natural partial order on `T.ORTreePoset` defined by `p ≤ q ↔ T.IsAncestor q p`. -/
instance instPartialOrderORTreePoset : PartialOrder T.ORTreePoset :=
  { le := fun p q ↦ T.IsAncestor q.ofORTreePoset p.ofORTreePoset
    le_refl := fun p ↦ T.isAncestor_refl p.ofORTreePoset
    le_trans := fun _ _ _ hpq hqr ↦ T.isAncestor_trans hqr hpq
    le_antisymm := fun _ _ hpq hqp ↦ congrArg T.toORTreePoset (T.isAncestor_antisymm hqp hpq) }
/-- `T.root` is the unique top element of `T.ORTreePoset`. -/
instance instOrderTopORTreePoset : OrderTop T.ORTreePoset :=
  { top := T.toORTreePoset T.root, le_top := fun p ↦ T.isAncestor_root p.ofORTreePoset }
/-- Transfer `Finite` from `V` to `T.ORTreePoset`. -/
instance instFiniteORTreePoset [Finite V] : Finite T.ORTreePoset :=
  Finite.of_equiv V T.toORTreePoset
/-- Transfer `Fintype` from `V` to `T.ORTreePoset`. -/
instance instFintypeORTreePoset [Fintype V] : Fintype T.ORTreePoset :=
  Fintype.ofEquiv V T.toORTreePoset
@[simp, grind =] theorem toORTreePoset_le_iff {u v : V} :
    T.toORTreePoset u ≤ T.toORTreePoset v ↔ T.IsAncestor v u := Iff.rfl
@[simp, grind =] theorem toORTreePoset_lt_iff {u v : V} :
    T.toORTreePoset u < T.toORTreePoset v ↔ T.IsAncestor v u ∧ u ≠ v := by
  rw [lt_iff_le_and_ne, toORTreePoset_le_iff, ne_eq, T.toORTreePoset.injective.eq_iff]
@[simp] theorem toORTreePoset_root : T.toORTreePoset T.root = ⊤ := rfl
@[simp] theorem ofORTreePoset_top : (⊤ : T.ORTreePoset).ofORTreePoset = T.root := rfl
/-- Ascending chains in `T.ORTreePoset` strictly decrease `T.level`, so `>` is well-founded. -/
instance instWellFoundedGTORTreePoset : WellFoundedGT T.ORTreePoset :=
  StrictAnti.wellFoundedGT (f := fun p : T.ORTreePoset ↦ T.level p.ofORTreePoset) fun p q hlt ↦
    let h := (T.toORTreePoset_lt_iff (u := p.ofORTreePoset) (v := q.ofORTreePoset)).mp hlt
    T.level_lt_of_isAncestor_ne h.1 h.2.symm
/-- Any OR-tree isomorphism induces an order isomorphism between the associated tree posets. -/
def Iso.posetOrderIso {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂} (f : Iso T₁ T₂) :
    T₁.ORTreePoset ≃o T₂.ORTreePoset :=
  ⟨⟨fun p ↦ T₂.toORTreePoset (f p.ofORTreePoset),
    fun q ↦ T₁.toORTreePoset (f.symm q.ofORTreePoset),
    fun p ↦ congrArg T₁.toORTreePoset (f.symm_apply_apply p.ofORTreePoset),
    fun q ↦ congrArg T₂.toORTreePoset (f.apply_symm_apply q.ofORTreePoset)⟩, f.map_isAncestor_iff⟩
/-- Poset width $w(T) \in \mathbb{N}_\infty$ of `T` under its natural partial order. -/
noncomputable def width : ℕ∞ := posetWidth T.ORTreePoset
theorem width_def : T.width = posetWidth T.ORTreePoset := rfl
/-- Isomorphic ordered rooted trees have equal poset width. -/
theorem Iso.width_eq {V₁ V₂ : Type*} {T₁ : ORTree V₁} {T₂ : ORTree V₂} (f : Iso T₁ T₂) :
    T₁.width = T₂.width := posetWidth_eq_of_orderIso f.posetOrderIso
/-- Set of leaves of `T`: vertices with no children in `T`. -/
def leaves : Set V := {u : V | T.children u = ∅}
theorem leaves_def : T.leaves = {u : V | T.children u = ∅} := rfl
@[simp, grind =] theorem mem_leaves_iff {u : V} : u ∈ T.leaves ↔ T.children u = ∅ := Iff.rfl
/-- Number $\lambda(T)$ of leaves of `T` (`Nat.card T.leaves`). -/
noncomputable def leafCount : ℕ := Nat.card T.leaves
theorem leafCount_def : T.leafCount = Nat.card T.leaves := rfl
/-- Locally finite infinite OR-tree (`LFOR-tree`): `Infinite V` and finite level balls. -/
def IsLFORTree : Prop := Infinite V ∧ ∀ h : ℕ, {v : V | T.level v ≤ h}.Finite
theorem isLFORTree_def :
    T.IsLFORTree ↔ Infinite V ∧ ∀ h : ℕ, {v : V | T.level v ≤ h}.Finite := Iff.rfl
@[simp, grind =] theorem isLFORTree_iff :
    T.IsLFORTree ↔ Infinite V ∧ ∀ h : ℕ, {v : V | T.level v ≤ h}.Finite := Iff.rfl
/-- Every LFOR-tree has a locally finite underlying graph. -/
@[instance_reducible] noncomputable def IsLFORTree.locallyFinite {T : ORTree V}
    (hT : T.IsLFORTree) : T.graph.LocallyFinite := fun u ↦ by
  refine ((hT.2 (T.level u + 1)).subset fun v hv ↦ ?_).fintype
  rcases T.adj_iff_isChild_or_isChild.mp hv with hchild | hup
  · simp [hchild.level_eq]
  · have hl := hup.level_eq; simp only [Set.mem_ofPred_eq]; omega
/-- Equivalence of `T.IsLFORTree` with `Infinite V` and graph local finiteness. -/
theorem isLFORTree_iff_infinite_and_locallyFinite :
    T.IsLFORTree ↔ Infinite V ∧ Nonempty T.graph.LocallyFinite :=
  ⟨fun hT ↦ ⟨hT.1, ⟨hT.locallyFinite⟩⟩,
    fun ⟨hinf, ⟨_⟩⟩ ↦ ⟨hinf, fun h ↦ T.isTree.finite_vertexLength_le T.root h⟩⟩
/-- A vertex `u` of `T` is an `i`-vertex if it has infinitely many descendants. -/
def IsIVertex (u : V) : Prop := (T.closedDescendants u).Infinite
/-- A vertex `u` of `T` is an `f`-vertex if it has finitely many descendants. -/
def IsFVertex (u : V) : Prop := (T.closedDescendants u).Finite
theorem isIVertex_def (u : V) : T.IsIVertex u ↔ (T.closedDescendants u).Infinite := Iff.rfl
theorem isFVertex_def (u : V) : T.IsFVertex u ↔ (T.closedDescendants u).Finite := Iff.rfl
/-- `u` is an `f`-vertex iff `u` is not an `i`-vertex. -/
@[simp, grind =] theorem isFVertex_iff_not_isIVertex {u : V} :
    T.IsFVertex u ↔ ¬ T.IsIVertex u := Set.not_infinite.symm
/-- An `LFOR-i-tree` is an LFOR-tree in which every vertex is an `i`-vertex. -/
def IsLFORITree : Prop := T.IsLFORTree ∧ ∀ u : V, T.IsIVertex u
theorem isLFORITree_def : T.IsLFORITree ↔ T.IsLFORTree ∧ ∀ u : V, T.IsIVertex u := Iff.rfl
@[simp, grind =] theorem isLFORITree_iff :
    T.IsLFORITree ↔ T.IsLFORTree ∧ ∀ u : V, T.IsIVertex u := Iff.rfl
end PosetAndLFORTrees
end ORTree

end Papers.arxiv_2312_11379
