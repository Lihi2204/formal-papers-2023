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

public import Papers.arxiv_2312_11379.ChainDecomp
public import Papers.arxiv_2312_11379.KaryTrees

/-!
# General LFOR-Tree Structure, Width Decomposition, and Thin vs. Fat LFOR-Trees

Induced `i`-subtrees and maximal `f`-subtrees, bipartition and minimal chain decomposition,
width formula $w(\mathbf{T}) = w(\mathbf{T}^i) + l(\mathbf{T})$, thin versus fat LFOR-trees,
and the infinite `2`-caterpillar witnesses for Section 4 of Agnarsson, Alhajjar, and Dawkins
(`arXiv:2312.11379v1`, standard Lean axioms).

## Main declarations

- `Papers.arxiv_2312_11379.ORTree.IsLFORTree.iSubtree`,
  `Papers.arxiv_2312_11379.ORTree.IsFSubtree`,
  `Papers.arxiv_2312_11379.ORTree.maximalFVertices`
- `Papers.arxiv_2312_11379.ORTree.IsLFORTree.exists_chain_decomp`,
  `Papers.arxiv_2312_11379.ORTree.IsLFORTree.width_eq_iSubtree_width_add_leaves_encard`
- `Papers.arxiv_2312_11379.ORTree.IsThin`, `Papers.arxiv_2312_11379.ORTree.IsFat`,
  `Papers.arxiv_2312_11379.ORTree.IsFat.not_eventually_subtreeCount_le_polynomial`
- In `Papers.arxiv_2312_11379`: `width_infiniteTwoCaterpillar`,
  `isThin_infiniteTwoCaterpillar`, `trunc_infiniteTwoCaterpillar_subtreeCount`,
  `not_exists_polynomial_eventually_ge_infiniteTwoCaterpillar_subtreeCount`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 4:
- `\label{def:i-tree-f-trees}` & `\label{obs:i-f-subtrees}` (lines 1943–1978):
  `ORTree.IsLFORTree.iSubtree`, `ORTree.IsFSubtree`, `ORTree.maximalFVertices`.
- `\label{eqn:LFOR-part}`, `\label{exa:2-caterp}`
  (lines 1979–2047): `ORTree.IsLFORTree.exists_chain_decomp`,
  `ORTree.IsLFORTree.width_eq_iSubtree_width_add_leaves_encard`, `width_infiniteTwoCaterpillar`.
- `\label{def:fat-thin}`, Figure `\label{thinfattrees}`,
  `\label{exa:2-caterp-exp}` (lines 2048–2112): `ORTree.IsThin`, `ORTree.IsFat`,
  `ORTree.IsFat.not_eventually_subtreeCount_le_polynomial`,
  `trunc_infiniteTwoCaterpillar_subtreeCount`,
  `not_exists_polynomial_eventually_ge_infiniteTwoCaterpillar_subtreeCount`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_11379

open SimpleGraph
open scoped Function

/-! ### General LFOR-Tree Structure, Width Decomposition, and Thin vs. Fat LFOR-Trees -/

namespace ORTree
variable {V : Type*} (T : ORTree V)

private theorem support_isIVertex : ∀ ⦃v : V⦄, v ∈ {x : V | T.IsIVertex x} →
    ∀ ⦃w : V⦄, w ∈ (T.isTree.uniquePath T.root v).support → w ∈ {x : V | T.IsIVertex x} :=
  fun _ hv _ hw ↦ T.isIVertex_of_isAncestor hw hv

/-- Induced `i`-subtree $\mathbf{T}^i$ of an LFOR-tree `T` on `{u : V // T.IsIVertex u}`. -/
noncomputable def IsLFORTree.iSubtree {T : ORTree V} (hT : T.IsLFORTree) :
    ORTree {u : V // T.IsIVertex u} :=
  ⟨T.graph.induce {u : V | T.IsIVertex u}, ⟨T.root, hT.isIVertex_root⟩,
    isTree_induce_of_support_subset T.isTree hT.isIVertex_root T.support_isIVertex,
    fun d ↦ let _ := T.levelOrder d; LinearOrder.lift'
      (fun x ↦ (⟨x.1.1, (dist_induce_of_support_subset T.isTree hT.isIVertex_root
        T.support_isIVertex x.1.2).symm.trans x.2⟩ : {z : V // T.graph.dist T.root z = d}))
      fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hxy))⟩

/-- Level of any `i`-vertex in `hT.iSubtree` equals its level in `T`. -/
@[simp] theorem IsLFORTree.iSubtree_level {T : ORTree V} (hT : T.IsLFORTree)
    (u : {u : V // T.IsIVertex u}) : hT.iSubtree.level u = T.level u.1 :=
  (level_eq_dist _ u).trans ((dist_induce_of_support_subset T.isTree hT.isIVertex_root
    T.support_isIVertex u.2).trans (level_eq_dist T u.1).symm)

/-- Ancestry in `hT.iSubtree` coincides with ancestry in `T`. -/
@[simp] theorem IsLFORTree.iSubtree_isAncestor_iff {T : ORTree V} (hT : T.IsLFORTree)
    {x y : {u : V // T.IsIVertex u}} : hT.iSubtree.IsAncestor x y ↔ T.IsAncestor x.1 y.1 :=
  isAncestor_induce_iff T.isTree hT.isIVertex_root T.support_isIVertex

/-- Child relation in `hT.iSubtree` coincides with the child relation in `T`. -/
@[simp] theorem IsLFORTree.iSubtree_isChild_iff {T : ORTree V} (hT : T.IsLFORTree)
    {x y : {u : V // T.IsIVertex u}} : hT.iSubtree.IsChild x y ↔ T.IsChild x.1 y.1 := by
  rw [isChild_def, IsTree.isChild_def, ← isAncestor_def, iSubtree_isAncestor_iff]; rfl

/-- For every LFOR-tree `T`, the induced `i`-subtree `hT.iSubtree` is an LFOR-`i`-tree. -/
theorem IsLFORTree.isLFORITree_iSubtree {T : ORTree V} (hT : T.IsLFORTree) :
    hT.iSubtree.IsLFORITree := by
  refine ⟨⟨hT.infinite_iVertices.to_subtype, fun h ↦ Set.Finite.of_finite_image (f := Subtype.val)
    ((hT.2 h).subset fun _ ⟨x, hx, e⟩ ↦ e ▸ by simpa [Set.mem_ofPred_eq] using hx)
    Subtype.val_injective.injOn⟩, fun u ↦ ?_⟩
  let step (x : {x : V // T.IsIVertex x}) : {x : V // T.IsIVertex x} :=
    ⟨(hT.exists_child_isIVertex x.2).choose, (hT.exists_child_isIVertex x.2).choose_spec.2⟩
  have hchild (x) : T.IsChild x.1 (step x).1 := (hT.exists_child_isIVertex x.2).choose_spec.1
  have hiter (n) : T.level (step^[n] u).1 = T.level u.1 + n ∧ T.IsAncestor u.1 (step^[n] u).1 := by
    induction n with
    | zero => exact ⟨by simp, T.isAncestor_refl u.1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [(hchild _).level_eq, ih.1, Nat.add_assoc],
        T.isAncestor_trans ih.2 (hchild _).isAncestor⟩
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ step^[n] u) (fun m n hmn ↦ by
    have := congrArg (fun x : {w : V // T.IsIVertex w} ↦ T.level x.1) hmn
    rw [(hiter m).1, (hiter n).1] at this; omega) fun n ↦
    hT.iSubtree_isAncestor_iff.mpr (hiter n).2

/-- Nonempty tree subgraph of `T.graph` all of whose vertices are `f`-vertices of `T`. -/
def IsFSubtree (H : T.graph.Subgraph) : Prop :=
  H.verts.Nonempty ∧ H.coe.IsTree ∧ ∀ u ∈ H.verts, T.IsFVertex u

/-- Definitional unfolding of `ORTree.IsFSubtree`. -/
theorem isFSubtree_def (H : T.graph.Subgraph) :
    T.IsFSubtree H ↔ H.verts.Nonempty ∧ H.coe.IsTree ∧ ∀ u ∈ H.verts, T.IsFVertex u := Iff.rfl

/-- Simp characterization of `ORTree.IsFSubtree`. -/
@[simp] theorem isFSubtree_iff {H : T.graph.Subgraph} : T.IsFSubtree H ↔
    H.verts.Nonempty ∧ H.coe.IsTree ∧ ∀ u ∈ H.verts, T.IsFVertex u := Iff.rfl

/-- Set $F(\mathbf{T})$ of maximal `f`-vertices: non-root `f`-vertices with an `i`-vertex parent. -/
def maximalFVertices : Set V := {u : V | T.IsFVertex u ∧ u ≠ T.root ∧ T.IsIVertex (T.parent u)}

/-- Definitional unfolding of `ORTree.maximalFVertices`. -/
theorem maximalFVertices_def : T.maximalFVertices =
    {u : V | T.IsFVertex u ∧ u ≠ T.root ∧ T.IsIVertex (T.parent u)} := by rfl

/-- Membership characterization for `ORTree.maximalFVertices`. -/
@[simp] theorem mem_maximalFVertices_iff {u : V} : u ∈ T.maximalFVertices ↔
    T.IsFVertex u ∧ u ≠ T.root ∧ T.IsIVertex (T.parent u) := by rfl

/-- `u ∈ T.maximalFVertices` iff `T.toORTreePoset u` is maximal among `f`-vertices. -/
theorem IsLFORTree.mem_maximalFVertices_iff_maximal {T : ORTree V} (hT : T.IsLFORTree) {u : V} :
    u ∈ T.maximalFVertices ↔
      Maximal (fun p : T.ORTreePoset ↦ T.IsFVertex p.ofORTreePoset) (T.toORTreePoset u) := by
  refine ⟨fun ⟨huF, hur, hparI⟩ ↦ ⟨huF, fun q hqF hle ↦
    ((T.isAncestor_iff_eq_or_isAncestor_parent hur).mp hle).elim
      (fun heq ↦ (congrArg T.toORTreePoset heq).le) fun hanc ↦ False.elim
        ((T.isFVertex_iff_not_isIVertex.mp hqF) (T.isIVertex_of_isAncestor hanc hparI))⟩,
    fun hmax ↦ ?_⟩
  have hur : u ≠ T.root := fun hr ↦ (T.isFVertex_iff_not_isIVertex.mp hmax.1)
    (hr ▸ hT.isIVertex_root)
  refine ⟨hmax.1, hur, by_contra fun hnotI ↦ ?_⟩; have hc := T.isChild_parent hur
  exact hc.ne (T.isAncestor_antisymm hc.isAncestor
    (hmax.2 (T.isFVertex_iff_not_isIVertex.mpr hnotI) hc.isAncestor))

/-- Every LFOR-tree has at most countably many maximal `f`-vertices. -/
theorem IsLFORTree.countable_maximalFVertices {T : ORTree V} (hT : T.IsLFORTree) :
    T.maximalFVertices.Countable := by have := hT.countable; exact Set.to_countable _

/-- Every maximal `f`-vertex has finitely many descendants in `T`. -/
theorem finite_closedDescendants_of_mem_maximalFVertices {u : V} (hu : u ∈ T.maximalFVertices) :
    (T.closedDescendants u).Finite := hu.1

/-- Induced subgraph on `T.closedDescendants u` is an `f`-subtree for `u ∈ T.maximalFVertices`. -/
theorem isFSubtree_induce_closedDescendants {u : V} (hu : u ∈ T.maximalFVertices) :
    T.IsFSubtree ((⊤ : T.graph.Subgraph).induce (T.closedDescendants u)) :=
  ⟨⟨u, T.self_mem_closedDescendants u⟩, SimpleGraph.induce_eq_coe_induce_top _ ▸
    (T.sectorTree u).isTree, fun _ hv ↦ T.isFVertex_of_isDescendant hv hu.1⟩

/-- Closed descendant sets of distinct maximal `f`-vertices are pairwise disjoint. -/
theorem pairwise_disjoint_closedDescendants_maximalFVertices :
    Pairwise (Disjoint on fun u : T.maximalFVertices ↦ T.closedDescendants u.1) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
    have haux {a b : T.maximalFVertices} (hab : a.1 ≠ b.1) (hanc : T.IsAncestor a.1 b.1) : False :=
      (T.isFVertex_iff_not_isIVertex.mp a.2.1) <| T.isIVertex_of_isAncestor
        (((T.isAncestor_iff_eq_or_isAncestor_parent b.2.2.1).mp hanc).resolve_left hab) b.2.2.2
    exact (T.isAncestor_or_isAncestor_of_isAncestor hw₁ hw₂).elim
      (haux (Subtype.coe_ne_coe.mpr hne)) (haux (Subtype.coe_ne_coe.mpr hne.symm))

private theorem exists_maximalFVertex_ancestor {T : ORTree V} (hT : T.IsLFORTree) :
    ∀ n : ℕ, ∀ {w : V}, T.level w = n → T.IsFVertex w →
      ∃ u ∈ T.maximalFVertices, w ∈ T.closedDescendants u
  | 0, w, hw0, hwF => False.elim ((T.isFVertex_iff_not_isIVertex.mp hwF)
      (T.level_eq_zero_iff.mp hw0 ▸ hT.isIVertex_root))
  | n + 1, w, hwn, hwF => by
    have hwr : w ≠ T.root := fun hr ↦ by rw [hr, T.level_root] at hwn; omega
    by_cases hpar : T.IsIVertex (T.parent w)
    · exact ⟨w, ⟨hwF, hwr, hpar⟩, T.self_mem_closedDescendants w⟩
    · have := T.level_parent_add_one hwr
      obtain ⟨u, hu, hanc⟩ := exists_maximalFVertex_ancestor hT n (by omega)
        (T.isFVertex_iff_not_isIVertex.mpr hpar)
      exact ⟨u, hu, T.isAncestor_trans hanc (T.isChild_parent hwr).isAncestor⟩

/-- `v` is an `f`-vertex iff `v ∈ T.closedDescendants u` for a unique `u ∈ T.maximalFVertices`. -/
theorem IsLFORTree.isFVertex_iff_existsUnique_maximalFVertices {T : ORTree V} (hT : T.IsLFORTree)
    (v : V) : T.IsFVertex v ↔ ∃! u : V, u ∈ T.maximalFVertices ∧ v ∈ T.closedDescendants u := by
  refine ⟨fun hv ↦ ?_, fun ⟨u, ⟨hu, huv⟩, _⟩ ↦ T.isFVertex_of_isDescendant huv hu.1⟩
  obtain ⟨u, hu, huv⟩ := exists_maximalFVertex_ancestor hT (T.level v) rfl hv
  refine ⟨u, ⟨hu, huv⟩, fun u' ⟨hu', hu'v⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp
    (T.pairwise_disjoint_closedDescendants_maximalFVertices
      (fun h ↦ hne (congrArg Subtype.val h) : (⟨u', hu'⟩ : T.maximalFVertices) ≠ ⟨u, hu⟩))
    hu'v huv⟩

private theorem isFSubtree_verts_subset {T : ORTree V} {H : T.graph.Subgraph} (hH : T.IsFSubtree H)
    {u : V} (hu : u ∈ T.maximalFVertices) {v₀ : V} (hv₀ : v₀ ∈ H.verts)
    (huv₀ : v₀ ∈ T.closedDescendants u) : H.verts ⊆ T.closedDescendants u := by
  have hwalk {a b : H.verts} (p : H.coe.Walk a b) (ha : a.1 ∈ T.closedDescendants u) :
      b.1 ∈ T.closedDescendants u := by
    induction p with
    | nil => exact ha
    | @cons _ w _ hadj _ ih =>
      exact ih <| (T.adj_iff_isChild_or_isChild.mp (H.adj_sub hadj)).elim
        (fun hc ↦ T.isAncestor_trans ha hc.isAncestor) fun hup ↦
          ((T.isAncestor_iff_eq_or_isAncestor_parent hup.ne_root).mp ha).elim
            (fun hyu ↦ False.elim ((T.isFVertex_iff_not_isIVertex.mp (hH.2.2 w.1 w.2))
              (hup.parent_eq ▸ hyu ▸ hu.2.2))) fun hanc ↦ hup.parent_eq ▸ hanc
  intro x hx; obtain ⟨p⟩ := hH.2.1.1 ⟨v₀, hv₀⟩ ⟨x, hx⟩; exact hwalk p huv₀

/-- Every `f`-subtree of an LFOR-tree `T` has a finite vertex set. -/
theorem IsLFORTree.finite_verts_of_isFSubtree {T : ORTree V} (hT : T.IsLFORTree)
    {H : T.graph.Subgraph} (hH : T.IsFSubtree H) : H.verts.Finite :=
  let ⟨v₀, hv₀⟩ := hH.1; let ⟨_, ⟨hu, huv₀⟩, _⟩ :=
    (hT.isFVertex_iff_existsUnique_maximalFVertices v₀).mp (hH.2.2 v₀ hv₀)
  hu.1.subset (isFSubtree_verts_subset hH hu hv₀ huv₀)

/-- Every `f`-subtree `H` lies in a unique maximal `f`-subtree on `T.closedDescendants u`. -/
theorem IsLFORTree.existsUnique_maximalFVertices_le_induce {T : ORTree V} (hT : T.IsLFORTree)
    {H : T.graph.Subgraph} (hH : T.IsFSubtree H) : ∃! u : V, u ∈ T.maximalFVertices ∧
      H ≤ (⊤ : T.graph.Subgraph).induce (T.closedDescendants u) :=
  let ⟨v₀, hv₀⟩ := hH.1; let ⟨u, ⟨hu, huv₀⟩, huniq⟩ :=
    (hT.isFVertex_iff_existsUnique_maximalFVertices v₀).mp (hH.2.2 v₀ hv₀)
  let hsub := isFSubtree_verts_subset hH hu hv₀ huv₀
  ⟨u, ⟨hu, hsub, fun _ _ h ↦ ⟨hsub (H.edge_vert h), hsub (H.edge_vert h.symm), H.adj_sub h⟩⟩,
    fun u' ⟨hu', hle'⟩ ↦ huniq u' ⟨hu', hle'.1 hv₀⟩⟩

/-- `{u | T.IsIVertex u}` and `⋃ u ∈ T.maximalFVertices, T.closedDescendants u` cover `Set.univ`. -/
theorem IsLFORTree.iVertices_union_closedDescendants_maximalFVertices {T : ORTree V}
    (hT : T.IsLFORTree) : {u : V | T.IsIVertex u} ∪
      (⋃ u ∈ T.maximalFVertices, T.closedDescendants u) = Set.univ := by
  ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (em (T.IsIVertex v)).imp_right fun hv ↦ let ⟨u, ⟨hu, huv⟩, _⟩ :=
    (hT.isFVertex_iff_existsUnique_maximalFVertices v).mp (T.isFVertex_iff_not_isIVertex.mpr hv)
    ⟨u, hu, huv⟩

/-- `{u | T.IsIVertex u}` is disjoint from `⋃ u ∈ T.maximalFVertices, T.closedDescendants u`. -/
theorem disjoint_iVertices_closedDescendants_maximalFVertices :
    Disjoint {u : V | T.IsIVertex u} (⋃ u ∈ T.maximalFVertices, T.closedDescendants u) :=
  Set.disjoint_left.mpr fun _ hvI hvF ↦ let ⟨_, hu, huv⟩ := Set.mem_iUnion₂.mp hvF
    (T.isFVertex_iff_not_isIVertex.mp (T.isFVertex_of_isDescendant huv hu.1)) hvI

private theorem sectorTree_mem_leaves_iff (u : V) (w : T.closedDescendants u) :
    w ∈ (T.sectorTree u).leaves ↔ w.1 ∈ T.leaves := by
  simp only [mem_leaves_iff, Set.eq_empty_iff_forall_notMem, mem_children_iff,
    sectorTree_isChild_iff]
  exact ⟨fun h c hc ↦ h ⟨c, T.isAncestor_trans w.2 hc.isAncestor⟩ hc, fun h c hc ↦ h c.1 hc⟩

/-- `T.leaves` partitions across `u ∈ T.maximalFVertices` into leaves of `T.sectorTree u`. -/
theorem IsLFORTree.leaves_eq_biUnion_maximalFVertices {T : ORTree V} (hT : T.IsLFORTree) :
    T.leaves = ⋃ u ∈ T.maximalFVertices, Subtype.val '' (T.sectorTree u).leaves := by
  ext v; simp only [Set.mem_iUnion, Set.mem_image, T.sectorTree_mem_leaves_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨_, _, _, hw, hweq⟩ ↦ hweq ▸ hw⟩
  have hvF : T.IsFVertex v := by
    rw [isFVertex_def, T.closedDescendants_eq_insert_biUnion_children v, T.mem_leaves_iff.mp hv]
    simp
  obtain ⟨u, ⟨hu, huv⟩, -⟩ := (hT.isFVertex_iff_existsUnique_maximalFVertices v).mp hvF
  exact ⟨u, hu, ⟨v, huv⟩, hv, rfl⟩

/-- Leaf sets of the maximal `f`-subtrees `T.sectorTree u` are pairwise disjoint. -/
theorem pairwise_disjoint_sectorTree_leaves_maximalFVertices : Pairwise
    (Disjoint on fun u : T.maximalFVertices ↦ Subtype.val '' (T.sectorTree u.1).leaves) :=
  fun _ _ hne ↦ Disjoint.mono (by rintro _ ⟨w, -, rfl⟩; exact w.2)
    (by rintro _ ⟨w, -, rfl⟩; exact w.2)
    (T.pairwise_disjoint_closedDescendants_maximalFVertices hne)

/-- Extended cardinality of `Σ u : T.maximalFVertices, Fin (T.sectorTree u.1).leafCount`. -/
theorem IsLFORTree.encard_sigma_maximalFVertices_leafCount {T : ORTree V} (hT : T.IsLFORTree) :
    (Set.univ : Set (Σ u : T.maximalFVertices, Fin (T.sectorTree u.1).leafCount)).encard =
      T.leaves.encard := by
  classical
  have : ∀ u : T.maximalFVertices, Finite (T.closedDescendants u.1) := fun u ↦ u.2.1.to_subtype
  let _ (u : T.maximalFVertices) : Fintype (T.sectorTree u.1).leaves := Fintype.ofFinite _
  let eL (u : T.maximalFVertices) : Fin (T.sectorTree u.1).leafCount ≃ (T.sectorTree u.1).leaves :=
    (Fintype.equivFinOfCardEq (by rw [leafCount_def, Nat.card_eq_fintype_card])).symm
  let f (p : Σ u : T.maximalFVertices, Fin (T.sectorTree u.1).leafCount) : V := (eL p.1 p.2).1.1
  have hf : Function.Injective f := fun ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ heq ↦ by
    have hu : u₁ = u₂ := by_contra fun hne ↦ Set.disjoint_left.mp
      (T.pairwise_disjoint_closedDescendants_maximalFVertices hne) (eL u₁ j₁).1.2
      (by rw [show (eL u₁ j₁).1.1 = (eL u₂ j₂).1.1 from heq]; exact (eL u₂ j₂).1.2)
    subst hu; exact congrArg (Sigma.mk u₁) ((eL u₁).injective (Subtype.ext (Subtype.ext heq)))
  rw [← hf.encard_image, show f '' Set.univ = T.leaves by
    rw [hT.leaves_eq_biUnion_maximalFVertices]; ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_iUnion, Sigma.exists, f]
    exact ⟨fun ⟨u, j, hv⟩ ↦ ⟨u.1, u.2, (eL u j).1, (eL u j).2, hv⟩, fun ⟨u, hu, w, hw, hv⟩ ↦
      ⟨⟨u, hu⟩, (eL ⟨u, hu⟩).symm ⟨w, hw⟩, by simpa only [Equiv.apply_symm_apply] using hv⟩⟩]

private noncomputable def iSubtreePosetEmb {T : ORTree V} (hT : T.IsLFORTree) :
    hT.iSubtree.ORTreePoset ↪o T.ORTreePoset := OrderEmbedding.ofMapLEIff
  (fun q ↦ T.toORTreePoset q.ofORTreePoset.1) fun {_ _} ↦ hT.iSubtree_isAncestor_iff.symm

private noncomputable def sectorPosetEmb (u : V) :
    (T.sectorTree u).ORTreePoset ↪o T.ORTreePoset := OrderEmbedding.ofMapLEIff
  (fun q ↦ T.toORTreePoset q.ofORTreePoset.1) fun {_ _} ↦ (T.sectorTree_isAncestor_iff u).symm

/-- Minimal decomposition of `T.ORTreePoset` into infinite and finite chains. -/
theorem IsLFORTree.exists_chain_decomp {T : ORTree V} (hT : T.IsLFORTree) :
    ∃ (C_inf : {i : ℕ // (i : ℕ∞) < hT.iSubtree.width} → Set T.ORTreePoset)
      (C_fin : (Σ u : T.maximalFVertices, Fin (T.sectorTree u.1).leafCount) → Set T.ORTreePoset),
      (∀ i, T.IsInfiniteDescendingChain (C_inf i)) ∧
      (∀ b, IsChain (· ≤ ·) (C_fin b) ∧ (C_fin b).Finite) ∧
      Pairwise (Disjoint on Sum.elim C_inf C_fin) ∧
      (⋃ i, C_inf i) = {p : T.ORTreePoset | T.IsIVertex p.ofORTreePoset} ∧
      (⋃ b, C_fin b) = {p : T.ORTreePoset | T.IsFVertex p.ofORTreePoset} ∧
      (⋃ x, Sum.elim C_inf C_fin x) = Set.univ := by
  classical
  obtain ⟨C₀, hC₀_inf, hC₀_disj, hC₀_cov⟩ :=
    hT.isLFORITree_iSubtree.exists_infiniteDescendingChain_decomp_width
  let embI := iSubtreePosetEmb hT; let C_inf i := embI '' C₀ i
  have : ∀ u : T.maximalFVertices, Finite (T.closedDescendants u.1) := fun u ↦ u.2.1.to_subtype
  let D (u : T.maximalFVertices) := ((T.sectorTree u.1).exists_chain_cover_leafCount).choose
  have hD (u : T.maximalFVertices) := ((T.sectorTree u.1).exists_chain_cover_leafCount).choose_spec
  let C_fin (b : Σ u : T.maximalFVertices, Fin (T.sectorTree u.1).leafCount) :=
    T.sectorPosetEmb b.1.1 '' D b.1 b.2
  have hcovI : (⋃ i, C_inf i) = {p : T.ORTreePoset | T.IsIVertex p.ofORTreePoset} := by
    rw [← Set.image_iUnion, hC₀_cov, Set.image_univ]; ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq]; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.ofORTreePoset.2,
      fun hp ↦ ⟨hT.iSubtree.toORTreePoset ⟨p.ofORTreePoset, hp⟩, T.toORTreePoset_ofORTreePoset p⟩⟩
  have hcovF : (⋃ b, C_fin b) = {p : T.ORTreePoset | T.IsFVertex p.ofORTreePoset} := by
    ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Sigma.exists, C_fin, Set.mem_image]
    refine ⟨fun ⟨u, _, q, _, hq⟩ ↦ hq ▸ T.isFVertex_of_isDescendant q.ofORTreePoset.2 u.2.1,
      fun hpF ↦ ?_⟩
    obtain ⟨u, ⟨hu, hup⟩, -⟩ := (hT.isFVertex_iff_existsUnique_maximalFVertices _).mp hpF
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((hD ⟨u, hu⟩).2.2 ▸
      Set.mem_univ ((T.sectorTree u).toORTreePoset ⟨p.ofORTreePoset, hup⟩))
    exact ⟨⟨u, hu⟩, j, _, hj, T.toORTreePoset_ofORTreePoset p⟩
  refine ⟨C_inf, C_fin, fun i ↦ let ⟨e₀⟩ := hC₀_inf i; ⟨e₀.trans ⟨Equiv.ofBijective
      (fun x : C₀ i ↦ (⟨embI x.1, x.1, x.2, rfl⟩ : C_inf i))
      ⟨fun _ _ h ↦ Subtype.ext (embI.injective (congrArg Subtype.val h)),
        fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩, embI.map_rel_iff⟩⟩,
    fun ⟨u, j⟩ ↦ ⟨(T.sectorPosetEmb u.1).monotone.isChain_image ((hD u).1 j),
      (Set.toFinite (D u j)).image _⟩, fun x y hxy ↦ ?_, hcovI, hcovF, ?_⟩
  · have hIF (i) (b) : Disjoint (C_inf i) (C_fin b) := Disjoint.mono (Set.subset_iUnion C_inf i)
      (Set.subset_iUnion C_fin b) (by rw [hcovI, hcovF, Set.disjoint_left]; exact fun _ hI hF ↦
        (T.isFVertex_iff_not_isIVertex.mp hF) hI)
    rcases x with i₁ | ⟨u₁, j₁⟩ <;> rcases y with i₂ | ⟨u₂, j₂⟩ <;>
      simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · exact Disjoint.image (hC₀_disj fun h ↦ hxy (congrArg Sum.inl h))
        embI.injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    · exact hIF i₁ ⟨u₂, j₂⟩
    · exact (hIF i₂ ⟨u₁, j₁⟩).symm
    · by_cases hu : u₁ = u₂
      · subst hu; exact Disjoint.image ((hD u₁).2.1 fun h ↦ hxy (by subst h; rfl))
          (T.sectorPosetEmb u₁.1).injective.injOn (Set.subset_univ _) (Set.subset_univ _)
      · exact Set.disjoint_left.mpr fun _ ⟨q₁, _, h₁⟩ ⟨q₂, _, h₂⟩ ↦ Set.disjoint_left.mp
          (T.pairwise_disjoint_closedDescendants_maximalFVertices hu) q₁.ofORTreePoset.2
          ((T.toORTreePoset.injective (h₂.trans h₁.symm)) ▸ q₂.ofORTreePoset.2)
  · rw [Set.iUnion_sum]; simp only [Sum.elim_inl, Sum.elim_inr]; rw [hcovI, hcovF]; ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (em (T.IsIVertex p.ofORTreePoset)).imp_right T.isFVertex_iff_not_isIVertex.mpr

private theorem encard_antichain_le_of_subset_iUnion_chain {P γ : Type*} [Preorder P] {A : Set P}
    (hA : IsAntichain (· ≤ ·) A) {C : γ → Set P} (hC : ∀ i, IsChain (· ≤ ·) (C i))
    (hsub : A ⊆ ⋃ i, C i) : A.encard ≤ (Set.univ : Set γ).encard := by
  have hex (x : A) : ∃ i, x.1 ∈ C i := Set.mem_iUnion.mp (hsub x.2)
  rw [← Subtype.coe_image_univ (s := A), Subtype.val_injective.encard_image]
  refine Set.encard_le_encard_of_injOn (f := fun x : A ↦ (hex x).choose) (fun _ _ ↦ Set.mem_univ _)
    fun x₁ _ x₂ _ h ↦ Subtype.ext <| by_contra fun hne ↦ ?_
  have hx₂ : x₂.1 ∈ C (hex x₁).choose := (congrArg C h) ▸ (hex x₂).choose_spec
  exact (hC _ (hex x₁).choose_spec hx₂ hne).elim (hA x₁.2 x₂.2 hne) (hA x₂.2 x₁.2 (Ne.symm hne))

/-- Lower bound `T.leaves.encard ≤ (Set.univ : Set β).encard` in any mixed chain cover. -/
theorem leaves_encard_le_of_chain_decomp {α β : Type*} {C_inf : α → Set T.ORTreePoset}
    {C_fin : β → Set T.ORTreePoset} (hinf : ∀ a, T.IsInfiniteDescendingChain (C_inf a))
    (hfin : ∀ b, IsChain (· ≤ ·) (C_fin b)) (hcov : (⋃ a, C_inf a) ∪ (⋃ b, C_fin b) = Set.univ) :
    T.leaves.encard ≤ (Set.univ : Set β).encard := by
  rw [← T.toORTreePoset.injective.encard_image]
  refine encard_antichain_le_of_subset_iUnion_chain T.isAntichain_leaves hfin ?_
  rintro _ ⟨l, hl, rfl⟩; refine (hcov ▸ Set.mem_univ (T.toORTreePoset l)).resolve_left fun h1 ↦ ?_
  obtain ⟨a, hmem⟩ := Set.mem_iUnion.mp h1; obtain ⟨e⟩ := hinf a
  let n : ℕ := OrderDual.ofDual (e.symm ⟨T.toORTreePoset l, hmem⟩)
  have hlt : (e (OrderDual.toDual (n + 1))).1 < (e (OrderDual.toDual n)).1 :=
    e.strictMono (Nat.lt_succ_self n)
  rw [show (e (OrderDual.toDual n)).1 = T.toORTreePoset l from congrArg Subtype.val
    (e.apply_symm_apply _), ← T.toORTreePoset_ofORTreePoset (e _).1, T.toORTreePoset_lt_iff] at hlt
  obtain ⟨c, ⟨hc, -⟩, -⟩ :=
    T.mem_strictDescendants_iff_existsUnique_child.mp (T.mem_strictDescendants_iff.mpr hlt)
  exact Set.eq_empty_iff_forall_notMem.mp hl c hc

/-- Lower bound `hT.iSubtree.width ≤ (Set.univ : Set α).encard` in any mixed chain cover. -/
theorem IsLFORTree.iSubtree_width_le_of_chain_decomp {T : ORTree V} (hT : T.IsLFORTree)
    {α β : Type*} {C_inf : α → Set T.ORTreePoset} {C_fin : β → Set T.ORTreePoset}
    (hinf : ∀ a, T.IsInfiniteDescendingChain (C_inf a))
    (hfin : ∀ b, IsChain (· ≤ ·) (C_fin b) ∧ (C_fin b).Finite)
    (hcov : (⋃ a, C_inf a) ∪ (⋃ b, C_fin b) = Set.univ)
    (hside : (∀ b, ∀ p ∈ C_fin b, T.IsFVertex p.ofORTreePoset) ∨ Finite β) :
    hT.iSubtree.width ≤ (Set.univ : Set α).encard := by
  let embI := iSubtreePosetEmb hT; have hTi := hT.isLFORITree_iSubtree
  rcases hside with hf_only | hβ_fin
  · exact hT.iSubtree.width_le_encard_of_chain_cover (C := fun a ↦ embI ⁻¹' C_inf a)
      (fun a _ hx _ hy hne ↦ ((hinf a).isChain hx hy (embI.injective.ne hne)).imp
        embI.map_rel_iff.mp embI.map_rel_iff.mp)
      (Set.eq_univ_iff_forall.mpr fun q ↦ (hcov ▸ Set.mem_univ (embI q)).elim
        (fun h1 ↦ let ⟨a, ha⟩ := Set.mem_iUnion.mp h1; Set.mem_iUnion.mpr ⟨a, ha⟩) fun h2 ↦
        let ⟨b, hb⟩ := Set.mem_iUnion.mp h2
        False.elim ((T.isFVertex_iff_not_isIVertex.mp (hf_only b (embI q) hb)) q.ofORTreePoset.2))
  · classical
    have hS_fin : (⋃ b : β, C_fin b).Finite := Set.finite_iUnion fun b ↦ (hfin b).2
    let H₀ : ℕ := (hS_fin.toFinset.sup fun p ↦ T.level p.ofORTreePoset) + 1
    rw [hTi.width_eq_asympLeafCount, asympLeafCount_def]; refine iSup_le fun h ↦ ?_
    let h' : ℕ := max h H₀
    refine (Nat.cast_le.mpr (hTi.monotone_trunc_leafCount (le_max_left h H₀))).trans ?_
    change ((hT.iSubtree.trunc h').leafCount : ℕ∞) ≤ _
    rw [hTi.trunc_leafCount_eq h', Nat.card_coe_set_eq, (hTi.1.finite_levelSet h').cast_ncard_eq,
      ← Subtype.val_injective.encard_image, ← T.toORTreePoset.injective.encard_image]
    refine encard_antichain_le_of_subset_iUnion_chain ((T.isAntichain_levelSet h').subset <|
      Set.image_mono <| by rintro _ ⟨x, hx, rfl⟩; simpa [hT.iSubtree_level] using hx)
      (fun a ↦ (hinf a).isChain) fun p hp ↦ ?_
    rcases hp with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (hcov ▸ Set.mem_univ (T.toORTreePoset x.1)).resolve_right fun h2 ↦ absurd
      (le_max_right h H₀) (not_le_of_gt (Nat.lt_succ_of_le <| by
        have := Finset.le_sup (f := fun p : T.ORTreePoset ↦ T.level p.ofORTreePoset)
          (hS_fin.mem_toFinset.mpr h2)
        rwa [T.ofORTreePoset_toORTreePoset,
          show T.level x.1 = h' from by simpa [hT.iSubtree_level] using hx] at this))

private theorem encard_lt_enat : ∀ w : ℕ∞, ENat.card {i : ℕ // (i : ℕ∞) < w} = w
  | ⊤ => (ENat.card_congr ⟨Subtype.val, fun n ↦ ⟨n, ENat.natCast_lt_top n⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩).trans ENat.card_eq_top_of_infinite
  | (n : ℕ) => by
    let e : {i : ℕ // (i : ℕ∞) < (n : ℕ∞)} ≃ Fin n := ⟨fun i ↦ ⟨i.1, Nat.cast_lt.mp i.2⟩,
      fun j ↦ ⟨j.1, Nat.cast_lt.mpr j.2⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩
    let _ := Fintype.ofEquiv _ e.symm; rw [← Set.encard_univ, ← Finset.coe_univ,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]

private theorem exists_antichain_add {T : ORTree V} (hT : T.IsLFORTree)
    (hwI : hT.iSubtree.width ≠ ⊤) (hl : T.leaves.encard ≠ ⊤) :
    ∃ h₂ : ℕ, let S_i : Set V := Subtype.val '' hT.iSubtree.levelSet h₂
      (∀ u ∈ S_i, T.IsIVertex u) ∧ Disjoint S_i T.leaves ∧ S_i.encard = hT.iSubtree.width ∧
        IsAntichain (· ≤ ·) (T.toORTreePoset '' (S_i ∪ T.leaves)) ∧
        (T.toORTreePoset '' (S_i ∪ T.leaves)).encard = hT.iSubtree.width + T.leaves.encard := by
  classical
  have hTi := hT.isLFORITree_iSubtree; have hl_fin : T.leaves.Finite := Set.encard_ne_top_iff.mp hl
  let h₁ : ℕ := (hl_fin.toFinset.sup T.level) + 1
  have hl_lt {v : V} (hv : v ∈ T.leaves) : T.level v < h₁ :=
    Nat.lt_succ_of_le (Finset.le_sup (hl_fin.mem_toFinset.mpr hv))
  obtain ⟨N, hN⟩ := (hTi.asympLeafCount_eq_coe_iff hT.iSubtree.width.toNat).mp
    (hTi.width_eq_asympLeafCount.symm.trans (ENat.natCast_toNat hwI).symm)
  let h₂ : ℕ := max (h₁ + 1) N; let S_i : Set V := Subtype.val '' hT.iSubtree.levelSet h₂
  have hSi_lev {u : V} (hu : u ∈ S_i) : T.level u = h₂ := by
    obtain ⟨x, hx, rfl⟩ := hu; simpa only [mem_levelSet_iff, hT.iSubtree_level] using hx
  have hh₁_lt : h₁ < h₂ := Nat.lt_of_lt_of_le (Nat.lt_succ_self h₁) (le_max_left _ _)
  have hdisj : Disjoint S_i T.leaves := Set.disjoint_left.mpr fun _ hvSi hvL ↦ by
    have := hSi_lev hvSi; have := hl_lt hvL; omega
  have hSi_c : S_i.encard = hT.iSubtree.width := by
    rw [Subtype.val_injective.encard_image, ← (hTi.1.finite_levelSet h₂).cast_ncard_eq,
      ← Nat.card_coe_set_eq, ← hTi.trunc_leafCount_eq h₂, hN h₂ (le_max_right _ _),
      ENat.natCast_toNat hwI]
  refine ⟨h₂, by rintro _ ⟨x, -, rfl⟩; exact x.2, hdisj, hSi_c, ?_, by
    rw [T.toORTreePoset.injective.encard_image, Set.encard_union_eq hdisj, hSi_c]⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne (hle : T.IsAncestor y x)
  have hxy_ne : y ≠ x := fun h ↦ hne (congrArg T.toORTreePoset h.symm)
  have hlev_lt := T.level_lt_of_isAncestor_ne hle hxy_ne
  rcases hy with hySi | hyL
  · rcases hx with hxSi | hxL
    · rw [hSi_lev hySi, hSi_lev hxSi] at hlev_lt; exact lt_irrefl h₂ hlev_lt
    · have := hSi_lev hySi; have := hl_lt hxL; omega
  · obtain ⟨c, ⟨hc, -⟩, -⟩ := T.mem_strictDescendants_iff_existsUnique_child.mp
      (T.mem_strictDescendants_iff.mpr ⟨hle, hxy_ne.symm⟩)
    exact Set.eq_empty_iff_forall_notMem.mp hyL c hc

/-- Exact poset width decomposition: `T.width = hT.iSubtree.width + T.leaves.encard`. -/
theorem IsLFORTree.width_eq_iSubtree_width_add_leaves_encard {T : ORTree V} (hT : T.IsLFORTree) :
    T.width = hT.iSubtree.width + T.leaves.encard := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C_inf, C_fin, hC_inf, hC_fin, _, _, _, hcov⟩ := hT.exists_chain_decomp
    refine (T.width_le_encard_of_chain_cover
      (fun x ↦ Sum.recOn x (fun i ↦ (hC_inf i).isChain) fun b ↦ (hC_fin b).1) hcov).trans_eq ?_
    rw [Set.encard_univ, ENat.card_sum, encard_lt_enat, ← Set.encard_univ,
      hT.encard_sigma_maximalFVertices_leafCount]
  · by_cases hwI : hT.iSubtree.width = ⊤
    · rw [hwI, top_add]; refine hwI ▸ posetWidth_le_iff.mpr fun A ↦
        (iSubtreePosetEmb hT).injective.encard_image A.1 ▸
          encard_le_posetWidth (A.isAntichain.image_embedding (iSubtreePosetEmb hT))
    · by_cases hl : T.leaves.encard = ⊤; · rw [hl, add_top]; exact hl ▸ T.encard_leaves_le_width
      · obtain ⟨_, _, _, _, hanti, henc⟩ := exists_antichain_add hT hwI hl
        exact henc ▸ encard_le_posetWidth hanti

/-- Explicit width-attaining antichain `S_i ∪ T.leaves` when `T.width ≠ ⊤`. -/
theorem IsLFORTree.exists_antichain_iSubtree_levelSet_union_leaves {T : ORTree V}
    (hT : T.IsLFORTree) (hw : T.width ≠ ⊤) :
    ∃ h₂ : ℕ, let S_i : Set V := Subtype.val '' hT.iSubtree.levelSet h₂
      (∀ u ∈ S_i, T.IsIVertex u) ∧ Disjoint S_i T.leaves ∧ S_i.encard = hT.iSubtree.width ∧
        IsAntichain (· ≤ ·) (T.toORTreePoset '' (S_i ∪ T.leaves)) ∧
        (T.toORTreePoset '' (S_i ∪ T.leaves)).encard = T.width := by
  have hw_eq := hT.width_eq_iSubtree_width_add_leaves_encard
  obtain ⟨h₂, hI, hdisj, hSi_card, hanti, hcard⟩ := exists_antichain_add hT
    (fun h ↦ hw (by rw [hw_eq, h, top_add])) (fun h ↦ hw (by rw [hw_eq, h, add_top]))
  exact ⟨h₂, hI, hdisj, hSi_card, hanti, hcard.trans hw_eq.symm⟩

/-- An OR-tree `T` is thin if `T` is an LFOR-tree whose `i`-subtree has finite width. -/
def IsThin : Prop := ∃ hT : T.IsLFORTree, hT.iSubtree.width ≠ ⊤

/-- Definitional unfolding of `ORTree.IsThin`. -/
theorem isThin_def : T.IsThin ↔ ∃ hT : T.IsLFORTree, hT.iSubtree.width ≠ ⊤ := Iff.rfl

/-- Simp characterization of `ORTree.IsThin`. -/
@[simp] theorem isThin_iff : T.IsThin ↔ ∃ hT : T.IsLFORTree, hT.iSubtree.width ≠ ⊤ := Iff.rfl

/-- An OR-tree `T` is fat if `T` is an LFOR-tree whose `i`-subtree has infinite width. -/
def IsFat : Prop := ∃ hT : T.IsLFORTree, hT.iSubtree.width = ⊤

/-- Definitional unfolding of `ORTree.IsFat`. -/
theorem isFat_def : T.IsFat ↔ ∃ hT : T.IsLFORTree, hT.iSubtree.width = ⊤ := Iff.rfl

/-- Simp characterization of `ORTree.IsFat`. -/
@[simp] theorem isFat_iff : T.IsFat ↔ ∃ hT : T.IsLFORTree, hT.iSubtree.width = ⊤ := Iff.rfl

/-- On an LFOR-tree `T`, `T.IsThin` holds iff `¬ T.IsFat`. -/
theorem IsLFORTree.isThin_iff_not_isFat {T : ORTree V} (hT : T.IsLFORTree) :
    T.IsThin ↔ ¬ T.IsFat := by
  simp only [isThin_iff, isFat_iff, not_exists]; exact ⟨fun ⟨_, hw⟩ _ h ↦ hw h, fun h ↦ ⟨hT, h hT⟩⟩

/-- `(hT.iSubtree.trunc h).subtreeCount ≤ (T.trunc h).subtreeCount` for every `h : ℕ`. -/
theorem IsLFORTree.iSubtree_trunc_subtreeCount_le {T : ORTree V} (hT : T.IsLFORTree) (h : ℕ) :
    (hT.iSubtree.trunc h).subtreeCount ≤ (T.trunc h).subtreeCount := by
  have : Finite {v : V // T.level v ≤ h} := hT.finite_level_le h
  let ι : {x : {u : V // T.IsIVertex u} // hT.iSubtree.level x ≤ h} → {v : V // T.level v ≤ h} :=
    fun x ↦ ⟨x.1.1, by simpa only [hT.iSubtree_level] using x.2⟩
  have hι : Function.Injective ι := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : {v : V // T.level v ≤ h} ↦ z.1) hxy))
  let φ : (hT.iSubtree.trunc h).rootedSubtrees → (T.trunc h).rootedSubtrees := fun H ↦
    let U := (hT.iSubtree.trunc h).rootedSubtreesEquiv H
    (T.trunc h).rootedSubtreesEquiv.symm ⟨ι '' U.1, ⟨(hT.iSubtree.trunc h).root, U.2.1, rfl⟩, by
      rintro _ ⟨x, hxU, rfl⟩ w hw_anc; have hw' := (T.trunc_isAncestor_iff h).mp hw_anc
      refine ⟨⟨⟨w.1, T.isIVertex_of_isAncestor hw' x.1.2⟩, by simp [w.2]⟩, U.2.2 hxU ?_, rfl⟩
      rwa [hT.iSubtree.trunc_isAncestor_iff h, hT.iSubtree_isAncestor_iff]⟩
  exact Nat.card_le_card_of_injective φ fun H₁ H₂ heq ↦
    (hT.iSubtree.trunc h).rootedSubtreesEquiv.injective <| Subtype.ext <| Set.image_injective.mpr
      hι (congrArg Subtype.val ((T.trunc h).rootedSubtreesEquiv.symm.injective heq))

/-- If `T` is fat, `(T.trunc h).subtreeCount` is not eventually bounded above by any polynomial. -/
theorem IsFat.not_eventually_subtreeCount_le_polynomial {T : ORTree V} (hfat : T.IsFat)
    (P : Polynomial ℝ) :
    ¬ (∀ᶠ h : ℕ in Filter.atTop, ((T.trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ)) := fun hev ↦
  let ⟨hT, hw⟩ := hfat
  hT.isLFORITree_iSubtree.not_eventually_subtreeCount_le_polynomial_of_width_eq_top hw P
    (hev.mono fun h hh ↦ (Nat.cast_le.mpr (hT.iSubtree_trunc_subtreeCount_le h)).trans hh)
end ORTree

/-! ### Infinite `2`-Caterpillar Antichains and Exponential Subtree Growth -/

private noncomputable abbrev twoCat (hk : 2 ≤ 2) := infiniteKCaterpillarORTree 2 hk
private abbrev twoSpine (hk : 2 ≤ 2) := caterpillarSpine 2 hk

private theorem catShift_spine (hk : 2 ≤ 2) : ∀ ℓ : ℕ,
    (match twoSpine hk ℓ with
      | .inl () => .inr (0, 0) | .inr (n, j) => .inr (n + 1, j)) = twoSpine hk (ℓ + 1)
  | 0 => rfl | _ + 1 => rfl

private theorem isAncestor_catSpine_of_le (hk : 2 ≤ 2) {ℓ m : ℕ} (h : ℓ ≤ m) :
    (twoCat hk).IsAncestor (twoSpine hk ℓ) (twoSpine hk m) :=
  Nat.le_induction ((twoCat hk).isAncestor_refl _) (fun k _ ih ↦ (twoCat hk).isAncestor_trans ih
    ((isChild_infiniteKCaterpillarORTree_iff 2 hk).mpr ⟨by cases k <;> simp [twoSpine],
      rfl⟩).isAncestor) m h

private theorem isAncestor_catSpine_of_level_gt (hk : 2 ≤ 2) {ℓ : ℕ} {v : Unit ⊕ (ℕ × Fin 2)}
    (hv : ℓ < (twoCat hk).level v) : (twoCat hk).IsAncestor (twoSpine hk ℓ) v := by
  rcases v with ⟨⟩ | ⟨n, j⟩
  · rw [level_infiniteKCaterpillarORTree] at hv; exact False.elim (Nat.not_lt_zero ℓ hv)
  · exact (twoCat hk).isAncestor_trans (isAncestor_catSpine_of_le hk (by simpa using hv))
      ((isChild_infiniteKCaterpillarORTree_iff 2 hk).mpr ⟨by simp, rfl⟩).isAncestor

private theorem isIVertex_twoCat_iff (hk : 2 ≤ 2) (u : Unit ⊕ (ℕ × Fin 2)) :
    (twoCat hk).IsIVertex u ↔ u ∈ Set.range (twoSpine hk) := by
  refine ⟨fun huI ↦ by_contra fun hnot ↦ huI ?_, fun ⟨ℓ, hℓ⟩ ↦ hℓ ▸ ?_⟩
  · have hleaf := mem_leaves_of_mem_levelSet_ne_caterpillarSpine 2 hk rfl
      fun heq ↦ hnot ⟨(twoCat hk).level u, heq.symm⟩
    rw [(twoCat hk).closedDescendants_eq_insert_biUnion_children u,
      (twoCat hk).mem_leaves_iff.mp hleaf]; simp
  · exact Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ twoSpine hk (ℓ + m))
      (fun _ _ h ↦ Nat.add_left_cancel (caterpillarSpine_injective 2 hk h))
      fun m ↦ isAncestor_catSpine_of_le hk (Nat.le_add_right ℓ m)

/-- The induced `i`-subtree of `infiniteKCaterpillarORTree 2 _` has poset width `1`. -/
theorem iSubtree_width_infiniteTwoCaterpillar (hk : 2 ≤ 2 := by decide) :
    (isLFORTree_infiniteKCaterpillarORTree 2 hk).iSubtree.width = 1 := by
  let hT := isLFORTree_infiniteKCaterpillarORTree 2 hk; have hTi := hT.isLFORITree_iSubtree
  rw [hTi.width_eq_asympLeafCount]; change hT.iSubtree.asympLeafCount = ((1 : ℕ) : ℕ∞)
  rw [hTi.asympLeafCount_eq_coe_iff 1]; refine ⟨0, fun h _ ↦ ?_⟩; rw [hTi.trunc_leafCount_eq h]
  let _ : Unique (hT.iSubtree.levelSet h) :=
    ⟨⟨⟨twoSpine hk h, (isIVertex_twoCat_iff hk _).mpr ⟨h, rfl⟩⟩, by simp⟩,
      fun ⟨⟨u, huI⟩, hu_lev⟩ ↦ Subtype.ext <| Subtype.ext <| by
        obtain ⟨ℓ, rfl⟩ := (isIVertex_twoCat_iff hk u).mp huI
        have hℓ : ℓ = h := by simpa using hu_lev
        subst hℓ; rfl⟩
  exact Nat.card_unique

/-- The infinite `2`-caterpillar has infinitely many leaves (`leaves.encard = ⊤`). -/
theorem leaves_encard_infiniteTwoCaterpillar (hk : 2 ≤ 2 := by decide) :
    (infiniteKCaterpillarORTree 2 hk).leaves.encard = ⊤ :=
  (Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (.inr (n, 1) : Unit ⊕ (ℕ × Fin 2)))
    (fun _ _ h ↦ by simpa using h) fun n ↦ mem_leaves_of_mem_levelSet_ne_caterpillarSpine 2 hk
      (ℓ := n + 1) (by simp) (by simp)).encard_eq

/-- The infinite `2`-caterpillar has infinite poset width (`width = ⊤`). -/
theorem width_infiniteTwoCaterpillar (hk : 2 ≤ 2 := by decide) :
    (infiniteKCaterpillarORTree 2 hk).width = ⊤ := by
  rw [(isLFORTree_infiniteKCaterpillarORTree 2 hk).width_eq_iSubtree_width_add_leaves_encard,
    leaves_encard_infiniteTwoCaterpillar hk, add_top]

/-- No infinite antichain in `infiniteKCaterpillarORTree 2 _` contains any `i`-vertex. -/
theorem notMem_infinite_antichain_of_isIVertex_infiniteTwoCaterpillar (hk : 2 ≤ 2 := by decide)
    {A : Set (infiniteKCaterpillarORTree 2 hk).ORTreePoset} (hanti : IsAntichain (· ≤ ·) A)
    (hinf : A.Infinite) {u : Unit ⊕ (ℕ × Fin 2)}
    (hu : (infiniteKCaterpillarORTree 2 hk).IsIVertex u) :
    (infiniteKCaterpillarORTree 2 hk).toORTreePoset u ∉ A := by
  intro huA; obtain ⟨ℓ, rfl⟩ := (isIVertex_twoCat_iff hk u).mp hu
  refine hinf ((((isLFORTree_infiniteKCaterpillarORTree 2 hk).2 ℓ).image
    (twoCat hk).toORTreePoset).subset fun q hqA ↦ ⟨q.ofORTreePoset, by_contra fun hgt ↦ ?_,
      (twoCat hk).toORTreePoset_ofORTreePoset q⟩)
  have hne : q ≠ (twoCat hk).toORTreePoset (twoSpine hk ℓ) := fun heq ↦ by
    rw [heq, (twoCat hk).ofORTreePoset_toORTreePoset] at hgt; exact hgt (by simp)
  exact hanti hqA huA hne (isAncestor_catSpine_of_level_gt hk (Nat.lt_of_not_ge hgt))

/-- The infinite `2`-caterpillar is a thin LFOR-tree. -/
theorem isThin_infiniteTwoCaterpillar (hk : 2 ≤ 2 := by decide) :
    (infiniteKCaterpillarORTree 2 hk).IsThin := ⟨isLFORTree_infiniteKCaterpillarORTree 2 hk, by
  rw [iSubtree_width_infiniteTwoCaterpillar hk]; exact ENat.one_ne_top⟩

private def catShift : Unit ⊕ (ℕ × Fin 2) → Unit ⊕ (ℕ × Fin 2)
  | .inl () => .inr (0, 0) | .inr (n, j) => .inr (n + 1, j)

private noncomputable def catRootSpineGraphIso (hk : 2 ≤ 2) :
    (twoCat hk).graph ≃g ((twoCat hk).sectorTree (twoSpine hk 1)).graph := by
  let c₀ := twoSpine hk 1
  let e : Unit ⊕ (ℕ × Fin 2) ≃ (twoCat hk).closedDescendants c₀ :=
    ⟨fun v ↦ ⟨catShift v, match v with
        | .inl () => (twoCat hk).self_mem_closedDescendants c₀
        | .inr _ => isAncestor_catSpine_of_level_gt hk (by simp [catShift])⟩,
      fun w ↦ match w.1 with | .inl () | .inr (0, _) => .inl () | .inr (n + 1, j) => .inr (n, j),
      by rintro (⟨⟩ | ⟨n, j⟩) <;> rfl, fun ⟨w, hw⟩ ↦ by
        rcases w with ⟨⟩ | ⟨_ | n, j⟩
        · exact ((twoCat hk).notMem_closedDescendants_of_isChild
            ((isChild_infiniteKCaterpillarORTree_iff 2 hk).mpr ⟨by simp [c₀], rfl⟩) hw).elim
        · fin_cases j; · rfl
          · have := (twoCat hk).level_lt_of_isAncestor_ne hw (by simp [c₀])
            simp [c₀] at this
        · rfl⟩
  have hinj : Function.Injective catShift := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hstep {a b : Unit ⊕ (ℕ × Fin 2)} :
      (catShift b ≠ .inl () ∧ catShift a = caterpillarParent 2 hk (catShift b)) ↔
        b ≠ .inl () ∧ a = caterpillarParent 2 hk b := by
    rcases b with ⟨⟩ | ⟨n, j⟩
    · refine ⟨fun ⟨_, ha⟩ ↦ ?_, fun ⟨hb, _⟩ ↦ (hb rfl).elim⟩
      rcases a with ⟨⟩ | ⟨m, i⟩ <;> simp [catShift] at ha
    · simp only [catShift, caterpillarParent_inr, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, ← catShift_spine hk n]; exact hinj.eq_iff
  exact ⟨e, fun {u v} ↦ or_congr hstep hstep⟩

/-- Truncation subtree recursion on the `2`-caterpillar: `s(T_{h + 1}) = 2 * (1 + s(T_h))`. -/
theorem trunc_succ_infiniteTwoCaterpillar_subtreeCount (hk : 2 ≤ 2 := by decide) (h : ℕ) :
    ((infiniteKCaterpillarORTree 2 hk).trunc (h + 1)).subtreeCount =
      2 * (1 + ((infiniteKCaterpillarORTree 2 hk).trunc h).subtreeCount) := by
  classical
  let _ := (isLFORTree_infiniteKCaterpillarORTree 2 hk).locallyFinite
  rw [(twoCat hk).trunc_succ_subtreeCount_eq_prod_childrenFinset h]
  let c₀ : Unit ⊕ (ℕ × Fin 2) := twoSpine hk 1; let c₁ : Unit ⊕ (ℕ × Fin 2) := .inr (0, 1)
  have hc_set : (twoCat hk).isTree.childrenFinset (twoCat hk).root (twoCat hk).root = {c₀, c₁} :=
    Finset.ext fun v ↦ by
      rw [IsTree.mem_childrenFinset_iff, ← (twoCat hk).isChild_def,
        isChild_infiniteKCaterpillarORTree_iff]
      change (v ≠ .inl () ∧ (.inl () : Unit ⊕ (ℕ × Fin 2)) = caterpillarParent 2 hk v) ↔
        v ∈ ({c₀, c₁} : Finset _)
      rcases v with ⟨⟩ | ⟨_ | n, j⟩
      · simp [c₀, c₁]
      · fin_cases j <;> simp [c₀, c₁]
      · simp [c₀, c₁]
  have hc_ne : c₀ ≠ c₁ := by simp [c₀, c₁]
  have hdesc : (twoCat hk).closedDescendants c₁ = {c₁} := by
    rw [(twoCat hk).closedDescendants_eq_insert_biUnion_children c₁, (twoCat hk).mem_leaves_iff.mp
      (mem_leaves_of_mem_levelSet_ne_caterpillarSpine 2 hk (ℓ := 1) (by simp [c₁]) hc_ne.symm)]
    simp
  have : Subsingleton {x : (twoCat hk).closedDescendants c₁ //
      ((twoCat hk).sectorTree c₁).level x ≤ h} :=
    ⟨fun x y ↦ Subtype.ext <| Subtype.ext <| (Set.mem_singleton_iff.mp (hdesc.subset x.1.2)).trans
      (Set.mem_singleton_iff.mp (hdesc.subset y.1.2)).symm⟩
  have hs_c₀ : (((twoCat hk).sectorTree c₀).trunc h).subtreeCount =
      ((twoCat hk).trunc h).subtreeCount := by
    let g := catRootSpineGraphIso hk
    have hg_lev (u) : ((twoCat hk).sectorTree c₀).level (g u) = (twoCat hk).level u := by
      rw [ORTree.level_eq_dist, ORTree.level_eq_dist, show ((twoCat hk).sectorTree c₀).root =
        g (twoCat hk).root from rfl, g.dist_eq]
    exact (ORTree.subtreeCount_eq_of_graphIso ⟨⟨fun x ↦ ⟨g x.1, by rw [hg_lev]; exact x.2⟩,
      fun y ↦ ⟨g.symm y.1, by have h := y.2; rwa [← g.apply_symm_apply y.1, hg_lev] at h⟩,
      fun x ↦ Subtype.ext (g.left_inv x.1), fun y ↦ Subtype.ext (g.right_inv y.1)⟩,
      g.map_rel_iff⟩ rfl).symm
  rw [hc_set, Finset.prod_pair hc_ne, hs_c₀,
    (((twoCat hk).sectorTree c₁).trunc h).subtreeCount_eq_one_of_subsingleton]; ring

/-- Closed-form subtree count on the infinite `2`-caterpillar: `s(T_h) = 3 * 2 ^ h - 2`. -/
theorem trunc_infiniteTwoCaterpillar_subtreeCount (hk : 2 ≤ 2 := by decide) :
    ∀ h : ℕ, ((infiniteKCaterpillarORTree 2 hk).trunc h).subtreeCount = 3 * 2 ^ h - 2
  | 0 => by simp [ORTree.trunc_zero_subtreeCount]
  | h + 1 => by
    rw [trunc_succ_infiniteTwoCaterpillar_subtreeCount hk h,
      trunc_infiniteTwoCaterpillar_subtreeCount hk h, pow_succ]
    have := @Nat.one_le_two_pow h; omega

/-- Truncation subtree counts of the thin `2`-caterpillar are not eventually polynomial. -/
theorem not_exists_polynomial_eventually_ge_infiniteTwoCaterpillar_subtreeCount
    (hk : 2 ≤ 2 := by decide) : ¬ ∃ P : Polynomial ℝ, ∀ᶠ h : ℕ in Filter.atTop,
      (((infiniteKCaterpillarORTree 2 hk).trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ) := by
  rintro ⟨P, hev⟩; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let d := P.natDegree; let M : ℝ := ∑ i ∈ Finset.range (d + 1), |P.coeff i|
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M * ((d + 1 : ℕ) : ℝ) ^ d)
  let m := max m₀ (max N 1); let h := m * (d + 1)
  have hm_ge : m₀ ≤ m ∧ N ≤ m ∧ 1 ≤ m := ⟨le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hm_pos : 0 < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hm_ge.2.2) d
  have hx : (1 : ℝ) ≤ h := by
    exact_mod_cast hm_ge.2.2.trans (Nat.le_mul_of_pos_right m (Nat.succ_pos d))
  have hP : P.eval (h : ℝ) ≤ M * (h : ℝ) ^ d := by
    rw [P.eval_eq_sum_range, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hi))) (abs_nonneg _))
  have hpow : m ^ (d + 1) ≤ ((twoCat hk).trunc h).subtreeCount := by
    rw [trunc_infiniteTwoCaterpillar_subtreeCount hk h]
    have : m ^ (d + 1) ≤ 2 ^ h := pow_mul 2 m (d + 1) ▸
      Nat.pow_le_pow_left Nat.lt_two_pow_self.le (d + 1)
    have := @Nat.one_le_two_pow h; omega
  have hlow : (m : ℝ) * (m : ℝ) ^ d ≤ (((twoCat hk).trunc h).subtreeCount : ℝ) := by
    simpa [pow_succ'] using (Nat.cast_le.mpr hpow : ((m ^ (d + 1) : ℕ) : ℝ) ≤ _)
  have hhigh : P.eval (h : ℝ) < (m : ℝ) * (m : ℝ) ^ d := hP.trans_lt <|
    (show M * (h : ℝ) ^ d = (M * ((d + 1 : ℕ) : ℝ) ^ d) * (m : ℝ) ^ d by
      simp only [h, Nat.cast_mul]; ring) ▸ (mul_lt_mul_of_pos_right hm₀ hm_pos).trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge.1) hm_pos.le)
  exact not_lt_of_ge (hlow.trans (hN h (hm_ge.2.1.trans
    (Nat.le_mul_of_pos_right m (Nat.succ_pos d))))) hhigh

end Papers.arxiv_2312_11379
