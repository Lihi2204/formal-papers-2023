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

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2312_11379.SubtreeRecursion

/-!
# Poset Width, Asymptotic Leaf Count, and Chain Decomposition of LFOR-`i`-Trees

Width and leaf-count equalities and minimal chain covers for finite OR-trees, order-local
finiteness versus graph-local finiteness, asymptotic truncation leaf counts and level partitions,
infinite descending chain decompositions and Dilworth-type characterizations of LFOR-`i`-trees,
and super-polynomial subtree growth at infinite width for Section 3 of Agnarsson, Alhajjar, and
Dawkins (`arXiv:2312.11379v1`).

## Main declarations

- `Papers.arxiv_2312_11379.ORTree`: `width_eq_leafCount`, `antichainWidth_poset_eq_leafCount`,
  `instLocallyFiniteOrderORTreePoset`, `width_le_encard_of_chain_cover`,
  `exists_chain_cover_leafCount`, `asympLeafCount`, `IsInfiniteDescendingChain`
- `Papers.arxiv_2312_11379.infiniteStarORTree`, `not_isLFORTree_infiniteStarORTree`
- `Papers.arxiv_2312_11379.ORTree.IsLFORITree`: `tendsto_trunc_leafCount`,
  `trunc_leafCount_eq_sum_levelSet`, `asympLeafCount_eq_sum_levelSet`,
  `exists_infiniteDescendingChain_decomp`, `exists_infinite_antichain_of_asympLeafCount_eq_top`,
  `width_eq_asympLeafCount`, `exists_infiniteDescendingChain_decomp_width`,
  `not_eventually_subtreeCount_le_polynomial_of_width_eq_top`
- `Papers.arxiv_2312_11379.ORTree.IsLFORTree`:
  `isLFORITree_iff_exists_infiniteDescendingChain_cover`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 3:
- Remark 3.1(ii) (lines 855–863): `ORTree.instLocallyFiniteOrderORTreePoset`, `infiniteStarORTree`,
  `not_isLFORTree_infiniteStarORTree`, `infiniteStarORTree_locallyFiniteOrder_and_not_isLFORTree`.
- `\label{obs:w=l}` and finite chain covers (lines 900–918): `ORTree.width_eq_leafCount`,
  `ORTree.antichainWidth_poset_eq_leafCount`, `ORTree.exists_chain_cover_leafCount`,
  `ORTree.leafCount_le_encard_of_chain_cover`, `ORTree.leafCount_le_of_chain_cover`.
- `\label{eqn:lambda}` and `\label{eqn:l-partition}` (lines 995–998, 1088–1096):
  `ORTree.asympLeafCount`, `ORTree.IsLFORITree.tendsto_trunc_leafCount`,
  `ORTree.IsLFORITree.trunc_leafCount_eq_sum_levelSet`,
  `ORTree.IsLFORITree.asympLeafCount_eq_sum_levelSet`.
- `\label{prp:cup-lambda}` (lines 1041–1052): `ORTree.IsInfiniteDescendingChain`,
  `ORTree.IsLFORITree.exists_infiniteDescendingChain_decomp`,
  `ORTree.IsLFORITree.asympLeafCount_le_encard_of_chain_cover`.
- `\label{clm:inf-antichain}`, and infinite-width non-polynomiality
  (lines 1097–1149, 1189–1196): `ORTree.IsLFORITree.width_eq_asympLeafCount`,
  `ORTree.IsLFORITree.exists_infinite_antichain_of_asympLeafCount_eq_top`,
  `ORTree.IsLFORTree.isLFORITree_iff_exists_infiniteDescendingChain_cover`,
  `ORTree.IsLFORITree.not_eventually_subtreeCount_le_polynomial_of_width_eq_top`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open SimpleGraph
open scoped Function

namespace ORTree
section FiniteWidthAndLeaves
variable {V : Type*} (T : ORTree V)

/-- Vertices at any fixed level `h` form an antichain in `T.ORTreePoset`. -/
theorem isAntichain_levelSet (h : ℕ) :
    IsAntichain (· ≤ ·) (T.toORTreePoset '' T.levelSet h) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hle
  have hlt : T.level v < T.level u :=
    T.level_lt_of_isAncestor_ne hle (fun heq ↦ hne (congrArg T.toORTreePoset heq.symm))
  rw [T.mem_levelSet_iff.mp hu, T.mem_levelSet_iff.mp hv] at hlt; exact lt_irrefl h hlt
/-- Every level `T.levelSet h` has extended cardinality bounded by `T.width`. -/
theorem encard_levelSet_le_width (h : ℕ) : (T.levelSet h).encard ≤ T.width := by
  rw [width_def, ← T.toORTreePoset.injective.encard_image]
  exact encard_le_posetWidth (T.isAntichain_levelSet h)
/-- On any nontrivial OR-tree, `T.leaves` equals the terminal vertices excluding `T.root`. -/
theorem leaves_eq_terminal_diff_root [Nontrivial V] :
    T.leaves = {u : V | T.graph.IsTerminalVertex u ∧ u ≠ T.root} := by
  ext u
  simp only [mem_leaves_iff, Set.eq_empty_iff_forall_notMem, mem_children_iff, Set.mem_ofPred_eq,
    isTerminalVertex_def]
  refine ⟨fun hno ↦ ?_, fun ⟨⟨p, _, hp_uniq⟩, hne_root⟩ c hc ↦ ?_⟩
  · have hne_root : u ≠ T.root := by
      rintro rfl; obtain ⟨v, hv⟩ := exists_ne T.root
      obtain ⟨c, ⟨hc, -⟩, -⟩ := T.mem_strictDescendants_iff_existsUnique_child.mp
        (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root v, hv⟩)
      exact hno c hc
    exact ⟨⟨T.parent u, (T.isChild_parent hne_root).adj.symm, fun w hadj ↦
      (T.adj_iff_isChild_or_isChild.mp hadj).elim (fun hc ↦ (hno w hc).elim)
        (fun hup ↦ hup.parent_eq.symm)⟩, hne_root⟩
  · have hc_eq : c = p := hp_uniq c hc.adj
    have hpar_eq : T.parent u = p := hp_uniq (T.parent u) (T.isChild_parent hne_root).adj.symm
    have hl1 := hc.level_eq; have hl2 := T.level_parent_add_one hne_root
    rw [hc_eq, ← hpar_eq] at hl1; omega
/-- The leaves of any OR-tree form an antichain in `T.ORTreePoset`. -/
theorem isAntichain_leaves : IsAntichain (· ≤ ·) (T.toORTreePoset '' T.leaves) := by
  rintro _ ⟨u, _, rfl⟩ _ ⟨v, hv, rfl⟩ hne hle
  obtain ⟨c, ⟨hc, -⟩, -⟩ := T.mem_strictDescendants_iff_existsUnique_child.mp
    (T.mem_strictDescendants_iff.mpr ⟨hle, fun heq ↦ hne (congrArg T.toORTreePoset heq)⟩)
  exact Set.eq_empty_iff_forall_notMem.mp hv c hc
/-- `T.leaves.encard` is always bounded above by `T.width`. -/
theorem encard_leaves_le_width : T.leaves.encard ≤ T.width := by
  rw [width_def, ← T.toORTreePoset.injective.encard_image]
  exact encard_le_posetWidth T.isAntichain_leaves
/-- In a finite OR-tree, every vertex has at least one leaf descendant. -/
theorem exists_leaf_descendant [Finite V] (u : V) : ∃ l ∈ T.leaves, T.IsAncestor u l := by
  let S : Finset V := (Set.toFinite (T.closedDescendants u)).toFinset
  obtain ⟨l, hlS, hl_max⟩ := S.exists_max_image T.level
    ⟨u, (Set.Finite.mem_toFinset _).mpr (T.self_mem_closedDescendants u)⟩
  have hul : T.IsAncestor u l := (Set.Finite.mem_toFinset _).mp hlS
  refine ⟨l, Set.eq_empty_iff_forall_notMem.mpr fun c (hc : T.IsChild l c) ↦ ?_, hul⟩
  have hle := hl_max c ((Set.Finite.mem_toFinset _).mpr (T.isAncestor_trans hul hc.isAncestor))
  have hl_eq := hc.level_eq; omega
/-- For any finite OR-tree `T`, `T.width` equals `(T.leafCount : ℕ∞)`. -/
theorem width_eq_leafCount [Finite V] : T.width = (T.leafCount : ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  have henc : T.leaves.encard = (T.leafCount : ℕ∞) := by
    rw [← Set.coe_fintypeCard, leafCount_def, Nat.card_eq_fintype_card]
  refine le_antisymm (posetWidth_le_iff.mpr fun A ↦ ?_) (henc ▸ T.encard_leaves_le_width)
  let pick : A → T.leaves := fun a ↦
    ⟨(T.exists_leaf_descendant a.1.ofORTreePoset).choose,
      (T.exists_leaf_descendant a.1.ofORTreePoset).choose_spec.1⟩
  have hpick : ∀ a : A, T.IsAncestor a.1.ofORTreePoset (pick a).1 := fun a ↦
    (T.exists_leaf_descendant a.1.ofORTreePoset).choose_spec.2
  have hinj : Function.Injective pick := fun a b hab ↦
    ((T.isAncestor_or_isAncestor_of_isAncestor (hpick a)
      (congrArg Subtype.val hab ▸ hpick b)).elim
      (fun h ↦ Subtype.ext (A.eq b.2 a.2 h).symm) (fun h ↦ Subtype.ext (A.eq a.2 b.2 h)))
  rw [← Set.coe_fintypeCard, ← Nat.card_eq_fintype_card, leafCount_def]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective pick hinj)
/-- Finite-poset width formulation: `Order.antichainWidth T.ORTreePoset = T.leafCount`. -/
theorem antichainWidth_poset_eq_leafCount [Fintype V] :
    Order.antichainWidth T.ORTreePoset = T.leafCount := by
  have h := T.width_eq_leafCount
  rwa [width_def, posetWidth_eq_antichainWidth, Nat.cast_inj] at h
end FiniteWidthAndLeaves

/-! ### Order-Local Finiteness and Finite-Tree Chain Covers -/

section OrderLocalAndChainCovers
variable {V : Type*} (T : ORTree V)
/-- Every ordered rooted tree poset `T.ORTreePoset` is locally finite as a partial order, since
each order interval `[p, q]` lies inside the finite path from `p` to `T.root`. -/
noncomputable instance instLocallyFiniteOrderORTreePoset : LocallyFiniteOrder T.ORTreePoset := by
  let _ : DecidableEq T.ORTreePoset := Classical.typeDecidableEq _
  have hfin (p q : T.ORTreePoset) : {r : T.ORTreePoset | p ≤ r ∧ r ≤ q}.Finite :=
    ((List.finite_toSet (T.isTree.uniquePath T.root p.ofORTreePoset).support).image
      T.toORTreePoset).subset fun r ⟨hpr, _⟩ ↦
        ⟨r.ofORTreePoset, hpr, T.toORTreePoset_ofORTreePoset r⟩
  exact LocallyFiniteOrder.ofIcc T.ORTreePoset (fun p q ↦ (hfin p q).toFinset)
    fun p q _ ↦ Set.Finite.mem_toFinset (hfin p q)
/-- Whenever `T.ORTreePoset` is covered by chains `C : ι → Set T.ORTreePoset`, `T.width` is
bounded above by `(Set.univ : Set ι).encard`. -/
theorem width_le_encard_of_chain_cover {ι : Type*} {C : ι → Set T.ORTreePoset}
    (hchain : ∀ i, IsChain (· ≤ ·) (C i)) (hcov : (⋃ i, C i) = Set.univ) :
    T.width ≤ (Set.univ : Set ι).encard := by
  refine posetWidth_le_iff.mpr fun A ↦ ?_
  have hex : ∀ x : T.ORTreePoset, ∃ i : ι, x ∈ C i := fun x ↦
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  let f : T.ORTreePoset → ι := fun x ↦ (hex x).choose
  refine Set.encard_le_encard_of_injOn (f := f) (fun _ _ ↦ Set.mem_univ _)
    fun x hx y hy (hxy : f x = f y) ↦ by_contra fun hne ↦ ?_
  have hxC : x ∈ C (f x) := (hex x).choose_spec
  have hyC : y ∈ C (f x) := by rw [hxy]; exact (hex y).choose_spec
  exact (hchain _ hxC hyC hne).elim (A.isAntichain hx hy hne) (A.isAntichain hy hx (Ne.symm hne))
/-- Every finite OR-tree `T` decomposes into `T.leafCount` pairwise disjoint chains in
`T.ORTreePoset` covering all vertices, constructed by trimming leaf-to-root paths. -/
theorem exists_chain_cover_leafCount [Finite V] :
    ∃ C : Fin T.leafCount → Set T.ORTreePoset,
      (∀ i, IsChain (· ≤ ·) (C i)) ∧ Pairwise (Disjoint on C) ∧ (⋃ i, C i) = Set.univ := by
  classical
  have := Fintype.ofFinite V
  have hcard : Fintype.card T.leaves = T.leafCount := by
    rw [leafCount_def, Nat.card_eq_fintype_card]
  let e : Fin T.leafCount ≃ T.leaves := (Fintype.equivFinOfCardEq hcard).symm
  let P : Fin T.leafCount → Set T.ORTreePoset := fun i ↦ {p | T.toORTreePoset (e i).1 ≤ p}
  have hP_chain : ∀ i, IsChain (· ≤ ·) (P i) := fun i _ hp _ hq _ ↦
    (T.isAncestor_or_isAncestor_of_isAncestor hp hq).symm
  let C : Fin T.leafCount → Set T.ORTreePoset := fun i ↦ P i \ ⋃ j : {j // j < i}, P j.1
  have hdisj {a b : Fin T.leafCount} (h : a < b) : Disjoint (C a) (C b) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 (Set.mem_iUnion.mpr ⟨⟨a, h⟩, hx.1⟩)
  refine ⟨C, fun i ↦ (hP_chain i).mono Set.sdiff_subset,
    fun i j hij ↦ (lt_or_gt_of_ne hij).elim hdisj fun h ↦ (hdisj h).symm,
    Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  obtain ⟨l, hl, hanc⟩ := T.exists_leaf_descendant p.ofORTreePoset
  let S : Finset (Fin T.leafCount) := Finset.univ.filter fun i ↦ p ∈ P i
  have hS : S.Nonempty := ⟨e.symm ⟨l, hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change T.IsAncestor p.ofORTreePoset (e (e.symm ⟨l, hl⟩)).1
    simpa only [Equiv.apply_symm_apply] using hanc⟩⟩
  refine Set.mem_iUnion.mpr ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩
  rintro hp_prev; obtain ⟨⟨j, hj⟩, hpj⟩ := Set.mem_iUnion.mp hp_prev
  exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩))
/-- Any chain cover of a finite OR-tree `T` indexed by `ι` has extended index cardinality at least
`(T.leafCount : ℕ∞)`. -/
theorem leafCount_le_encard_of_chain_cover [Finite V] {ι : Type*} {C : ι → Set T.ORTreePoset}
    (hchain : ∀ i, IsChain (· ≤ ·) (C i)) (hcov : (⋃ i, C i) = Set.univ) :
    (T.leafCount : ℕ∞) ≤ (Set.univ : Set ι).encard :=
  T.width_eq_leafCount ▸ T.width_le_encard_of_chain_cover hchain hcov
/-- If `m` chains cover a finite OR-tree `T`, then `T.leafCount ≤ m`. -/
theorem leafCount_le_of_chain_cover [Finite V] {m : ℕ} {C : Fin m → Set T.ORTreePoset}
    (hchain : ∀ i, IsChain (· ≤ ·) (C i)) (hcov : (⋃ i, C i) = Set.univ) : T.leafCount ≤ m := by
  simpa using T.leafCount_le_encard_of_chain_cover hchain hcov
end OrderLocalAndChainCovers
end ORTree

/-! ### Infinite Star OR-Tree: Order-Local Finiteness vs. Graph-Local Finiteness -/

/-- Countably infinite star OR-tree on `Option ℕ` rooted at `none`, with `some n` (`n : ℕ`) as the
infinitely many children of `none`. -/
noncomputable def infiniteStarORTree : ORTree (Option ℕ) where
  graph :=
    { Adj u v := (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩ }
  root := none
  isTree := by
    let G : SimpleGraph (Option ℕ) :=
      { Adj u v := (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩ }
    have hr : ∀ u : Option ℕ, G.Reachable none u
      | none => Reachable.refl none
      | some n => Adj.reachable (G := G) (Or.inl ⟨rfl, Option.some_ne_none n⟩)
    refine ⟨⟨fun u v ↦ (hr u).symm.trans (hr v)⟩, fun v c hc ↦ ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ h1 rest1 => cases rest1 with
      | nil => exact h1.ne rfl
      | @cons _ x _ h2 rest2 => cases rest2 with
        | nil => have hlen := hc.three_le_length; simp at hlen
        | @cons _ y _ h3 rest3 =>
          have hnodup : (w :: x :: rest3.support).Nodup := hc.support_nodup
          rcases h1 with ⟨rfl, hw⟩ | ⟨rfl, _⟩
          · obtain ⟨rfl, -⟩ := h2.resolve_left fun h ↦ hw h.1
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 rest3.end_mem_support
          · have hx : x ≠ none := (h2.resolve_right fun h ↦ h.2 rfl).2
            obtain ⟨rfl, -⟩ := h3.resolve_left fun h ↦ hx h.1
            exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem x rest3.start_mem_support)
  levelOrder _ := LinearOrder.lift' (fun u ↦ Option.elim u.1 0 (· + 1)) fun u v h ↦
    Subtype.ext <| by cases hu : u.1 <;> cases hv : v.1 <;> simp [hu, hv] at h <;> simp [h]
/-- The designated root of `infiniteStarORTree` is `none`. -/
@[simp] theorem infiniteStarORTree_root : infiniteStarORTree.root = none := rfl
/-- Adjacency in `infiniteStarORTree` holds precisely between `none` and `some n`. -/
@[simp] theorem infiniteStarORTree_adj_iff {u v : Option ℕ} :
    infiniteStarORTree.graph.Adj u v ↔ (u = none ∧ v ≠ none) ∨ (v = none ∧ u ≠ none) := Iff.rfl
/-- Level `1` of `infiniteStarORTree` consists of all non-root vertices `Set.range Option.some`. -/
theorem infiniteStarORTree_levelSet_one :
    infiniteStarORTree.levelSet 1 = Set.range Option.some := by
  ext u; cases u with
  | none =>
    have h0 : infiniteStarORTree.level none = 0 :=
      infiniteStarORTree_root ▸ infiniteStarORTree.level_root
    simp [ORTree.mem_levelSet_iff, h0]
  | some n =>
    refine ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ ?_⟩
    rw [ORTree.mem_levelSet_iff, ORTree.level_eq_dist, infiniteStarORTree_root]
    have hadj : infiniteStarORTree.graph.Adj none (some n) :=
      infiniteStarORTree_adj_iff.mpr (Or.inl ⟨rfl, Option.some_ne_none n⟩)
    have hle : infiniteStarORTree.graph.dist none (some n) ≤ 1 := by
      simpa using infiniteStarORTree.graph.dist_le (Walk.cons hadj Walk.nil)
    have hpos : 0 < infiniteStarORTree.graph.dist none (some n) := by
      rw [← vertexLength_def]
      exact infiniteStarORTree.isTree.vertexLength_pos_of_ne (Option.some_ne_none n)
    omega
/-- `infiniteStarORTree` is not an LFOR-tree because its level-`1` set is infinite. -/
theorem not_isLFORTree_infiniteStarORTree : ¬ infiniteStarORTree.IsLFORTree := fun hT ↦
  (Set.infinite_range_of_injective (Option.some_injective ℕ))
    (infiniteStarORTree_levelSet_one ▸ hT.finite_levelSet 1)
/-- `infiniteStarORTree` has an infinite vertex set and a locally finite tree poset, yet fails
`ORTree.IsLFORTree`, showing LFOR-tree local finiteness is strictly stronger than poset local
finiteness. -/
theorem infiniteStarORTree_locallyFiniteOrder_and_not_isLFORTree :
    Infinite (Option ℕ) ∧ Nonempty (LocallyFiniteOrder infiniteStarORTree.ORTreePoset) ∧
      ¬ infiniteStarORTree.IsLFORTree :=
  ⟨inferInstance, ⟨inferInstance⟩, not_isLFORTree_infiniteStarORTree⟩

/-! ### Asymptotic Leaf Count and Level Partition -/

namespace ORTree
section AsympLeafCount
variable {V : Type*} (T : ORTree V)
/-- Asymptotic leaf count $\lambda(\mathbf{T}) = \sup_{h \in \mathbb{N}} \lambda(\mathbf{T}_h)$ in
`ℕ∞` across height truncations of `T`. -/
noncomputable def asympLeafCount : ℕ∞ := ⨆ h : ℕ, ((T.trunc h).leafCount : ℕ∞)
/-- Definitional unfolding of `ORTree.asympLeafCount`. -/
theorem asympLeafCount_def : T.asympLeafCount = ⨆ h : ℕ, ((T.trunc h).leafCount : ℕ∞) := rfl
/-- Every truncation leaf count `(T.trunc h).leafCount` is bounded by `T.asympLeafCount`. -/
theorem trunc_leafCount_le_asympLeafCount (h : ℕ) :
    ((T.trunc h).leafCount : ℕ∞) ≤ T.asympLeafCount :=
  le_iSup (fun n : ℕ ↦ ((T.trunc n).leafCount : ℕ∞)) h
private theorem existsUnique_isAncestor_levelSet {y : V} {h : ℕ} (hh : h ≤ T.level y) :
    ∃! u : V, u ∈ T.levelSet h ∧ T.IsAncestor u y := by
  have hex : ∀ (d : ℕ) {z : V}, T.level z - h = d → h ≤ T.level z →
      ∃ u ∈ T.levelSet h, T.IsAncestor u z := fun d ↦ by
    induction d with
    | zero => intro z hd hz; exact ⟨z, by rw [mem_levelSet_iff]; omega, T.isAncestor_refl z⟩
    | succ d ih =>
      intro z hd hz
      have hzr : z ≠ T.root := fun hr ↦ by rw [hr, T.level_root] at hd; omega
      have := T.level_parent_add_one hzr
      obtain ⟨u, hu, huz⟩ := ih (z := T.parent z) (by omega) (by omega)
      exact ⟨u, hu, T.isAncestor_trans huz (T.isChild_parent hzr).isAncestor⟩
  have heq_lev {a b : V} (ha : a ∈ T.levelSet h) (hb : b ∈ T.levelSet h)
      (hab : T.IsAncestor a b) : a = b := by_contra fun hne ↦ by
    have hlt := T.level_lt_of_isAncestor_ne hab hne
    rw [T.mem_levelSet_iff.mp ha, T.mem_levelSet_iff.mp hb] at hlt; exact lt_irrefl h hlt
  obtain ⟨u, hu, huy⟩ := hex (T.level y - h) rfl hh
  exact ⟨u, ⟨hu, huy⟩, fun u' ⟨hu', hu'y⟩ ↦
    (T.isAncestor_or_isAncestor_of_isAncestor huy hu'y).elim
      (fun h ↦ (heq_lev hu hu' h).symm) (heq_lev hu' hu)⟩
/-- On an LFOR-`i`-tree, `((T.trunc h).leafCount : ℕ∞)` converges to `T.asympLeafCount`. -/
theorem IsLFORITree.tendsto_trunc_leafCount {T : ORTree V} (hT : T.IsLFORITree) :
    Filter.Tendsto (fun h : ℕ ↦ ((T.trunc h).leafCount : ℕ∞)) Filter.atTop
      (nhds T.asympLeafCount) :=
  tendsto_atTop_iSup (Nat.mono_cast.comp hT.monotone_trunc_leafCount)
/-- Every LFOR-`i`-tree satisfies `1 ≤ T.asympLeafCount`. -/
theorem IsLFORITree.one_le_asympLeafCount {T : ORTree V} (_hT : T.IsLFORITree) :
    1 ≤ T.asympLeafCount := by
  simpa [T.trunc_zero_leafCount] using T.trunc_leafCount_le_asympLeafCount 0
/-- For an LFOR-`i`-tree, `T.asympLeafCount = m` iff `(T.trunc h).leafCount = m` eventually. -/
theorem IsLFORITree.asympLeafCount_eq_coe_iff {T : ORTree V} (hT : T.IsLFORITree) (m : ℕ) :
    T.asympLeafCount = (m : ℕ∞) ↔ ∃ N : ℕ, ∀ h ≥ N, (T.trunc h).leafCount = m := by
  refine ⟨fun hm ↦ ?_, fun ⟨N, hN⟩ ↦ le_antisymm (iSup_le fun h ↦ ?_) ?_⟩
  · have ht := hT.tendsto_trunc_leafCount
    rw [hm, ENat.nhds_natCast, Filter.tendsto_pure, Filter.eventually_atTop] at ht
    exact ⟨ht.choose, fun h hh ↦ Nat.cast_inj.mp (ht.choose_spec h hh)⟩
  · exact (le_total N h).elim (fun hNh ↦ by simp [hN h hNh]) fun hhN ↦
      Nat.cast_le.mpr ((hT.monotone_trunc_leafCount hhN).trans_eq (hN N le_rfl))
  · simpa [hN N le_rfl] using T.trunc_leafCount_le_asympLeafCount N
/-- If `T` is an LFOR-`i`-tree with `T.asympLeafCount = (m : ℕ∞)`, then `1 ≤ m` and
`(T.trunc h).leafCount = m` for all sufficiently large `h`. -/
theorem IsLFORITree.one_le_and_eventually_eq_of_asympLeafCount_eq_coe {T : ORTree V}
    (hT : T.IsLFORITree) {m : ℕ} (hm : T.asympLeafCount = (m : ℕ∞)) :
    1 ≤ m ∧ ∃ N : ℕ, ∀ h ≥ N, (T.trunc h).leafCount = m :=
  ⟨Nat.one_le_cast.mp (hm ▸ hT.one_le_asympLeafCount), (hT.asympLeafCount_eq_coe_iff m).mp hm⟩
/-- On an LFOR-`i`-tree, `T.asympLeafCount ≠ ⊤` iff `(T.trunc h).leafCount` is eventually
constant. -/
theorem IsLFORITree.asympLeafCount_ne_top_iff {T : ORTree V} (hT : T.IsLFORITree) :
    T.asympLeafCount ≠ ⊤ ↔ ∃ m N : ℕ, ∀ h ≥ N, (T.trunc h).leafCount = m :=
  ⟨fun hne ↦ ⟨T.asympLeafCount.toNat,
    (hT.asympLeafCount_eq_coe_iff _).mp (ENat.natCast_toNat hne).symm⟩,
    fun ⟨m, N, hN⟩ ↦ (hT.asympLeafCount_eq_coe_iff m).mpr ⟨N, hN⟩ ▸ ENat.natCast_ne_top m⟩
/-- On an LFOR-`i`-tree, `T.asympLeafCount = ⊤` iff `(T.trunc h).leafCount → ∞` as `h → ∞`. -/
theorem IsLFORITree.asympLeafCount_eq_top_iff {T : ORTree V} (hT : T.IsLFORITree) :
    T.asympLeafCount = ⊤ ↔ Filter.Tendsto (fun h : ℕ ↦ (T.trunc h).leafCount)
      Filter.atTop Filter.atTop := by
  rw [asympLeafCount_def, iSup_eq_top,
    Filter.tendsto_atTop_atTop_iff_of_monotone hT.monotone_trunc_leafCount]
  refine ⟨fun h n ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h (n : ℕ∞) (ENat.natCast_lt_top n); exact ⟨i, (Nat.cast_lt.mp hi).le⟩
  · obtain ⟨i, hi⟩ := h (b.toNat + 1)
    exact ⟨i, lt_of_le_of_lt (by rw [ENat.natCast_toNat hb.ne]) (Nat.cast_lt.mpr hi)⟩
/-- Finite-height level partition of truncation leaf counts on an LFOR-`i`-tree: for `h ≤ k`,
`(T.trunc k).leafCount` equals the sum over `u ∈ V_h(T)` of
`((T.sectorTree u).trunc (k - h)).leafCount`. -/
theorem IsLFORITree.trunc_leafCount_eq_sum_levelSet {T : ORTree V} (hT : T.IsLFORITree)
    {h k : ℕ} (hhk : h ≤ k) :
    (T.trunc k).leafCount =
      ∑ u ∈ (hT.1.finite_levelSet h).toFinset, ((T.sectorTree u).trunc (k - h)).leafCount := by
  classical
  rw [hT.trunc_leafCount_eq k]; simp_rw [fun u ↦ (hT.sectorTree u).trunc_leafCount_eq (k - h)]
  let F := (hT.1.finite_levelSet h).toFinset
  have : ∀ u : F, Finite ((T.sectorTree u.1).levelSet (k - h)) :=
    fun u ↦ ((hT.sectorTree u.1).1.finite_levelSet (k - h)).to_subtype
  have : Finite (T.levelSet k) := (hT.1.finite_levelSet k).to_subtype
  let e : (Σ u : F, (T.sectorTree u.1).levelSet (k - h)) ≃ T.levelSet k :=
    { toFun := fun ⟨u, x⟩ ↦ ⟨x.1.1, by
        have hu : T.level u.1 = h := (Set.Finite.mem_toFinset _).mp u.2
        have hx : (T.sectorTree u.1).level x.1 = k - h := x.2
        have hl := T.sectorTree_level_add u.1 x.1; rw [mem_levelSet_iff]; omega⟩
      invFun := fun y ↦
        have hy : h ≤ T.level y.1 := (T.mem_levelSet_iff.mp y.2).symm ▸ hhk
        let hs := (existsUnique_isAncestor_levelSet T hy).choose_spec.1
        ⟨⟨_, (Set.Finite.mem_toFinset _).mpr hs.1⟩, ⟨⟨y.1, hs.2⟩, by
          rw [mem_levelSet_iff, sectorTree_level, T.mem_levelSet_iff.mp y.2,
            T.mem_levelSet_iff.mp hs.1]⟩⟩
      left_inv := fun ⟨u, x⟩ ↦ by
        have hu : u.1 ∈ T.levelSet h := (Set.Finite.mem_toFinset _).mp u.2
        have hl := T.sectorTree_level_add u.1 x.1
        have hx : (T.sectorTree u.1).level x.1 = k - h := x.2
        have hy : h ≤ T.level x.1.1 := by rw [T.mem_levelSet_iff.mp hu] at hl; omega
        have huniq := (existsUnique_isAncestor_levelSet T hy).choose_spec.2 u.1 ⟨hu, x.1.2⟩
        have hsig {p q : Σ u : F, (T.sectorTree u.1).levelSet (k - h)}
            (h1 : p.1 = q.1) (h2 : p.2.1.1 = q.2.1.1) : p = q := by
          rcases p with ⟨u₁, _⟩; rcases q with ⟨_, _⟩; cases h1
          exact congrArg (Sigma.mk u₁) (Subtype.ext (Subtype.ext h2))
        exact hsig (Subtype.ext huniq.symm) rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let _ : ∀ u : F, Fintype ((T.sectorTree u.1).levelSet (k - h)) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (T.levelSet k) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_attach F]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm
private theorem tendsto_finset_sum_enat {α : Type*} (s : Finset α) (g : α → ℕ → ℕ∞) (L : α → ℕ∞)
    (hg : ∀ u ∈ s, Filter.Tendsto (g u) Filter.atTop (nhds (L u))) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ u ∈ s, g u m) Filter.atTop (nhds (∑ u ∈ s, L u)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun u hu ↦ hg u (Finset.mem_insert_of_mem hu))
/-- Asymptotic level partition on an LFOR-`i`-tree: for every level `h : ℕ`,
`T.asympLeafCount = ∑ u ∈ V_h(T), (T.sectorTree u).asympLeafCount`. -/
theorem IsLFORITree.asympLeafCount_eq_sum_levelSet {T : ORTree V} (hT : T.IsLFORITree) (h : ℕ) :
    T.asympLeafCount =
      ∑ u ∈ (hT.1.finite_levelSet h).toFinset, (T.sectorTree u).asympLeafCount := by
  let F := (hT.1.finite_levelSet h).toFinset
  have ht₁ : Filter.Tendsto (fun m : ℕ ↦ ((T.trunc (m + h)).leafCount : ℕ∞))
      Filter.atTop (nhds T.asympLeafCount) :=
    hT.tendsto_trunc_leafCount.comp (Filter.tendsto_add_atTop_nat h)
  have ht₂ := tendsto_finset_sum_enat F _ _ fun u _ ↦ (hT.sectorTree u).tendsto_trunc_leafCount
  have heq : (fun m : ℕ ↦ ((T.trunc (m + h)).leafCount : ℕ∞)) =
      fun m : ℕ ↦ ∑ u ∈ F, (((T.sectorTree u).trunc m).leafCount : ℕ∞) := by
    ext m; rw [hT.trunc_leafCount_eq_sum_levelSet (Nat.le_add_left h m), Nat.add_sub_cancel_right,
      Nat.cast_sum]
  exact tendsto_nhds_unique ht₁ (heq ▸ ht₂)
end AsympLeafCount

/-! ### Infinite Descending Chains and Minimal Ray Decompositions -/

section InfiniteChainDecomp
variable {V : Type*} (T : ORTree V)

/-- Subset `C ⊆ T.ORTreePoset` is an infinite descending chain if it is order-isomorphic to `ℕᵒᵈ`
(order-reverse isomorphic to `(ℕ, ≤)`). -/
def IsInfiniteDescendingChain (C : Set T.ORTreePoset) : Prop := Nonempty (ℕᵒᵈ ≃o C)
/-- Definitional unfolding of `ORTree.IsInfiniteDescendingChain`. -/
theorem isInfiniteDescendingChain_def (C : Set T.ORTreePoset) :
    T.IsInfiniteDescendingChain C ↔ Nonempty (ℕᵒᵈ ≃o C) := Iff.rfl
/-- Characterization of `ORTree.IsInfiniteDescendingChain` via `Nonempty (ℕᵒᵈ ≃o C)`. -/
@[simp] theorem isInfiniteDescendingChain_iff (C : Set T.ORTreePoset) :
    T.IsInfiniteDescendingChain C ↔ Nonempty (ℕᵒᵈ ≃o C) := Iff.rfl
/-- Every infinite descending chain in `T.ORTreePoset` is a chain for `≤`. -/
theorem IsInfiniteDescendingChain.isChain {T : ORTree V} {C : Set T.ORTreePoset}
    (hC : T.IsInfiniteDescendingChain C) : IsChain (· ≤ ·) C := by
  obtain ⟨e⟩ := hC; rintro _ hx _ hy _
  exact (le_total (e.symm ⟨_, hx⟩) (e.symm ⟨_, hy⟩)).imp
    (fun h ↦ by simpa using e.monotone h) (fun h ↦ by simpa using e.monotone h)
/-- Any downward child-ray `ray : ℕ → V` (`∀ n, T.IsChild (ray n) (ray (n + 1))`) traces out an
infinite descending chain in `T.ORTreePoset`. -/
theorem isInfiniteDescendingChain_range_of_isChild {ray : ℕ → V}
    (hray : ∀ n, T.IsChild (ray n) (ray (n + 1))) :
    T.IsInfiniteDescendingChain (Set.range fun n ↦ T.toORTreePoset (ray n)) := by
  have hlev : ∀ n, T.level (ray n) = T.level (ray 0) + n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [(hray n).level_eq, ih, Nat.add_assoc]
  have hanc : ∀ {m n : ℕ}, T.IsAncestor (ray m) (ray n) ↔ m ≤ n := fun {m n} ↦
    ⟨fun h ↦ by have hl := T.level_le_of_isAncestor h; rw [hlev m, hlev n] at hl; omega,
      Nat.le_induction (T.isAncestor_refl _) (fun k _ ih ↦
        T.isAncestor_trans ih (hray k).isAncestor) n⟩
  let f : ℕᵒᵈ → T.ORTreePoset := fun a ↦ T.toORTreePoset (ray (OrderDual.ofDual a))
  have hfle : ∀ {a b : ℕᵒᵈ}, f a ≤ f b ↔ a ≤ b := fun {a b} ↦ hanc
  exact ⟨⟨Equiv.ofInjective f fun _ _ h ↦ le_antisymm (hfle.mp h.le) (hfle.mp h.ge), hfle⟩⟩

/-- On any LFOR-`i`-tree, `T.asympLeafCount` is bounded above by `T.width`. -/
theorem IsLFORITree.asympLeafCount_le_width {T : ORTree V} (hT : T.IsLFORITree) :
    T.asympLeafCount ≤ T.width := iSup_le fun h ↦ by
  let _ : Fintype (T.levelSet h) := (hT.1.finite_levelSet h).fintype
  have hcard : ((T.trunc h).leafCount : ℕ∞) = (T.levelSet h).encard := by
    rw [hT.trunc_leafCount_eq h, Nat.card_eq_fintype_card, Set.coe_fintypeCard]
  exact hcard ▸ T.encard_levelSet_le_width h
/-- Any chain cover `C : ι → Set T.ORTreePoset` of an LFOR-`i`-tree `T` satisfies
`T.asympLeafCount ≤ (Set.univ : Set ι).encard`. -/
theorem IsLFORITree.asympLeafCount_le_encard_of_chain_cover {T : ORTree V} (hT : T.IsLFORITree)
    {ι : Type*} {C : ι → Set T.ORTreePoset} (hchain : ∀ i, IsChain (· ≤ ·) (C i))
    (hcov : (⋃ i, C i) = Set.univ) : T.asympLeafCount ≤ (Set.univ : Set ι).encard :=
  hT.asympLeafCount_le_width.trans (T.width_le_encard_of_chain_cover hchain hcov)

/-- Every LFOR-`i`-tree `T` decomposes into pairwise disjoint infinite descending chains in
`T.ORTreePoset` indexed by `{i : ℕ // (i : ℕ∞) < T.asympLeafCount}`. -/
theorem IsLFORITree.exists_infiniteDescendingChain_decomp {T : ORTree V} (hT : T.IsLFORITree) :
    ∃ C : {i : ℕ // (i : ℕ∞) < T.asympLeafCount} → Set T.ORTreePoset,
      (∀ i, T.IsInfiniteDescendingChain (C i)) ∧ Pairwise (Disjoint on C) ∧
        (⋃ i, C i) = Set.univ := by
  classical
  let next : V → V := fun u ↦ (hT.children_nonempty u).choose
  have hnext : ∀ u, T.IsChild u (next u) := fun u ↦ (hT.children_nonempty u).choose_spec
  let raySet : V → Set T.ORTreePoset := fun r ↦ Set.range fun n : ℕ ↦ T.toORTreePoset (next^[n] r)
  have hray_chain : ∀ r : V, T.IsInfiniteDescendingChain (raySet r) := fun r ↦
    T.isInfiniteDescendingChain_range_of_isChild fun n ↦
      Function.iterate_succ_apply' next n r ▸ hnext _
  have hray_lev (r : V) (n : ℕ) : T.level (next^[n] r) = T.level r + n := by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply', (hnext _).level_eq, ih, Nat.add_assoc]
  have hray_anc (r : V) (n : ℕ) : T.IsAncestor r (next^[n] r) := by
    induction n with | zero => exact T.isAncestor_refl r | succ n ih =>
      rw [Function.iterate_succ_apply']; exact T.isAncestor_trans ih (hnext _).isAncestor
  have hray_mem (r : V) {n : ℕ} {u : V} :
      T.IsAncestor r u → T.IsAncestor u (next^[n] r) → T.toORTreePoset u ∈ raySet r := by
    induction n with
    | zero => intro hru hur; exact ⟨0, congrArg T.toORTreePoset (T.isAncestor_antisymm hru hur)⟩
    | succ n ih =>
      intro hru huw; rw [Function.iterate_succ_apply'] at huw
      rw [T.isAncestor_iff_eq_or_isAncestor_parent (hnext _).ne_root, (hnext _).parent_eq] at huw
      exact huw.elim (fun h ↦ ⟨n + 1, by dsimp only; rw [Function.iterate_succ_apply', h]⟩) (ih hru)
  let stepFn : (i : ℕ) → ((j : ℕ) → j < i → Option V) → Option V := fun i prev ↦
    let cov : Set T.ORTreePoset := ⋃ j : Fin i, (prev j.1 j.2).elim ∅ raySet
    if h : ∃ l : ℕ, ∃ v ∈ T.levelSet l, T.toORTreePoset v ∉ cov then
      some (Nat.find_spec h).choose else none
  let stage : ℕ → Option V := WellFounded.fix Nat.lt_wfRel.wf stepFn
  let U : ℕ → Set T.ORTreePoset := fun i ↦ ⋃ j : Fin i, (stage j.1).elim ∅ raySet
  have hstage_eq (i : ℕ) : stage i =
      if h : ∃ l : ℕ, ∃ v ∈ T.levelSet l, T.toORTreePoset v ∉ U i then
        some (Nat.find_spec h).choose else none := WellFounded.fix_eq Nat.lt_wfRel.wf stepFn i
  have hU_mono : Monotone U := fun i k hik _ hx ↦
    let ⟨j, hj⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hik⟩, hj⟩
  have hsome_spec {i : ℕ} {r : V} (hsr : stage i = some r) :
      T.toORTreePoset r ∉ U i ∧ ∀ v : V, T.toORTreePoset v ∉ U i → T.level r ≤ T.level v := by
    rw [hstage_eq] at hsr; split_ifs at hsr with hex
    have hspec := (Nat.find_spec hex).choose_spec; injection hsr with hr; subst hr
    exact ⟨hspec.2, fun v hv ↦ hspec.1.symm ▸ Nat.find_min' hex ⟨v, rfl, hv⟩⟩
  have hself_mem {j i : ℕ} {r : V} (hji : j < i) (hsj : stage j = some r) :
      T.toORTreePoset r ∈ U i := Set.mem_iUnion.mpr ⟨⟨j, hji⟩, by rw [hsj]; exact ⟨0, rfl⟩⟩
  have hnone_univ {i : ℕ} (hnone : stage i = none) (v : V) : T.toORTreePoset v ∈ U i := by
    rw [hstage_eq] at hnone; split_ifs at hnone with hex
    exact by_contra fun hv ↦ hex ⟨T.level v, v, rfl, hv⟩
  have hdisj {j i : ℕ} {rj ri : V} (hji : j < i) (hsj : stage j = some rj)
      (hsi : stage i = some ri) : Disjoint (raySet rj) (raySet ri) := by
    refine Set.disjoint_left.mpr ?_; rintro _ ⟨m, rfl⟩ ⟨n, heq⟩
    have hw : next^[m] rj = next^[n] ri := T.toORTreePoset.injective heq.symm
    have hri_notU := (hsome_spec hsi).1
    rcases T.isAncestor_or_isAncestor_of_isAncestor (hray_anc rj m)
      (hw ▸ hray_anc ri n) with hj_i | hi_j
    · exact hri_notU (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, by
        simpa [hsj] using hray_mem rj hj_i (hw.symm ▸ hray_anc ri n)⟩)
    · have hlt := T.level_lt_of_isAncestor_ne hi_j fun h ↦ hri_notU (h ▸ hself_mem hji hsj)
      have hle := (hsome_spec hsj).2 ri fun hmem ↦ hri_notU (hU_mono hji.le hmem); omega
  have hcov_all : (⋃ i : ℕ, (stage i).elim ∅ raySet) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun p ↦ by_contra fun hp ↦ ?_
    have hpU (i : ℕ) : p ∉ U i := fun hm ↦
      let ⟨j, hj⟩ := Set.mem_iUnion.mp hm; hp (Set.mem_iUnion.mpr ⟨j.1, hj⟩)
    have hact (i : ℕ) : ∃ r : V, stage i = some r := Option.ne_none_iff_exists'.mp fun hs ↦
      hpU i (by simpa using hnone_univ hs p.ofORTreePoset)
    let r : ℕ → {u : V // T.level u ≤ T.level p.ofORTreePoset} := fun i ↦
      ⟨(hact i).choose, (hsome_spec (hact i).choose_spec).2 p.ofORTreePoset (by simpa using hpU i)⟩
    have haux {a b : ℕ} (hab : a < b) (hv : (hact a).choose = (hact b).choose) : False :=
      (hsome_spec (hact b).choose_spec).1 (hv ▸ hself_mem hab (hact a).choose_spec)
    have hinj : Function.Injective r := fun i₁ i₂ heq ↦ by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ haux h (congrArg Subtype.val heq))
        fun h ↦ haux h (congrArg Subtype.val heq).symm
    have : Finite {u : V // T.level u ≤ T.level p.ofORTreePoset} := hT.1.finite_level_le _
    exact not_injective_infinite_finite r hinj
  have hisSome (i : ℕ) : (stage i).isSome ↔ (i : ℕ∞) < T.asympLeafCount := by
    refine ⟨fun his ↦ ?_, fun hlt ↦ by_contra fun hnot ↦ ?_⟩
    · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp his
      have hact_le (j : Fin (i + 1)) : ∃ r : V, stage j.1 = some r :=
        Option.ne_none_iff_exists'.mp fun hs ↦
          (hsome_spec hri).1 (hU_mono (Nat.lt_succ_iff.mp j.2) (hnone_univ hs ri))
      let rj : Fin (i + 1) → V := fun j ↦ (hact_le j).choose
      let H : ℕ := Finset.univ.sup fun j : Fin (i + 1) ↦ T.level (rj j)
      let hit : Fin (i + 1) → T.levelSet H := fun j ↦ ⟨next^[H - T.level (rj j)] (rj j), by
        have := Finset.le_sup (f := fun k : Fin (i + 1) ↦ T.level (rj k)) (Finset.mem_univ j)
        rw [mem_levelSet_iff, hray_lev]; omega⟩
      have haux {a b : Fin (i + 1)} (hab : a.1 < b.1) (hv : (hit a).1 = (hit b).1) : False := by
        have hm₁ : T.toORTreePoset (hit a).1 ∈ raySet (rj a) := ⟨_, rfl⟩
        have hm₂ : T.toORTreePoset (hit a).1 ∈ raySet (rj b) := by rw [hv]; exact ⟨_, rfl⟩
        exact Set.disjoint_left.mp (hdisj hab (hact_le a).choose_spec (hact_le b).choose_spec)
          hm₁ hm₂
      have hhit_inj : Function.Injective hit := fun j₁ j₂ heq ↦ by_contra fun hne ↦
        (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
          (fun h ↦ haux h (congrArg Subtype.val heq))
          fun h ↦ haux h (congrArg Subtype.val heq).symm
      have : Finite (T.levelSet H) := (hT.1.finite_levelSet H).to_subtype
      have hcard : i + 1 ≤ (T.trunc H).leafCount := by
        rw [hT.trunc_leafCount_eq H, ← Nat.card_fin (i + 1)]
        exact Nat.card_le_card_of_injective hit hhit_inj
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self i))
        ((Nat.cast_le.mpr hcard).trans (T.trunc_leafCount_le_asympLeafCount H))
    · have hnone : stage i = none := Option.not_isSome_iff_eq_none.mp hnot
      have hU_univ : U i = Set.univ := Set.eq_univ_iff_forall.mpr fun p ↦ by
        simpa using hnone_univ hnone p.ofORTreePoset
      have hle := hT.asympLeafCount_le_encard_of_chain_cover
        (C := fun j : Fin i ↦ (stage j.1).elim ∅ raySet)
        (fun j ↦ by cases stage j.1 with | none => exact fun _ hx ↦ hx.elim | some r =>
          exact (hray_chain r).isChain) hU_univ
      exact not_le_of_gt hlt (by simpa using hle)
  let C : {i : ℕ // (i : ℕ∞) < T.asympLeafCount} → Set T.ORTreePoset :=
    fun idx ↦ (stage idx.1).elim ∅ raySet
  refine ⟨C, fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((hisSome idx.1).mpr idx.2)
    simpa [C, hr] using hray_chain r
  · obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp ((hisSome idx₁.1).mpr idx₁.2)
    obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.mp ((hisSome idx₂.1).mpr idx₂.2)
    simp only [Function.onFun, C, hr₁, hr₂, Option.elim_some]
    exact (lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne)).elim
      (fun h12 ↦ hdisj h12 hr₁ hr₂) (fun h21 ↦ (hdisj h21 hr₂ hr₁).symm)
  · rw [← hcov_all]; ext p; simp only [Set.mem_iUnion, C]
    refine ⟨fun ⟨idx, hp⟩ ↦ ⟨idx.1, hp⟩, fun ⟨i, hp⟩ ↦ ?_⟩
    cases hs : stage i with
    | none => simp [hs] at hp
    | some _ => exact ⟨⟨i, (hisSome i).mp (by simp [hs])⟩, by simpa [hs] using hp⟩

/-! ### Infinite Antichains, Width Equality, and Polynomial Non-Boundedness -/

private theorem asympLeafCount_sectorTree_sectorTree {T : ORTree V} (hT : T.IsLFORITree)
    (u : V) (w : T.closedDescendants u) :
    ((T.sectorTree u).sectorTree w).asympLeafCount = (T.sectorTree w.1).asympLeafCount := by
  rw [asympLeafCount_def, asympLeafCount_def]
  refine iSup_congr fun m ↦ congrArg Nat.cast ?_
  rw [((hT.sectorTree u).sectorTree w).trunc_leafCount_eq m,
    (hT.sectorTree w.1).trunc_leafCount_eq m]
  exact Nat.card_congr
    { toFun := fun z ↦ ⟨⟨z.1.1.1, (T.sectorTree_isAncestor_iff u).mp z.1.2⟩, by
        have hz : ((T.sectorTree u).sectorTree w).level z.1 = m := z.2
        have := T.level_le_of_isAncestor w.2
        have := T.level_le_of_isAncestor ((T.sectorTree_isAncestor_iff u).mp z.1.2)
        rw [sectorTree_level, sectorTree_level, sectorTree_level] at hz
        rw [mem_levelSet_iff, sectorTree_level]; dsimp only at hz ⊢; omega⟩
      invFun := fun y ↦ ⟨⟨⟨y.1.1, T.isAncestor_trans w.2 y.1.2⟩,
          (T.sectorTree_isAncestor_iff u).mpr y.1.2⟩, by
        have hy : (T.sectorTree w.1).level y.1 = m := y.2
        have := T.level_le_of_isAncestor w.2; have := T.level_le_of_isAncestor y.1.2
        rw [sectorTree_level] at hy
        rw [mem_levelSet_iff, sectorTree_level, sectorTree_level, sectorTree_level]
        dsimp only at hy ⊢; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
private theorem exists_eq_top_of_sum_eq_top {α : Type*} {s : Finset α} {f : α → ℕ∞}
    (hsum : ∑ x ∈ s, f x = ⊤) : ∃ x ∈ s, f x = ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ENat.add_eq_top] at hsum
    exact hsum.elim (fun h ↦ ⟨a, Finset.mem_insert_self a s, h⟩) fun h ↦
      let ⟨x, hx, hfx⟩ := ih h; ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
/-- Every LFOR-`i`-tree `T` with `T.asympLeafCount = ⊤` contains a countably infinite antichain in
`T.ORTreePoset`. -/
theorem IsLFORITree.exists_infinite_antichain_of_asympLeafCount_eq_top {T : ORTree V}
    (hT : T.IsLFORITree) (htop : T.asympLeafCount = ⊤) :
    ∃ v : ℕ → V, Function.Injective v ∧ IsAntichain (· ≤ ·) (T.toORTreePoset '' Set.range v) := by
  classical
  have hroot_top : (T.sectorTree T.root).asympLeafCount = ⊤ := by
    have h0 := hT.asympLeafCount_eq_sum_levelSet 0
    have hF0 : (hT.1.finite_levelSet 0).toFinset = {T.root} := by ext x; simp
    rwa [htop, hF0, Finset.sum_singleton, eq_comm] at h0
  let State := {u : V // (T.sectorTree u).asympLeafCount = ⊤}
  have hstep_ex (s : State) : ∃ (s' : State) (v' : V), T.IsAncestor s.1 s'.1 ∧
      T.IsAncestor s.1 v' ∧ s'.1 ≠ v' ∧ T.level s'.1 = T.level v' := by
    obtain ⟨h, hh⟩ := Filter.tendsto_atTop_atTop.mp
      ((hT.sectorTree s.1).asympLeafCount_eq_top_iff.mp s.2) 2
    let F := ((hT.sectorTree s.1).1.finite_levelSet h).toFinset
    have hpart := (hT.sectorTree s.1).asympLeafCount_eq_sum_levelSet h; rw [s.2] at hpart
    obtain ⟨w₁, hw₁F, hw₁_top⟩ := exists_eq_top_of_sum_eq_top hpart.symm
    change w₁ ∈ F at hw₁F; rw [asympLeafCount_sectorTree_sectorTree hT s.1 w₁] at hw₁_top
    have hc : ((T.sectorTree s.1).trunc h).leafCount = F.card := by
      rw [(hT.sectorTree s.1).trunc_leafCount_eq h, Nat.card_congr
        (Equiv.subtypeEquivRight (q := (· ∈ F)) fun _ ↦ (Set.Finite.mem_toFinset _).symm),
        Nat.card_eq_fintype_card, Fintype.card_coe]
    have := hh h le_rfl
    obtain ⟨w₂, hw₂_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw₁F]; omega)
    obtain ⟨hw₂_ne, hw₂F⟩ := Finset.mem_erase.mp hw₂_er
    have hw₁_lev : (T.sectorTree s.1).level w₁ = h := (Set.Finite.mem_toFinset _).mp hw₁F
    have hw₂_lev : (T.sectorTree s.1).level w₂ = h := (Set.Finite.mem_toFinset _).mp hw₂F
    have hl₁ := T.sectorTree_level_add s.1 w₁; have hl₂ := T.sectorTree_level_add s.1 w₂
    exact ⟨⟨w₁.1, hw₁_top⟩, w₂.1, w₁.2, w₂.2, fun h ↦ hw₂_ne (Subtype.ext h.symm), by
      dsimp only; omega⟩
  let nextS : State → State := fun s ↦ (hstep_ex s).choose
  let st : ℕ → State := fun i ↦ nextS^[i] ⟨T.root, hroot_top⟩
  let v : ℕ → V := fun i ↦ (hstep_ex (st i)).choose_spec.choose
  have hst_step (i : ℕ) : st (i + 1) = nextS (st i) := Function.iterate_succ_apply' nextS i _
  have hanc_st {i j : ℕ} (hij : i ≤ j) : T.IsAncestor (st i).1 (st j).1 :=
    Nat.le_induction (T.isAncestor_refl _) (fun k _ ih ↦
      hst_step k ▸ T.isAncestor_trans ih (hstep_ex (st k)).choose_spec.choose_spec.1) j hij
  have hincomp {i j : ℕ} (hij : i < j) :
      v i ≠ v j ∧ ¬ T.IsAncestor (v i) (v j) ∧ ¬ T.IsAncestor (v j) (v i) := by
    have hne_sv : (nextS (st i)).1 ≠ v i := (hstep_ex (st i)).choose_spec.choose_spec.2.2.1
    have hlev_eq : T.level (nextS (st i)).1 = T.level (v i) :=
      (hstep_ex (st i)).choose_spec.choose_spec.2.2.2
    have hz : T.IsAncestor (nextS (st i)).1 (v j) := hst_step i ▸
      T.isAncestor_trans (hanc_st (Nat.succ_le_of_lt hij))
        (hstep_ex (st j)).choose_spec.choose_spec.2.1
    have hnot_1 : ¬ T.IsAncestor (v j) (v i) := fun hji ↦ by
      have := T.level_lt_of_isAncestor_ne (T.isAncestor_trans hz hji) hne_sv; omega
    have hnot_2 : ¬ T.IsAncestor (v i) (v j) := fun hij_anc ↦ by
      rcases T.isAncestor_or_isAncestor_of_isAncestor hz hij_anc with h1 | h2
      · have := T.level_lt_of_isAncestor_ne h1 hne_sv; omega
      · have := T.level_lt_of_isAncestor_ne h2 hne_sv.symm; omega
    exact ⟨fun heq ↦ hnot_2 (heq ▸ T.isAncestor_refl _), hnot_2, hnot_1⟩
  refine ⟨v, fun i j heq ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun h ↦ (hincomp h).1 heq) (fun h ↦ (hincomp h).1 heq.symm), ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩ hne hle
  exact (lt_or_gt_of_ne fun h : i = j ↦ hne (h ▸ rfl)).elim
    (fun h ↦ (hincomp h).2.2 hle) (fun h ↦ (hincomp h).2.1 hle)
/-- For every LFOR-`i`-tree `T`, `T.width` equals `T.asympLeafCount`. -/
theorem IsLFORITree.width_eq_asympLeafCount {T : ORTree V} (hT : T.IsLFORITree) :
    T.width = T.asympLeafCount := by
  by_cases htop : T.asympLeafCount = ⊤
  · obtain ⟨v, hv_inj, hanti⟩ := hT.exists_infinite_antichain_of_asympLeafCount_eq_top htop
    have hinf : (T.toORTreePoset '' Set.range v).Infinite :=
      (Set.infinite_range_of_injective hv_inj).image T.toORTreePoset.injective.injOn
    exact htop ▸ top_unique (hinf.encard_eq ▸ encard_le_posetWidth hanti)
  · refine le_antisymm ?_ hT.asympLeafCount_le_width
    obtain ⟨C, hchain, _, hcov⟩ := hT.exists_infiniteDescendingChain_decomp
    let m := T.asympLeafCount.toNat
    have hm : (m : ℕ∞) = T.asympLeafCount := ENat.natCast_toNat htop
    let C' : Fin m → Set T.ORTreePoset :=
      fun j ↦ C ⟨j.1, lt_of_lt_of_eq (Nat.cast_lt.mpr j.2) hm⟩
    have hcov' : (⋃ j, C' j) = Set.univ := by
      rw [← hcov]; ext p; simp only [Set.mem_iUnion, C']
      exact ⟨fun ⟨j, hp⟩ ↦ ⟨⟨j.1, lt_of_lt_of_eq (Nat.cast_lt.mpr j.2) hm⟩, hp⟩,
        fun ⟨x, hp⟩ ↦ ⟨⟨x.1, Nat.cast_lt.mp (lt_of_lt_of_eq x.2 hm.symm)⟩, hp⟩⟩
    simpa [hm] using T.width_le_encard_of_chain_cover (fun _ ↦ (hchain _).isChain) hcov'
/-- Every LFOR-`i`-tree `T` decomposes into pairwise disjoint infinite descending chains in
`T.ORTreePoset` indexed by `{i : ℕ // (i : ℕ∞) < T.width}`. -/
theorem IsLFORITree.exists_infiniteDescendingChain_decomp_width {T : ORTree V}
    (hT : T.IsLFORITree) :
    ∃ C : {i : ℕ // (i : ℕ∞) < T.width} → Set T.ORTreePoset,
      (∀ i, T.IsInfiniteDescendingChain (C i)) ∧ Pairwise (Disjoint on C) ∧
        (⋃ i, C i) = Set.univ := by
  rw [hT.width_eq_asympLeafCount]; exact hT.exists_infiniteDescendingChain_decomp
/-- Any chain cover `C : ι → Set T.ORTreePoset` of an LFOR-`i`-tree `T` has extended index
cardinality at least `T.width`. -/
theorem IsLFORITree.width_le_encard_of_chain_cover {T : ORTree V} (_hT : T.IsLFORITree)
    {ι : Type*} {C : ι → Set T.ORTreePoset} (hchain : ∀ i, IsChain (· ≤ ·) (C i))
    (hcov : (⋃ i, C i) = Set.univ) : T.width ≤ (Set.univ : Set ι).encard :=
  T.width_le_encard_of_chain_cover hchain hcov
/-- Among LFOR-trees, `T` is an LFOR-`i`-tree iff `T.ORTreePoset` can be covered by infinite
descending chains. -/
theorem IsLFORTree.isLFORITree_iff_exists_infiniteDescendingChain_cover {T : ORTree V}
    (hT : T.IsLFORTree) :
    T.IsLFORITree ↔ ∃ S : Set (Set T.ORTreePoset),
      (∀ C ∈ S, T.IsInfiniteDescendingChain C) ∧ ⋃₀ S = Set.univ := by
  refine ⟨fun hTi ↦ ?_, fun ⟨S, hS_chain, hS_cov⟩ ↦ ⟨hT, fun u ↦ ?_⟩⟩
  · obtain ⟨C, hchain, _, hcov⟩ := hTi.exists_infiniteDescendingChain_decomp
    exact ⟨Set.range C, by rintro _ ⟨i, rfl⟩; exact hchain i, by rwa [Set.sUnion_range]⟩
  · obtain ⟨C, hCS, huC⟩ := Set.mem_sUnion.mp (hS_cov ▸ Set.mem_univ (T.toORTreePoset u))
    obtain ⟨e⟩ := hS_chain C hCS
    let n₀ : ℕ := OrderDual.ofDual (e.symm ⟨T.toORTreePoset u, huC⟩)
    let g : ℕ → V := fun m ↦ (e (OrderDual.toDual (n₀ + m))).1.ofORTreePoset
    have hg_inj : Function.Injective g := fun m₁ m₂ h ↦ Nat.add_left_cancel
      (OrderDual.toDual.injective (e.injective (Subtype.ext (congrArg T.toORTreePoset h))))
    refine Set.infinite_of_injective_forall_mem hg_inj fun m ↦ ?_
    have hle_od : OrderDual.toDual (n₀ + m) ≤ e.symm ⟨T.toORTreePoset u, huC⟩ :=
      Nat.le_add_right n₀ m
    have hle_sub : e (OrderDual.toDual (n₀ + m)) ≤ ⟨T.toORTreePoset u, huC⟩ := by
      simpa using e.monotone hle_od
    exact hle_sub
/-- If an LFOR-`i`-tree `T` has infinite poset width `T.width = ⊤`, then for every real polynomial
`P`, `(T.trunc h).subtreeCount` is not eventually bounded above by `P.eval (h : ℝ)`. -/
theorem IsLFORITree.not_eventually_subtreeCount_le_polynomial_of_width_eq_top {T : ORTree V}
    (hT : T.IsLFORITree) (hw : T.width = ⊤) (P : Polynomial ℝ) :
    ¬ (∀ᶠ h : ℕ in Filter.atTop, ((T.trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ)) := by
  intro hev; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let d : ℕ := P.natDegree
  let M : ℝ := ∑ i ∈ Finset.range (d + 1), |P.coeff i|
  have hP_le (x : ℝ) (hx : 1 ≤ x) : P.eval x ≤ M * x ^ d := by
    rw [P.eval_eq_sum_range, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpow := pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp
    (hT.asympLeafCount_eq_top_iff.mp (hT.width_eq_asympLeafCount ▸ hw)) (d + 1)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M * 2 ^ d)
  let m : ℕ := max m₀ (max N (max k 1))
  have hm_ge : m₀ ≤ m ∧ N ≤ m ∧ k ≤ m ∧ 1 ≤ m :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hnat : m ^ (d + 1) ≤ (T.trunc (2 * m)).subtreeCount := calc
    m ^ (d + 1) ≤ (2 * m - k + 1) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * m - k + 1) ^ (T.trunc k).leafCount := Nat.pow_le_pow_right (by omega) (hk k le_rfl)
    _ ≤ (T.trunc (2 * m)).subtreeCount := hT.pow_trunc_leafCount_le_subtreeCount (by omega)
  have hm_pos : 0 < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hlow : (m : ℝ) * (m : ℝ) ^ d ≤ ((T.trunc (2 * m)).subtreeCount : ℝ) := by
    simpa [pow_succ'] using (Nat.cast_le.mpr hnat : ((m ^ (d + 1) : ℕ) : ℝ) ≤ _)
  have hhigh : P.eval ((2 * m : ℕ) : ℝ) < (m : ℝ) * (m : ℝ) ^ d := calc
    P.eval ((2 * m : ℕ) : ℝ) ≤ M * ((2 * m : ℕ) : ℝ) ^ d :=
      hP_le _ (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    _ = (M * 2 ^ d) * (m : ℝ) ^ d := by push_cast; ring
    _ < (m₀ : ℝ) * (m : ℝ) ^ d := mul_lt_mul_of_pos_right hm₀ hm_pos
    _ ≤ (m : ℝ) * (m : ℝ) ^ d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge.1) hm_pos.le
  exact not_lt_of_ge (hlow.trans (hN (2 * m) (by omega))) hhigh
/-- If an LFOR-`i`-tree `T` has `T.asympLeafCount = ⊤`, then `(T.trunc h).subtreeCount` is not
eventually bounded above by any real polynomial. -/
theorem IsLFORITree.not_eventually_subtreeCount_le_polynomial_of_asympLeafCount_eq_top
    {T : ORTree V} (hT : T.IsLFORITree) (hlam : T.asympLeafCount = ⊤) (P : Polynomial ℝ) :
    ¬ (∀ᶠ h : ℕ in Filter.atTop, ((T.trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ)) :=
  hT.not_eventually_subtreeCount_le_polynomial_of_width_eq_top
    (hT.width_eq_asympLeafCount.trans hlam) P

end InfiniteChainDecomp
end ORTree

end Papers.arxiv_2312_11379
