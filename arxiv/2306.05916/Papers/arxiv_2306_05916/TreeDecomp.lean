module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Decompositions and Reduced Subgraph Reductions

This module formalizes Definitions 1–2 and Proposition 1 (`prop:tree-decomposition-reduction`)
from Section 4.1 of Ebrahimi, Tofighi Mohammadi, and Kermani, *Differentially Private All-Pairs
Shortest Distances for Low Tree-Width Graphs* (`arXiv:2306.05916`), reusing the canonical
`PaperLib.Combinatorics.GraphMinor.Treewidth` carriers:

* `IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`, `HasTreewidthLe`, and `treewidth`:
  1:1 aliases of the canonical `PaperLib.Combinatorics.GraphMinor.Treewidth` definitions.
* `TreeDecompOn H A p`: a finite width-`≤ p` tree decomposition of a subgraph `H` supported on an
  active vertex finset `A ⊆ V`, with lossless bridges `ofIsTreeDecompositionOfWidthLe` and
  `toIsTreeDecompositionOfWidthLe`.
* `TreeDecompOn.IsReduced`, `TreeDecompOn.reduce`, and `reduced_tree_decomposition`
  (**Proposition 1**, `prop:tree-decomposition-reduction`): restriction to a subgraph `H' ≤ H` on
  `A' ⊆ A` followed by edge contraction of redundant bags yields a reduced width-`≤ p` tree
  decomposition with no bag a subset of another.
* `TreeDecompOn.IsReduced.numBags_le_card`: every reduced tree decomposition of a nonempty vertex
  set `A` has at most `|A|` bags.
* `TreeDecompOn.card_edgeFinset_le`: every graph supported on `A` admitting a width-`≤ p` tree
  decomposition has at most `p * |A|` edges.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph
open scoped BigOperators

section CanonicalAliases

/-- **Definition 1** (Tree decomposition, `main.tex:440-446`): canonical `PaperLib` definition. -/
abbrev IsTreeDecomposition := @SimpleGraph.IsTreeDecomposition

/-- Tree decomposition of width at most `k` (maximum bag size at most `k + 1`). -/
abbrev IsTreeDecompositionOfWidthLe := @SimpleGraph.IsTreeDecompositionOfWidthLe

/-- Existence of a finite tree decomposition of width at most `k`. -/
abbrev HasTreewidthLe := @SimpleGraph.HasTreewidthLe

/-- **Definition 2** (Tree-width, `main.tex:448-451`): canonical `PaperLib` treewidth. -/
noncomputable abbrev treewidth := @SimpleGraph.treewidth

end CanonicalAliases

section TreeDecompOn

variable {V : Type*}

/-- A finite width-`≤ p` tree decomposition of a subgraph `H` supported on an active vertex finset
`A : Finset V`, indexed by `Fin numBags`. -/
@[ext]
structure TreeDecompOn (H : SimpleGraph V) (A : Finset V) (p : ℕ) where
  /-- Number of bags (tree vertices). -/
  numBags : ℕ
  /-- Underlying tree on `Fin numBags`. -/
  tree : SimpleGraph (Fin numBags)
  /-- `tree` is a tree. -/
  isTree : tree.IsTree
  /-- Bag assignment `Fin numBags → Finset V`. -/
  bag : Fin numBags → Finset V
  /-- Every bag is contained in the active vertex set `A`. -/
  bag_subset : ∀ t, bag t ⊆ A
  /-- Every bag has cardinality at most `p + 1` (width at most `p`). -/
  bag_card_le : ∀ t, (bag t).card ≤ p + 1
  /-- Every active vertex appears in at least one bag. -/
  vertex_cov : ∀ v ∈ A, ∃ t, v ∈ bag t
  /-- Every edge of `H` is covered by at least one bag. -/
  edge_cov : ∀ ⦃u v : V⦄, H.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  /-- For every active vertex `v ∈ A`, the bags containing `v` induce a preconnected subtree. -/
  fiber_preconnected : ∀ v ∈ A, (tree.induce {t : Fin numBags | v ∈ bag t}).Preconnected

/-- A tree decomposition is *reduced* if no bag is a subset of another distinct bag. -/
def TreeDecompOn.IsReduced {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) : Prop :=
  ∀ t₁ t₂ : Fin D.numBags, t₁ ≠ t₂ → ¬ D.bag t₁ ⊆ D.bag t₂

/-- Every `TreeDecompOn` has at least one bag (since a tree is nonempty). -/
lemma TreeDecompOn.numBags_pos {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) : 0 < D.numBags := by
  obtain ⟨t⟩ := D.isTree.1.nonempty
  exact Fin.pos t

/-- Convert any finite `SimpleGraph.IsTreeDecompositionOfWidthLe` on `G` into a
`TreeDecompOn G Finset.univ p`. -/
noncomputable def TreeDecompOn.ofIsTreeDecompositionOfWidthLe [Fintype V]
    {I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {p : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T X p) : TreeDecompOn G Finset.univ p := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let hIso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hTD' := hTD.1.comap_treeIso hIso
  refine
    { numBags := Fintype.card I
      tree := T.comap e
      isTree := hTD'.isTree
      bag := fun t => (X (e t)).toFinset
      bag_subset := fun _ _ _ => Finset.mem_univ _
      bag_card_le := fun t => ?_
      vertex_cov := fun v _ => ?_
      edge_cov := fun u v hadj => ?_
      fiber_preconnected := fun v _ => ?_ }
  · have hfin := (hTD.2 (e t)).1
    have hcard := (hTD.2 (e t)).2
    rw [Set.ncard_eq_toFinset_card (X (e t)) hfin] at hcard
    have heq : (X (e t)).toFinset = hfin.toFinset := by ext x; simp
    rw [heq]
    exact hcard
  · obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex v
    exact ⟨t, Set.mem_toFinset.mpr ht⟩
  · obtain ⟨t, hu, hv⟩ := hTD'.exists_bag_of_adj hadj
    exact ⟨t, Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩
  · have hset : {t : Fin (Fintype.card I) | v ∈ (X (e t)).toFinset} =
        {t : Fin (Fintype.card I) | v ∈ (X ∘ hIso) t} := by
      ext t; change v ∈ (X (e t)).toFinset ↔ v ∈ X (e t); simp
    rw [hset]
    exact hTD'.preconnected_fiber v

/-- Convert a `TreeDecompOn H A p` back to `SimpleGraph.IsTreeDecompositionOfWidthLe` on the
induced subgraph `H.induce (A : Set V)`. -/
theorem TreeDecompOn.toIsTreeDecompositionOfWidthLe {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) :
    (H.induce (A : Set V)).IsTreeDecompositionOfWidthLe D.tree
      (fun t => {x : A | x.1 ∈ D.bag t}) p := by
  refine ⟨⟨D.isTree, ?_, ?_, ?_⟩, fun t => ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact D.vertex_cov x.1 x.2
  · intro u v hadj
    exact D.edge_cov hadj
  · intro x
    exact D.fiber_preconnected x.1 x.2
  · have hfin : ({x : A | x.1 ∈ D.bag t} : Set A).Finite := Set.toFinite _
    refine ⟨hfin, ?_⟩
    have hcard : ({x : A | x.1 ∈ D.bag t} : Set A).ncard ≤ (D.bag t).card := by
      classical
      have h1 : ({x : A | x.1 ∈ D.bag t} : Set A).ncard =
          (Subtype.val '' ({x : A | x.1 ∈ D.bag t} : Set A)).ncard :=
        (Set.ncard_image_of_injective _ Subtype.coe_injective).symm
      rw [h1]
      have hsub : Subtype.val '' ({x : A | x.1 ∈ D.bag t} : Set A) ⊆ (D.bag t : Set V) := by
        rintro v ⟨x, hx, rfl⟩; exact hx
      calc (Subtype.val '' ({x : A | x.1 ∈ D.bag t} : Set A)).ncard
          ≤ (D.bag t : Set V).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (D.bag t).card := Set.ncard_coe_finset (D.bag t)
    exact hcard.trans (D.bag_card_le t)

/-- Restrict a `TreeDecompOn H A p` to any subgraph `H' ≤ H` supported on `A' ⊆ A`. -/
def TreeDecompOn.restrict [DecidableEq V] {H H' : SimpleGraph V} {A A' : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (hH' : H' ≤ H) (hA' : A' ⊆ A)
    (hsupp : ∀ ⦃u v : V⦄, H'.Adj u v → u ∈ A' ∧ v ∈ A') : TreeDecompOn H' A' p where
  numBags := D.numBags
  tree := D.tree
  isTree := D.isTree
  bag := fun t => D.bag t ∩ A'
  bag_subset := fun _ => Finset.inter_subset_right
  bag_card_le := fun t => (Finset.card_le_card Finset.inter_subset_left).trans (D.bag_card_le t)
  vertex_cov := fun v hv => by
    obtain ⟨t, ht⟩ := D.vertex_cov v (hA' hv)
    exact ⟨t, Finset.mem_inter.mpr ⟨ht, hv⟩⟩
  edge_cov := fun u v hadj => by
    obtain ⟨t, hu, hv⟩ := D.edge_cov (hH' hadj)
    obtain ⟨hu', hv'⟩ := hsupp hadj
    exact ⟨t, Finset.mem_inter.mpr ⟨hu, hu'⟩, Finset.mem_inter.mpr ⟨hv, hv'⟩⟩
  fiber_preconnected := fun v hv => by
    have hset : {t : Fin D.numBags | v ∈ D.bag t ∩ A'} = {t : Fin D.numBags | v ∈ D.bag t} := by
      ext t; simp [hv]
    rw [hset]
    exact D.fiber_preconnected v (hA' hv)

/-- Running intersection property for `TreeDecompOn`: if `v ∈ bag a` and `v ∈ bag b`, then `v`
belongs to every bag along any path from `a` to `b` in `D.tree`. -/
theorem TreeDecompOn.mem_bag_of_mem_path {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) {v : V} {a b w : Fin D.numBags}
    (ha : v ∈ D.bag a) (hb : v ∈ D.bag b) {q : D.tree.Walk a b} (hq : q.IsPath)
    (hw : w ∈ q.support) : v ∈ D.bag w :=
  (D.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (D.fiber_preconnected v (D.bag_subset a ha))) ha hb hq hw

/-- If `D` is not reduced, there exists an *adjacent* pair of bags `(t₁, t₂)` in `D.tree` with
`D.bag t₁ ⊆ D.bag t₂`. -/
theorem TreeDecompOn.exists_adj_subset_of_not_isReduced {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) (hnot : ¬ D.IsReduced) :
    ∃ t₁ t₂ : Fin D.numBags, D.tree.Adj t₁ t₂ ∧ D.bag t₁ ⊆ D.bag t₂ := by
  unfold IsReduced at hnot
  push Not at hnot
  obtain ⟨t₁, t₂, hne, hsub⟩ := hnot
  obtain ⟨q, hq, _⟩ := D.isTree.existsUnique_path t₁ t₂
  cases q with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hadj _ =>
    refine ⟨t₁, u, hadj, fun v hv => ?_⟩
    exact D.mem_bag_of_mem_path hv (hsub hv) hq (by simp)

/-- Contract an edge `(t₁, t₂)` of a finite tree `T` into `t₂`, returning a graph on
`{t // t ≠ t₁}`. -/
private def contractTreeEdge {I : Type*} (T : SimpleGraph I) (t₁ t₂ : I) :
    SimpleGraph {t : I // t ≠ t₁} where
  Adj a b := a ≠ b ∧ (T.Adj a.1 b.1 ∨ (a.1 = t₂ ∧ T.Adj t₁ b.1) ∨ (b.1 = t₂ ∧ T.Adj a.1 t₁))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma contractTreeEdge_isTree {I : Type*} [Finite I]
    {T : SimpleGraph I} (hT : T.IsTree) {t₁ t₂ : I} (hadj : T.Adj t₁ t₂) :
    (contractTreeEdge T t₁ t₂).IsTree := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let T' := contractTreeEdge T t₁ t₂
  let proj : I → {t : I // t ≠ t₁} := fun t =>
    if h : t = t₁ then ⟨t₂, hadj.ne.symm⟩ else ⟨t, h⟩
  have hproj_t₁ : proj t₁ = ⟨t₂, hadj.ne.symm⟩ := by simp [proj]
  have hproj_ne : ∀ {x : I} (hx : x ≠ t₁), proj x = ⟨x, hx⟩ := fun hx => by simp [proj, hx]
  have hproj_eq : ∀ {a b : I}, proj a = proj b →
      a = b ∨ (a = t₁ ∧ b = t₂) ∨ (a = t₂ ∧ b = t₁) := by
    intro a b hab
    by_cases ha : a = t₁ <;> by_cases hb : b = t₁
    · exact Or.inl (ha.trans hb.symm)
    · rw [ha, hproj_t₁, hproj_ne hb] at hab
      exact Or.inr (Or.inl ⟨ha, (congrArg Subtype.val hab).symm⟩)
    · rw [hproj_ne ha, hb, hproj_t₁] at hab
      exact Or.inr (Or.inr ⟨congrArg Subtype.val hab, hb⟩)
    · rw [hproj_ne ha, hproj_ne hb] at hab
      exact Or.inl (congrArg Subtype.val hab)
  have hproj_step : ∀ {x y : I}, T.Adj x y → proj x = proj y ∨ T'.Adj (proj x) (proj y) := by
    intro x y hxy
    by_cases hpeq : proj x = proj y
    · exact Or.inl hpeq
    · right
      refine ⟨hpeq, ?_⟩
      by_cases hx : x = t₁
      · have hy : y ≠ t₁ := fun h => hxy.ne (hx.trans h.symm)
        rw [hx, hproj_t₁, hproj_ne hy]
        exact Or.inr (Or.inl ⟨rfl, hx ▸ hxy⟩)
      · by_cases hy : y = t₁
        · rw [hproj_ne hx, hy, hproj_t₁]
          exact Or.inr (Or.inr ⟨rfl, hy ▸ hxy⟩)
        · rw [hproj_ne hx, hproj_ne hy]
          exact Or.inl hxy
  have hproj_reach : ∀ {x y : I}, T.Reachable x y → T'.Reachable (proj x) (proj y) := by
    rintro x y ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | cons hxy _ ih =>
      rcases hproj_step hxy with heq | hadj'
      · rwa [heq]
      · exact hadj'.reachable.trans ih
  have hconn : T'.Connected :=
    { preconnected := fun a b => by
        have hr := hproj_reach (hT.1 a.1 b.1)
        rwa [hproj_ne a.2, hproj_ne b.2] at hr
      nonempty := ⟨⟨t₂, hadj.ne.symm⟩⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hno_tri : ∀ z : I, ¬ (T.Adj t₁ z ∧ T.Adj t₂ z) := by
    intro z ⟨h1, h2⟩
    have hp1 : (Walk.cons hadj Walk.nil : T.Walk t₁ t₂).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
    have hp2 : (Walk.cons h1 (Walk.cons h2.symm Walk.nil) : T.Walk t₁ t₂).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne.symm]))
        (by simp [h1.ne, hadj.ne])
    have heq := congrArg Walk.length ((hT.existsUnique_path t₁ t₂).unique hp1 hp2)
    simp at heq
  let f : Sym2 I → Sym2 {t : I // t ≠ t₁} := Sym2.map proj
  have himg : (T.edgeFinset.erase s(t₁, t₂)).image f = T'.edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_erase, mem_edgeFinset]
    constructor
    · rintro ⟨e₀, ⟨hne, he₀⟩, rfl⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        have hxy : T.Adj x y := he₀
        rcases hproj_step hxy with heq | hadj'
        · exfalso
          rcases hproj_eq heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy.ne rfl
          · exact hne rfl
          · exact hne Sym2.eq_swap
        · simpa [f] using hadj'
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he.2 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨s(a.1, b.1), ⟨?_, h1⟩, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact a.2 ha
            · exact b.2 hb
          · simp [f, hproj_ne a.2, hproj_ne b.2]
        · refine ⟨s(t₁, b.1), ⟨?_, h2⟩, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨h12, _⟩
            · exact he.1 (Subtype.ext (h1.trans hb.symm))
            · exact hadj.ne h12
          · have ha : (⟨t₂, hadj.ne.symm⟩ : {t : I // t ≠ t₁}) = a := Subtype.ext h1.symm
            simp [f, hproj_t₁, hproj_ne b.2, ha]
        · refine ⟨s(a.1, t₁), ⟨?_, h2⟩, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact a.2 ha
            · exact he.1 (Subtype.ext (ha.trans h1.symm))
          · have hb : (⟨t₂, hadj.ne.symm⟩ : {t : I // t ≠ t₁}) = b := Subtype.ext h1.symm
            simp [f, hproj_t₁, hproj_ne a.2, hb]
  have hstep_eq : ∀ {a₁ b₁ a₂ b₂ : I}, T.Adj a₁ b₁ → T.Adj a₂ b₂ →
      s(a₁, b₁) ≠ s(t₁, t₂) → proj a₁ = proj a₂ → proj b₁ = proj b₂ →
      s(a₁, b₁) = s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h1 h2 hne1 ha hb
    rcases hproj_eq ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hproj_eq hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hno_tri a₁ ⟨h1.symm, h2.symm⟩).elim
      · exact (hno_tri a₁ ⟨h2.symm, h1.symm⟩).elim
    · rcases hproj_eq hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hno_tri b₁ ⟨h1, h2⟩).elim
      · exact (h1.ne rfl).elim
      · exact (hne1 rfl).elim
    · rcases hproj_eq hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hno_tri b₁ ⟨h2, h1⟩).elim
      · exact (hne1 Sym2.eq_swap).elim
      · exact (h1.ne rfl).elim
  have hinj : Set.InjOn f (T.edgeFinset.erase s(t₁, t₂) : Set (Sym2 I)) := by
    intro e₁ he₁ e₂ he₂ hfeq
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_edgeFinset,
      Set.mem_singleton_iff] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hsym := Sym2.eq_iff.mp (show s(proj x₁, proj y₁) = s(proj x₂, proj y₂) from hfeq)
        rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hstep_eq he₁.1 he₂.1 he₁.2 hx hy
        · rw [Sym2.eq_swap (a := x₂) (b := y₂)]
          exact hstep_eq he₁.1 he₂.1.symm he₁.2 hx hy
  have hcard_e : T'.edgeFinset.card = (T.edgeFinset.erase s(t₁, t₂)).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hcard_erase : (T.edgeFinset.erase s(t₁, t₂)).card + 1 = T.edgeFinset.card :=
    Finset.card_erase_add_one (mem_edgeFinset.mpr hadj)
  have hcard_T := hT.card_edgeFinset
  have hcard_sub : Fintype.card {t : I // t ≠ t₁} + 1 = Fintype.card I := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t₁⟩
    omega
  have hcard_edgeSet : Fintype.card T'.edgeSet = T'.edgeFinset.card := by
    simp [SimpleGraph.edgeFinset]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_edgeSet]
  omega

/-- Contract an adjacent redundant bag `t₁` into `t₂` (`D.bag t₁ ⊆ D.bag t₂`), strictly reducing
`numBags` by `1`. -/
noncomputable def TreeDecompOn.contractEdge {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) {t₁ t₂ : Fin D.numBags}
    (hadj : D.tree.Adj t₁ t₂) (hsub : D.bag t₁ ⊆ D.bag t₂) :
    {D' : TreeDecompOn H A p // D'.numBags + 1 = D.numBags} := by
  classical
  let I' := {t : Fin D.numBags // t ≠ t₁}
  have hcard_I' : Fintype.card I' + 1 = D.numBags := by
    change Fintype.card {t : Fin D.numBags // t ≠ t₁} + 1 = D.numBags
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have := D.numBags_pos
    omega
  let e : Fin (Fintype.card I') ≃ I' := (Fintype.equivFin I').symm
  let T' : SimpleGraph I' := contractTreeEdge D.tree t₁ t₂
  have hT' : T'.IsTree := contractTreeEdge_isTree D.isTree hadj
  let hIso : T'.comap e ≃g T' := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let proj : Fin D.numBags → I' := fun t =>
    if h : t = t₁ then ⟨t₂, hadj.ne.symm⟩ else ⟨t, h⟩
  refine ⟨
    { numBags := Fintype.card I'
      tree := T'.comap e
      isTree := hIso.isTree_iff.mpr hT'
      bag := fun s => D.bag (e s).1
      bag_subset := fun s => D.bag_subset (e s).1
      bag_card_le := fun s => D.bag_card_le (e s).1
      vertex_cov := fun v hv => ?_
      edge_cov := fun u v huv => ?_
      fiber_preconnected := fun v hv => ?_ }, hcard_I'⟩
  · obtain ⟨t, ht⟩ := D.vertex_cov v hv
    refine ⟨e.symm (proj t), ?_⟩
    rw [e.apply_symm_apply]; dsimp [proj]
    split_ifs with h
    · subst h; exact hsub ht
    · exact ht
  · obtain ⟨t, hu, hv⟩ := D.edge_cov huv
    refine ⟨e.symm (proj t), ?_, ?_⟩
    · rw [e.apply_symm_apply]; dsimp [proj]; split_ifs with h
      · subst h; exact hsub hu
      · exact hu
    · rw [e.apply_symm_apply]; dsimp [proj]; split_ifs with h
      · subst h; exact hsub hv
      · exact hv
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    have hproj_mem : ∀ {x : Fin D.numBags}, v ∈ D.bag x → v ∈ D.bag (proj x).1 := by
      intro x hx
      dsimp [proj]
      split_ifs with h
      · subst h; exact hsub hx
      · exact hx
    have hlift : ∀ x : {t : Fin D.numBags // v ∈ D.bag t},
        e.symm (proj x.1) ∈ {s : Fin (Fintype.card I') | v ∈ D.bag (e s).1} := by
      intro x
      change v ∈ D.bag (e (e.symm (proj x.1))).1
      rw [e.apply_symm_apply]
      exact hproj_mem x.2
    have hwalk_proj : ∀ {x y : {t : Fin D.numBags // v ∈ D.bag t}},
        (D.tree.induce {t : Fin D.numBags | v ∈ D.bag t}).Walk x y →
        ((T'.comap e).induce {s : Fin (Fintype.card I') | v ∈ D.bag (e s).1}).Reachable
          ⟨e.symm (proj x.1), hlift x⟩ ⟨e.symm (proj y.1), hlift y⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x₁ y₁ _ hxy _ ih =>
        refine Reachable.trans ?_ ih
        by_cases hpeq : proj x₁.1 = proj y₁.1
        · have heq : (⟨e.symm (proj x₁.1), hlift x₁⟩ :
              {s : Fin (Fintype.card I') | v ∈ D.bag (e s).1}) =
              ⟨e.symm (proj y₁.1), hlift y₁⟩ :=
            Subtype.ext (congrArg e.symm hpeq)
          rw [heq]
        · refine Adj.reachable ?_
          change T'.Adj (e (e.symm (proj x₁.1))) (e (e.symm (proj y₁.1)))
          rw [e.apply_symm_apply, e.apply_symm_apply]
          refine ⟨hpeq, ?_⟩
          by_cases hx : x₁.1 = t₁
          · have hy : y₁.1 ≠ t₁ := fun h => hxy.ne (Subtype.ext (hx.trans h.symm))
            have hpx : proj x₁.1 = ⟨t₂, hadj.ne.symm⟩ := by simp [proj, hx]
            have hpy : proj y₁.1 = ⟨y₁.1, hy⟩ := by simp [proj, hy]
            rw [hpx, hpy]
            exact Or.inr (Or.inl ⟨rfl, hx ▸ hxy⟩)
          · by_cases hy : y₁.1 = t₁
            · have hpx : proj x₁.1 = ⟨x₁.1, hx⟩ := by simp [proj, hx]
              have hpy : proj y₁.1 = ⟨t₂, hadj.ne.symm⟩ := by simp [proj, hy]
              rw [hpx, hpy]
              exact Or.inr (Or.inr ⟨rfl, hy ▸ hxy⟩)
            · have hpx : proj x₁.1 = ⟨x₁.1, hx⟩ := by simp [proj, hx]
              have hpy : proj y₁.1 = ⟨y₁.1, hy⟩ := by simp [proj, hy]
              rw [hpx, hpy]
              exact Or.inl hxy
    obtain ⟨q⟩ := D.fiber_preconnected v hv ⟨(e a).1, ha⟩ ⟨(e b).1, hb⟩
    have hreach := hwalk_proj q
    have ha' : (⟨e.symm (proj (e a).1), hlift ⟨(e a).1, ha⟩⟩ :
        {s : Fin (Fintype.card I') | v ∈ D.bag (e s).1}) = ⟨a, ha⟩ := by
      apply Subtype.ext; simp [proj, (e a).2]
    have hb' : (⟨e.symm (proj (e b).1), hlift ⟨(e b).1, hb⟩⟩ :
        {s : Fin (Fintype.card I') | v ∈ D.bag (e s).1}) = ⟨b, hb⟩ := by
      apply Subtype.ext; simp [proj, (e b).2]
    rwa [ha', hb'] at hreach

/-- Iteratively contract redundant bags until no bag is a subset of another. -/
noncomputable def TreeDecompOn.reduce {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) :
    {D' : TreeDecompOn H A p // D'.IsReduced ∧ D'.numBags ≤ D.numBags} := by
  classical
  exact if hred : D.IsReduced then ⟨D, hred, le_rfl⟩
    else
      let hex := D.exists_adj_subset_of_not_isReduced hred
      let res := D.contractEdge hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
      have hlt : res.1.numBags < D.numBags := by omega
      let recRes := res.1.reduce
      ⟨recRes.1, recRes.2.1, recRes.2.2.trans (by omega)⟩
termination_by D.numBags

/-- **Proposition 1** (`prop:tree-decomposition-reduction`): Given a width-`≤ p` tree decomposition
of `(G, A)` and a subgraph `H` supported on `A' ⊆ A`, restricting bags to `A'` and contracting
redundant bags produces a reduced width-`≤ p` tree decomposition of `(H, A')` with no bag a subset
of another. -/
noncomputable def reduced_tree_decomposition [DecidableEq V] {G H : SimpleGraph V}
    {A A' : Finset V} {p : ℕ} (D : TreeDecompOn G A p) (hH : H ≤ G) (hA' : A' ⊆ A)
    (hsupp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ A' ∧ v ∈ A') :
    {D' : TreeDecompOn H A' p // D'.IsReduced ∧ D'.numBags ≤ D.numBags} :=
  (D.restrict hH hA' hsupp).reduce

lemma TreeDecompOn.contractEdge_bag_subset {H : SimpleGraph V} {A : Finset V} {p : ℕ}
    (D : TreeDecompOn H A p) {t₁ t₂ : Fin D.numBags}
    (hadj : D.tree.Adj t₁ t₂) (hsub : D.bag t₁ ⊆ D.bag t₂)
    (s : Fin (D.contractEdge hadj hsub).1.numBags) :
    ∃ t : Fin D.numBags, (D.contractEdge hadj hsub).1.bag s ⊆ D.bag t := by
  classical
  dsimp only [TreeDecompOn.contractEdge]
  exact ⟨_, Finset.Subset.rfl⟩

private lemma TreeDecompOn.reduce_bag_subset_aux {H : SimpleGraph V} {A : Finset V} {p : ℕ} :
    ∀ (m : ℕ) (D : TreeDecompOn H A p), D.numBags = m →
      ∀ B : Finset V, (∃ s : Fin D.reduce.1.numBags, D.reduce.1.bag s = B) →
        ∃ t : Fin D.numBags, B ⊆ D.bag t := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hm B ⟨s, hs⟩
    by_cases hred : D.IsReduced
    · have hD : D.reduce.1 = D := by rw [TreeDecompOn.reduce]; simp [hred]
      have hB : ∃ t : Fin D.numBags, D.bag t = B := by
        generalize h : D.reduce.1 = D' at s hs hD
        subst hD
        exact ⟨s, hs⟩
      obtain ⟨t, rfl⟩ := hB
      exact ⟨t, Finset.Subset.rfl⟩
    · set hex := D.exists_adj_subset_of_not_isReduced hred
      set res := D.contractEdge hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
      have hD : D.reduce.1 = res.1.reduce.1 := by
        rw [TreeDecompOn.reduce]
        simp [hred, res]
      have hB : ∃ s' : Fin res.1.reduce.1.numBags, res.1.reduce.1.bag s' = B := by
        generalize h : D.reduce.1 = D' at s hs hD
        subst hD
        exact ⟨s, hs⟩
      have hlt : res.1.numBags < m := by have := res.2; omega
      obtain ⟨t', ht'⟩ := ih res.1.numBags hlt res.1 rfl B hB
      obtain ⟨t, ht⟩ := D.contractEdge_bag_subset hex.choose_spec.choose_spec.1
        hex.choose_spec.choose_spec.2 t'
      exact ⟨t, ht'.trans ht⟩

/-- Every bag of `reduced_tree_decomposition D ...` is a subset of some bag of `D`. -/
theorem reduced_tree_decomposition_bag_subset [DecidableEq V] {G H : SimpleGraph V}
    {A A' : Finset V} {p : ℕ} (D : TreeDecompOn G A p) (hH : H ≤ G) (hA' : A' ⊆ A)
    (hsupp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ A' ∧ v ∈ A') :
    ∀ s : Fin (reduced_tree_decomposition D hH hA' hsupp).1.numBags,
      ∃ t : Fin D.numBags, (reduced_tree_decomposition D hH hA' hsupp).1.bag s ⊆ D.bag t := by
  unfold reduced_tree_decomposition
  intro s
  obtain ⟨t, ht⟩ := TreeDecompOn.reduce_bag_subset_aux _ (D.restrict hH hA' hsupp) rfl
    ((D.restrict hH hA' hsupp).reduce.1.bag s) ⟨s, rfl⟩
  exact ⟨t, ht.trans Finset.inter_subset_left⟩

private lemma not_mem_support_of_leaf {I : Type*} {T : SimpleGraph I} {ℓ u : I}
    (huniq : ∀ x : I, T.Adj ℓ x → x = u) {a b : I} (ha : a ≠ ℓ) (hb : b ≠ ℓ)
    {q : T.Walk a b} (hq : q.IsPath) : ℓ ∉ q.support := by
  classical
  intro hmem
  let q₁ := q.takeUntil ℓ hmem
  let q₂ := q.dropUntil ℓ hmem
  have hq_eq : q = q₁.append q₂ := (Walk.take_spec q hmem).symm
  have h1 : u ∈ q₁.support.dropLast := by
    cases hq1 : q₁ using Walk.concatRec with
    | Hnil => exact (ha rfl).elim
    | Hconcat r hstep =>
      have hx1 : _ = u := huniq _ hstep.symm
      rw [← hx1]
      simp [Walk.support_concat]
  have h2 : u ∈ q₂.support.tail := by
    cases hq2 : q₂ with
    | nil => exact (hb rfl).elim
    | @cons _ x₂ _ hstep _ =>
      have hx2 : x₂ = u := huniq x₂ hstep
      subst hx2; simp
  have hnodup := hq.support_nodup
  rw [hq_eq, Walk.support_append] at hnodup
  have hdisj := List.nodup_append.mp hnodup
  exact hdisj.2.2 u (List.mem_of_mem_dropLast h1) u h2 rfl

/-- Leaf existence in any finite tree on at least `2` vertices. -/
private lemma exists_leaf_of_isTree {I : Type*} [Fintype I]
    {T : SimpleGraph I} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card I) :
    ∃ ℓ u : I, ℓ ≠ u ∧ T.Adj ℓ u ∧ (∀ x : I, T.Adj ℓ x → x = u) ∧
      (T.induce {x : I | x ≠ ℓ}).IsTree := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hedge := hT.card_edgeFinset
  have hlt : ∑ v : I, T.degree v < ∑ _v : I, 2 := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨ℓ, _, hdeg_lt⟩ := Finset.exists_lt_of_sum_lt hlt
  have hdeg_pos : 0 < T.degree ℓ := by
    have hex : ∃ y : I, y ≠ ℓ := by
      by_contra h
      push Not at h
      have hsub : Subsingleton I := ⟨fun a b => (h a).trans (h b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨y, hy⟩ := hex
    obtain ⟨q⟩ := hT.1 ℓ y
    cases q with
    | nil => exact (hy rfl).elim
    | @cons _ w _ hadj _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (T.mem_neighborFinset ℓ w).mpr hadj⟩
  have hdeg_eq : (T.neighborFinset ℓ).card = 1 := by
    rw [T.card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdeg_eq
  have hadj : T.Adj ℓ u :=
    (T.mem_neighborFinset ℓ u).mp (hu_eq ▸ Finset.mem_singleton_self u)
  have huniq : ∀ x : I, T.Adj ℓ x → x = u := fun x hx =>
    Finset.mem_singleton.mp (hu_eq ▸ (T.mem_neighborFinset ℓ x).mpr hx)
  refine ⟨ℓ, u, hadj.ne, hadj, huniq, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { preconnected := fun a b => by
          obtain ⟨q, hq, _⟩ := hT.existsUnique_path a.1 b.1
          have hnot_mem := not_mem_support_of_leaf huniq a.2 b.2 hq
          exact ⟨q.induce {x : I | x ≠ ℓ} fun z hz heq => hnot_mem (heq ▸ hz)⟩
        nonempty := ⟨⟨u, hadj.ne.symm⟩⟩ }
  · intro _ c hc
    let ι : T.induce {z : I | z ≠ ℓ} →g T := ⟨Subtype.val, fun h => h⟩
    exact hT.2 _ (hc.map (f := ι) Subtype.coe_injective)

private lemma TreeDecompOn.IsReduced.numBags_le_card_aux :
    ∀ (m : ℕ) {H : SimpleGraph V} {A : Finset V} {p : ℕ} (D : TreeDecompOn H A p),
      D.numBags = m → D.IsReduced → A.Nonempty → D.numBags ≤ A.card := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ _ _ D hm _ _
    have := D.numBags_pos
    omega
  | succ m ih =>
    intro H A p D hm hred hAne
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
      omega
    · have hcard2 : 2 ≤ Fintype.card (Fin D.numBags) := by rw [Fintype.card_fin]; omega
      obtain ⟨ℓ, u, hne, _, huniq, hsubTree⟩ := exists_leaf_of_isTree D.isTree hcard2
      have hnot_sub : ¬ D.bag ℓ ⊆ D.bag u := hred ℓ u hne
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨v₀, hv₀ℓ, hv₀u⟩ := hnot_sub
      have honly : ∀ v ∈ D.bag ℓ \ D.bag u, ∀ s : Fin D.numBags, v ∈ D.bag s → s = ℓ := by
        intro v hv s hs
        rw [Finset.mem_sdiff] at hv
        by_contra hsne
        obtain ⟨q, hq, _⟩ := D.isTree.existsUnique_path ℓ s
        cases q with
        | nil => exact hsne rfl
        | @cons _ w _ hstep _ =>
          have hwu : w = u := huniq w hstep
          subst hwu
          exact hv.2 (D.mem_bag_of_mem_path hv.1 hs hq (by simp))
      let A' : Finset V := A \ (D.bag ℓ \ D.bag u)
      have hA'ne : A'.Nonempty := by
        have hbagu_ne : (D.bag u).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hred u ℓ hne.symm (hemp ▸ Finset.empty_subset _)
        obtain ⟨x, hx⟩ := hbagu_ne
        exact ⟨x, Finset.mem_sdiff.mpr ⟨D.bag_subset u hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩⟩
      let I' := {x : Fin D.numBags // x ≠ ℓ}
      have hcard_I' : Fintype.card I' = m := by
        change Fintype.card {x : Fin D.numBags // x ≠ ℓ} = m
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
      let e : Fin m ≃ I' := (Fintype.equivFinOfCardEq hcard_I').symm
      let hIso : (D.tree.induce {x : Fin D.numBags | x ≠ ℓ}).comap e ≃g
          D.tree.induce {x : Fin D.numBags | x ≠ ℓ} :=
        { toEquiv := e, map_rel_iff' := Iff.rfl }
      let D' : TreeDecompOn (⊥ : SimpleGraph V) A' p :=
        { numBags := m
          tree := (D.tree.induce {x : Fin D.numBags | x ≠ ℓ}).comap e
          isTree := hIso.isTree_iff.mpr hsubTree
          bag := fun s => D.bag (e s).1
          bag_subset := fun s v hv =>
            Finset.mem_sdiff.mpr ⟨D.bag_subset (e s).1 hv,
              fun hdiff => (e s).2 (honly v hdiff (e s).1 hv)⟩
          bag_card_le := fun s => D.bag_card_le (e s).1
          vertex_cov := fun v hv => by
            rw [Finset.mem_sdiff] at hv
            obtain ⟨t, ht⟩ := D.vertex_cov v hv.1
            by_cases htℓ : t = ℓ
            · subst htℓ
              have hvu : v ∈ D.bag u := by
                by_contra hnot
                exact hv.2 (Finset.mem_sdiff.mpr ⟨ht, hnot⟩)
              exact ⟨e.symm ⟨u, hne.symm⟩, by simpa using hvu⟩
            · exact ⟨e.symm ⟨t, htℓ⟩, by simpa using ht⟩
          edge_cov := fun _ _ h => h.elim
          fiber_preconnected := fun v hv => by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            obtain ⟨q, hq, _⟩ := D.isTree.existsUnique_path (e a).1 (e b).1
            have hnot_ℓ := not_mem_support_of_leaf huniq (e a).2 (e b).2 hq
            let q' : (D.tree.induce {x : Fin D.numBags | x ≠ ℓ}).Walk (e a) (e b) :=
              q.induce {x : Fin D.numBags | x ≠ ℓ} fun z hz heq => hnot_ℓ (heq ▸ hz)
            have hq'_mem : ∀ z ∈ q'.support, v ∈ D.bag z.1 := fun z hz => by
              apply D.mem_bag_of_mem_path ha hb hq
              have hsupp : z.1 ∈ (q'.map (Embedding.induce _).toHom).support := by
                rw [Walk.support_map]; exact List.mem_map.mpr ⟨z, hz, rfl⟩
              simpa [q'] using hsupp
            let φ : D.tree.induce {x : Fin D.numBags | x ≠ ℓ} →g
                (D.tree.induce {x : Fin D.numBags | x ≠ ℓ}).comap e :=
              ⟨e.symm, fun h => by simpa using h⟩
            let q'' : ((D.tree.induce {x : Fin D.numBags | x ≠ ℓ}).comap e).Walk a b :=
              (q'.map φ).copy (e.symm_apply_apply a) (e.symm_apply_apply b)
            refine ⟨q''.induce {s : Fin m | v ∈ D.bag (e s).1} fun s hs => ?_⟩
            dsimp only [q''] at hs
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hs
            obtain ⟨z, hz, rfl⟩ := hs
            change v ∈ D.bag (e (e.symm z)).1
            rw [e.apply_symm_apply]
            exact hq'_mem z hz }
      have hred' : D'.IsReduced := fun s₁ s₂ hsne hsub =>
        hred (e s₁).1 (e s₂).1 (fun h => hsne (e.injective (Subtype.ext h))) hsub
      have hIH : m ≤ A'.card := ih D' rfl hred' hA'ne
      have hv₀_mem : v₀ ∈ A := D.bag_subset ℓ hv₀ℓ
      have hv₀_not : v₀ ∉ A' := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨hv₀ℓ, hv₀u⟩)
      have hlt_card : A'.card < A.card :=
        Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub => hv₀_not (hsub hv₀_mem)⟩
      omega

/-- Every reduced tree decomposition of a nonempty vertex set `A` has at most `|A|` bags. -/
theorem TreeDecompOn.IsReduced.numBags_le_card {H : SimpleGraph V} {A : Finset V}
    {p : ℕ} {D : TreeDecompOn H A p} (hred : D.IsReduced) (hAne : A.Nonempty) :
    D.numBags ≤ A.card :=
  TreeDecompOn.IsReduced.numBags_le_card_aux D.numBags D rfl hred hAne

/-- Every finite graph `H` supported on `A` admitting a width-`≤ p` tree decomposition has at most
`p * |A|` edges (used in complexity analysis). -/
theorem TreeDecompOn.card_edgeFinset_le [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {A : Finset V} {p : ℕ} (D : TreeDecompOn H A p)
    (hsupp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) :
    H.edgeFinset.card ≤ p * A.card := by
  classical
  suffices h : ∀ (n : ℕ) (A : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj],
      A.card = n → (∀ ⦃u v : V⦄, H.Adj u v → u ∈ A ∧ v ∈ A) →
      Nonempty (TreeDecompOn H A p) → H.edgeFinset.card ≤ p * A.card by
    exact h A.card A H rfl hsupp ⟨D⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A H _ hcard hsupp ⟨D⟩
    by_cases hAne : A.Nonempty
    · obtain ⟨Dr, hred, _⟩ := D.reduce
      by_cases h1 : Dr.numBags ≤ 1
      · have hbag0 : A ⊆ Dr.bag ⟨0, Dr.numBags_pos⟩ := by
          intro v hv
          obtain ⟨t, ht⟩ := Dr.vertex_cov v hv
          have ht0 : t = ⟨0, Dr.numBags_pos⟩ := Fin.ext (by omega)
          exact ht0 ▸ ht
        have hA_le : A.card ≤ p + 1 :=
          (Finset.card_le_card hbag0).trans (Dr.bag_card_le ⟨0, Dr.numBags_pos⟩)
        have hdeg : ∀ v : V, H.degree v ≤ if v ∈ A then p else 0 := by
          intro v
          rw [← H.card_neighborFinset_eq_degree]
          split_ifs with hv
          · have hsub : H.neighborFinset v ⊆ A.erase v := by
              intro w hw
              rw [H.mem_neighborFinset] at hw
              exact Finset.mem_erase.mpr ⟨hw.ne.symm, (hsupp hw).2⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hv] at hle
            omega
          · have hemp : H.neighborFinset v = ∅ := by
              ext w; simp only [H.mem_neighborFinset, Finset.notMem_empty, iff_false]
              exact fun hw => hv (hsupp hw).1
            simp [hemp]
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
        have hbound : ∑ v : V, H.degree v ≤ p * A.card := by
          calc ∑ v : V, H.degree v
              ≤ ∑ v : V, (if v ∈ A then p else 0) := Finset.sum_le_sum fun v _ => hdeg v
            _ = ∑ _v ∈ A, p := by simp
            _ = p * A.card := by simp [mul_comm]
        omega
      · have hcard2 : 2 ≤ Fintype.card (Fin Dr.numBags) := by rw [Fintype.card_fin]; omega
        obtain ⟨ℓ, u, hne, _, huniq, _⟩ := exists_leaf_of_isTree Dr.isTree hcard2
        have hnot_sub : ¬ Dr.bag ℓ ⊆ Dr.bag u := hred ℓ u hne
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨v₀, hv₀ℓ, hv₀u⟩ := hnot_sub
        have hv₀A : v₀ ∈ A := Dr.bag_subset ℓ hv₀ℓ
        have honly : ∀ s : Fin Dr.numBags, v₀ ∈ Dr.bag s → s = ℓ := by
          intro s hs
          by_contra hsne
          obtain ⟨q, hq, _⟩ := Dr.isTree.existsUnique_path ℓ s
          cases q with
          | nil => exact hsne rfl
          | @cons _ w _ hstep _ =>
            have hwu : w = u := huniq w hstep
            subst hwu
            exact hv₀u (Dr.mem_bag_of_mem_path hv₀ℓ hs hq (by simp))
        have hdeg_v₀ : H.degree v₀ ≤ p := by
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : H.neighborFinset v₀ ⊆ (Dr.bag ℓ).erase v₀ := by
            intro w hw
            rw [H.mem_neighborFinset] at hw
            obtain ⟨t, ht1, ht2⟩ := Dr.edge_cov hw
            have htℓ : t = ℓ := honly t ht1
            exact Finset.mem_erase.mpr ⟨hw.ne.symm, htℓ ▸ ht2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv₀ℓ] at hle
          have h2 := Dr.bag_card_le ℓ
          omega
        let A' : Finset V := A.erase v₀
        let H' : SimpleGraph V :=
          { Adj := fun x y => H.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀
            symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
            loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
        have hH'_le : H' ≤ H := fun _ _ h => h.1
        have hH'_supp : ∀ ⦃x y : V⦄, H'.Adj x y → x ∈ A' ∧ y ∈ A' := by
          intro x y hxy
          have h1 := hsupp hxy.1
          exact ⟨Finset.mem_erase.mpr ⟨hxy.2.1, h1.1⟩, Finset.mem_erase.mpr ⟨hxy.2.2, h1.2⟩⟩
        have hA'_card : A'.card < n := by
          rw [Finset.card_erase_of_mem hv₀A, ← hcard]
          have := Finset.card_pos.mpr hAne
          omega
        have hIH := ih A'.card hA'_card A' H' rfl hH'_supp
          ⟨Dr.restrict hH'_le (Finset.erase_subset v₀ A) hH'_supp⟩
        have hedge_split : H.edgeFinset.card ≤ H'.edgeFinset.card + H.degree v₀ := by
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : H.edgeFinset ⊆
              H'.edgeFinset ∪ (H.neighborFinset v₀).image (fun w => s(v₀, w)) := by
            intro e he
            rw [mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ x y =>
              by_cases hx : x = v₀
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨y, (H.mem_neighborFinset v₀ y).mpr (hx ▸ he), by rw [hx]⟩)
              · by_cases hy : y = v₀
                · exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨x, (H.mem_neighborFinset v₀ x).mpr (hy ▸ he.symm),
                      by rw [hy, Sym2.eq_swap]⟩)
                · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨he, hx, hy⟩)
          calc H.edgeFinset.card
              ≤ (H'.edgeFinset ∪ (H.neighborFinset v₀).image (fun w => s(v₀, w))).card :=
                Finset.card_le_card hsub
            _ ≤ H'.edgeFinset.card + ((H.neighborFinset v₀).image (fun w => s(v₀, w))).card :=
                Finset.card_union_le _ _
            _ ≤ H'.edgeFinset.card + (H.neighborFinset v₀).card :=
                Nat.add_le_add_left Finset.card_image_le _
        have hA_eq : A'.card + 1 = A.card := Finset.card_erase_add_one hv₀A
        have hmul : p * A'.card + p = p * A.card := by rw [← hA_eq]; ring
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hemp : H.edgeFinset = ∅ := by
        ext e; simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ x y => exact fun h => by have := (hsupp h).1; simp [hAne] at this
      simp [hemp]

end TreeDecompOn

end Papers.arxiv_2306_05916
