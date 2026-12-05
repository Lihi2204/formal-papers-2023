module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2305_03157.MultisetGenerating

/-!
# Unlabeled Rooted Trees, Multiset Decomposition, Root-Edge Joining, and $S$-Trees

Formalization of isomorphism classes of finite vertex-rooted trees, their recursive decomposition
into multisets of rooted subtrees, joining and splitting of rooted trees across a bridge edge, and
the degree/child theory of $S$-trees from Ira M. Gessel,
*Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees* (`arXiv:2305.03157v1`).

## Main declarations
- `Papers.arxiv_2305_03157.unlabeledRootedTreeSetoid`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.toUnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.toUnlabeledRootedTree_eq_iff`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.ind`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.size`,
  `Papers.arxiv_2305_03157.size_toUnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.size_pos`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_unlabeledRootedTree_size`: unlabeled finite
  vertex-rooted trees, universal quotient constructor, isomorphism characterization, vertex-count
  size, positivity, and finiteness of size fibers.
- `Papers.arxiv_2305_03157.graftRootedTrees`,
  `Papers.arxiv_2305_03157.isTree_graftRootedTrees`,
  `Papers.arxiv_2305_03157.graftChildrenEquiv`,
  `Papers.arxiv_2305_03157.graftSectorIso`,
  `Papers.arxiv_2305_03157.graftRootedTreesIso`,
  `Papers.arxiv_2305_03157.graftSectorSubtreesIso`: grafting an indexed family of rooted trees
  onto a fresh root `none`, recovery of input trees as sector subtrees, and canonical
  reconstruction of any rooted tree from its first-level sector subtrees.
- `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivMultiset`,
  `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivUnitProdMultiset`,
  `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree_childrenFinset`,
  `Papers.arxiv_2305_03157.size_eq_one_add_multisetSize_decomp`,
  `Papers.arxiv_2305_03157.figFourTree`,
  `Papers.arxiv_2305_03157.isTree_figFourTree`,
  `Papers.arxiv_2305_03157.map_size_unlabeledRootedTreeEquivMultiset_figFourTree`: size-preserving
  multiset decomposition of unlabeled rooted trees and verification on the $7$-vertex rooted tree
  example.
- `Papers.arxiv_2305_03157.joinRootedTrees`,
  `Papers.arxiv_2305_03157.isTree_joinRootedTrees`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inl_root`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inr_root`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inl_of_ne`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inr_of_ne`,
  `Papers.arxiv_2305_03157.joinRootedTreesSymmIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesIso`,
  `Papers.arxiv_2305_03157.joinSplitSideIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesSplitLeftIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesSplitRightIso`,
  `Papers.arxiv_2305_03157.nonempty_treeRootedIso_of_joinRootedTrees_iso`,
  `Papers.arxiv_2305_03157.nonempty_treeRootedIso_of_joinRootedTrees_bridge_eq`: joining two
  rooted trees by an edge between their roots, degree formulas, and round-trip duality with
  `SimpleGraph.IsTree.splitSide`.
- `Papers.arxiv_2305_03157.card_childrenFinset_self`,
  `Papers.arxiv_2305_03157.card_childrenFinset_add_one_eq_degree`,
  `Papers.arxiv_2305_03157.IsSTree`,
  `Papers.arxiv_2305_03157.isSTree_iff_card_childrenFinset_ne_one`,
  `Papers.arxiv_2305_03157.isSTree_iff_degree`,
  `Papers.arxiv_2305_03157.treeRootedIso_isSTree_iff`,
  `Papers.arxiv_2305_03157.isSTree_iff_root_and_sectors`,
  `Papers.arxiv_2305_03157.forall_degree_ne_two_joinRootedTrees_iff`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.IsSTree`,
  `Papers.arxiv_2305_03157.UnlabeledSTree`,
  `Papers.arxiv_2305_03157.unlabeledSTreeEquivMultiset`,
  `Papers.arxiv_2305_03157.size_eq_one_add_multisetSize_unlabeledSTree`: child-count vs degree
  formulas, characterizations of $S$-trees, preservation under root-edge joining into
  homeomorphically irreducible trees, and the size-preserving multiset bijection for unlabeled
  $S$-trees.

## Source correspondence
Source file: `hunting-5-2-23-for_arXiv.tex` (`arXiv:2305.03157v1`):
- Section 2.1 (`\label{s-rooted}`, lines 233–242, vertex-rooted trees and unlabeled isomorphism
  classes): `Papers.arxiv_2305_03157.unlabeledRootedTreeSetoid`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.toUnlabeledRootedTree`,
  `Papers.arxiv_2305_03157.toUnlabeledRootedTree_eq_iff`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.ind`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.size`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.size_pos`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_unlabeledRootedTree_size`.
- Section 2.1 (lines 243–294) and Figure 4 (`\label{f-rtree-dec}`, lines 247–288, root-removal
  decomposition into a multiset of rooted subtrees): `Papers.arxiv_2305_03157.graftRootedTrees`,
  `Papers.arxiv_2305_03157.isTree_graftRootedTrees`,
  `Papers.arxiv_2305_03157.graftSectorIso`,
  `Papers.arxiv_2305_03157.graftSectorSubtreesIso`,
  `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivMultiset`,
  `Papers.arxiv_2305_03157.unlabeledRootedTreeEquivUnitProdMultiset`,
  `Papers.arxiv_2305_03157.size_eq_one_add_multisetSize_decomp`,
  `Papers.arxiv_2305_03157.figFourTree`,
  `Papers.arxiv_2305_03157.isTree_figFourTree`,
  `Papers.arxiv_2305_03157.map_size_unlabeledRootedTreeEquivMultiset_figFourTree`.
- Section 4.2 (lines 523–531) and Section 5 (lines 590–599, splitting an edge-rooted or
  vertex-edge-rooted tree at its root edge and joining two rooted trees by an edge between their
  roots): `Papers.arxiv_2305_03157.joinRootedTrees`,
  `Papers.arxiv_2305_03157.isTree_joinRootedTrees`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inl_root`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inr_root`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inl_of_ne`,
  `Papers.arxiv_2305_03157.degree_joinRootedTrees_inr_of_ne`,
  `Papers.arxiv_2305_03157.joinRootedTreesSymmIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesIso`,
  `Papers.arxiv_2305_03157.joinSplitSideIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesSplitLeftIso`,
  `Papers.arxiv_2305_03157.joinRootedTreesSplitRightIso`,
  `Papers.arxiv_2305_03157.nonempty_treeRootedIso_of_joinRootedTrees_iso`,
  `Papers.arxiv_2305_03157.nonempty_treeRootedIso_of_joinRootedTrees_bridge_eq`,
  `Papers.arxiv_2305_03157.forall_degree_ne_two_joinRootedTrees_iff`.
- Section 5 (lines 553–566 and 583–588, children vs degree and $S$-trees):
  `Papers.arxiv_2305_03157.card_childrenFinset_self`,
  `Papers.arxiv_2305_03157.card_childrenFinset_add_one_eq_degree`,
  `Papers.arxiv_2305_03157.IsSTree`,
  `Papers.arxiv_2305_03157.isSTree_iff_card_childrenFinset_ne_one`,
  `Papers.arxiv_2305_03157.isSTree_iff_degree`,
  `Papers.arxiv_2305_03157.treeRootedIso_isSTree_iff`,
  `Papers.arxiv_2305_03157.isSTree_iff_root_and_sectors`,
  `Papers.arxiv_2305_03157.UnlabeledRootedTree.IsSTree`,
  `Papers.arxiv_2305_03157.UnlabeledSTree`,
  `Papers.arxiv_2305_03157.unlabeledSTreeEquivMultiset`,
  `Papers.arxiv_2305_03157.size_eq_one_add_multisetSize_unlabeledSTree`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open SimpleGraph

/-! ### 1. Unlabeled Finite Vertex-Rooted Trees -/

section UnlabeledRootedTree
/-- Setoid on finite `Fin n`-labeled vertex-rooted trees identifying pairs related by a rooted tree
isomorphism `TreeRootedIso`. -/
def unlabeledRootedTreeSetoid :
    Setoid (Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) where
  r x y := Nonempty (TreeRootedIso x.2.2 x.2.1.2 y.2.2 y.2.1.2)
  iseqv :=
    { refl := fun x ↦ ⟨TreeRootedIso.refl x.2.2 x.2.1.2⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }
@[simp, grind =] theorem unlabeledRootedTreeSetoid_rel_iff
    {x y : Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}} :
    unlabeledRootedTreeSetoid x y ↔ Nonempty (TreeRootedIso x.2.2 x.2.1.2 y.2.2 y.2.1.2) := Iff.rfl
/-- The type of **unlabeled finite vertex-rooted trees**, defined as isomorphism classes of finite
vertex-rooted trees on canonical `Fin n` carriers. -/
abbrev UnlabeledRootedTree : Type := Quotient unlabeledRootedTreeSetoid
/-- Map any finite vertex-rooted tree `(T, o)` (in an arbitrary universe) to its unlabeled
rooted-isomorphism class in `UnlabeledRootedTree`. -/
noncomputable def toUnlabeledRootedTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : UnlabeledRootedTree :=
  Quotient.mk unlabeledRootedTreeSetoid
    ⟨Nat.card V, ⟨(T.comap (Finite.equivFin V).symm, Finite.equivFin V o),
      (Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT⟩⟩
private noncomputable def isoFinRep {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    TreeRootedIso hT o ((Iso.comap (Finite.equivFin V).symm T).isTree_iff.mpr hT)
      (Finite.equivFin V o) :=
  ⟨(Iso.comap (Finite.equivFin V).symm T).symm, rfl⟩
private theorem quotient_mk_eq_toUnlabeledRootedTree
    (x : Σ n : ℕ, {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}) :
    Quotient.mk unlabeledRootedTreeSetoid x = toUnlabeledRootedTree x.2.2 x.2.1.2 :=
  Quotient.sound ⟨isoFinRep x.2.2 x.2.1.2⟩
/-- Two finite vertex-rooted trees (over arbitrary finite vertex types) determine the same
`UnlabeledRootedTree` if and only if they are isomorphic as rooted trees via `TreeRootedIso`. -/
theorem toUnlabeledRootedTree_eq_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree}
    {o₁ : V₁} {o₂ : V₂} :
    toUnlabeledRootedTree hT₁ o₁ = toUnlabeledRootedTree hT₂ o₂ ↔
      Nonempty (TreeRootedIso hT₁ o₁ hT₂ o₂) := by
  rw [toUnlabeledRootedTree, toUnlabeledRootedTree, Quotient.eq,
    unlabeledRootedTreeSetoid_rel_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(isoFinRep hT₁ o₁).trans (e.trans (isoFinRep hT₂ o₂).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(isoFinRep hT₁ o₁).symm.trans (e.trans (isoFinRep hT₂ o₂))⟩⟩
/-- Induction principle for `UnlabeledRootedTree`: to prove a property for all unlabeled rooted
trees, it suffices to prove it for `toUnlabeledRootedTree hT o` on every `Fin n`. -/
@[elab_as_elim]
theorem UnlabeledRootedTree.ind {motive : UnlabeledRootedTree → Prop}
    (mk : ∀ {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
      motive (toUnlabeledRootedTree hT o))
    (t : UnlabeledRootedTree) : motive t :=
  Quotient.inductionOn t fun x ↦
    quotient_mk_eq_toUnlabeledRootedTree x ▸ mk x.2.1.1 x.2.2 x.2.1.2
/-- Every unlabeled rooted tree is represented by some finite rooted tree on `Fin n`. -/
theorem UnlabeledRootedTree.exists_rep (t : UnlabeledRootedTree) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
      toUnlabeledRootedTree hT o = t :=
  UnlabeledRootedTree.ind (fun T hT o ↦ ⟨_, T, hT, o, rfl⟩) t
/-- The **size** (number of vertices) of an unlabeled rooted tree. -/
def UnlabeledRootedTree.size : UnlabeledRootedTree → ℕ :=
  Quotient.lift (fun x ↦ x.1) fun _ _ ⟨e⟩ ↦ by
    simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv
/-- Definitional unfolding of `UnlabeledRootedTree.size`. -/
theorem UnlabeledRootedTree.size_def (t : UnlabeledRootedTree) :
    t.size = Quotient.lift (s := unlabeledRootedTreeSetoid) (fun x ↦ x.1)
      (fun _ _ ⟨e⟩ ↦ by simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv) t := rfl
@[simp, grind =] theorem size_toUnlabeledRootedTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : (toUnlabeledRootedTree hT o).size = Nat.card V := rfl
/-- Every unlabeled vertex-rooted tree has at least one vertex (its root). -/
theorem UnlabeledRootedTree.size_pos (t : UnlabeledRootedTree) : 0 < t.size := by
  induction t using UnlabeledRootedTree.ind with
  | mk _ hT o => have : Nonempty _ := ⟨o⟩; rw [size_toUnlabeledRootedTree]; exact Nat.card_pos
/-- For every $n \in \mathbb{N}$, there are only finitely many unlabeled rooted trees of size
$n$. -/
theorem hasFiniteSizeFibers_unlabeledRootedTree_size :
    HasFiniteSizeFibers UnlabeledRootedTree.size := fun n ↦ by
  let Ψ : {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree} → UnlabeledRootedTree :=
    fun p ↦ Quotient.mk unlabeledRootedTreeSetoid ⟨n, p⟩
  refine (Set.finite_range Ψ).subset fun t ht ↦ ?_
  obtain ⟨⟨m, p⟩, rfl⟩ := Quotient.exists_rep t
  obtain rfl : m = n := ht; exact ⟨p, rfl⟩

end UnlabeledRootedTree

/-! ### 2. Grafting Rooted Trees and the Multiset Decomposition -/

section Grafting

variable {ι : Type*} {V : ι → Type*}
/-- Graft an indexed family of rooted graphs `(G i, r i)` onto a fresh root `none`, joining `none`
to `some ⟨i, r i⟩` for each `i : ι` and keeping each `G i` intact on `some ⟨i, ·⟩`. -/
def graftRootedTrees (G : ∀ i : ι, SimpleGraph (V i)) (r : ∀ i : ι, V i) :
    SimpleGraph (Option (Σ i : ι, V i)) where
  Adj
    | none, none => False | none, some x => x.2 = r x.1 | some x, none => x.2 = r x.1
    | some x, some y => ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨fun a b hab ↦ by
    rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
    · exact hab
    · exact hab
    · exact hab
    · obtain ⟨hij, hadj⟩ := hab; dsimp at hij hadj; subst hij; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun
    | none => id
    | some ⟨i, u⟩ => fun ⟨h, hadj⟩ ↦ by cases h; exact (G i).loopless.irrefl u hadj⟩
/-- Definitional unfolding of adjacency in `graftRootedTrees`. -/
theorem graftRootedTrees_def (G : ∀ i : ι, SimpleGraph (V i)) (r : ∀ i : ι, V i)
    (a b : Option (Σ i : ι, V i)) :
    (graftRootedTrees G r).Adj a b ↔ match a, b with
      | none, none => False | none, some x => x.2 = r x.1 | some x, none => x.2 = r x.1
      | some x, some y => ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2 := Iff.rfl
/-- Decidability of adjacency in `graftRootedTrees`. -/
instance instDecidableRelGraftRootedTreesAdj (G : ∀ i : ι, SimpleGraph (V i))
    [DecidableEq ι] [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (G i).Adj] (r : ∀ i : ι, V i) :
    DecidableRel (graftRootedTrees G r).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [graftRootedTrees] <;> infer_instance
/-- The fresh root `none` is not adjacent to itself in `graftRootedTrees`. -/
theorem graftRootedTrees_adj_none_none (G : ∀ i : ι, SimpleGraph (V i))
    (r : ∀ i : ι, V i) : ¬(graftRootedTrees G r).Adj none none := id
@[simp, grind =] theorem graftRootedTrees_adj_none_some (G : ∀ i : ι, SimpleGraph (V i))
    (r : ∀ i : ι, V i) (x : Σ i : ι, V i) :
    (graftRootedTrees G r).Adj none (some x) ↔ x.2 = r x.1 := Iff.rfl
@[simp, grind =] theorem graftRootedTrees_adj_some_none (G : ∀ i : ι, SimpleGraph (V i))
    (r : ∀ i : ι, V i) (x : Σ i : ι, V i) :
    (graftRootedTrees G r).Adj (some x) none ↔ x.2 = r x.1 := Iff.rfl
@[simp, grind =] theorem graftRootedTrees_adj_some_some (G : ∀ i : ι, SimpleGraph (V i))
    (r : ∀ i : ι, V i) (x y : Σ i : ι, V i) :
    (graftRootedTrees G r).Adj (some x) (some y) ↔
      ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2 := Iff.rfl
/-- Adjacency inside the `i`-th grafted component agrees with `(G i).Adj`. -/
@[grind =] theorem graftRootedTrees_adj_some_some_same (G : ∀ i : ι, SimpleGraph (V i))
    (r : ∀ i : ι, V i) (i : ι) (u v : V i) :
    (graftRootedTrees G r).Adj (some ⟨i, u⟩) (some ⟨i, v⟩) ↔ (G i).Adj u v :=
  ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩
private def graftFiberEmbedding (G : ∀ i : ι, SimpleGraph (V i)) (r : ∀ i : ι, V i) (i : ι) :
    G i ↪g graftRootedTrees G r where
  toFun v := some ⟨i, v⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
  map_rel_iff' := graftRootedTrees_adj_some_some_same G r i _ _
/-- Grafting any family of trees `(G i, r i)` onto a fresh root `none` produces a tree. -/
theorem isTree_graftRootedTrees {G : ∀ i : ι, SimpleGraph (V i)}
    (hG : ∀ i : ι, (G i).IsTree) (r : ∀ i : ι, V i) : (graftRootedTrees G r).IsTree := by
  classical
  let H := graftRootedTrees G r
  have hreach : ∀ z : Option (Σ i : ι, V i), H.Reachable none z := fun
    | none => Reachable.rfl
    | some ⟨i, v⟩ => (show H.Adj none (some ⟨i, r i⟩) from rfl).reachable.trans
        (((hG i).connected (r i) v).map (graftFiberEmbedding G r i).toHom)
  have hbr_root : ∀ i : ι, H.IsBridge s(none, some ⟨i, r i⟩) := fun i ↦ by
    rw [isBridge_iff]; rintro ⟨p⟩
    let col : Option (Σ j : ι, V j) → Bool := fun | none => false | some ⟨j, _⟩ => decide (j = i)
    have hpres : ∀ {a b} (q : (H.deleteEdges {s(none, some ⟨i, r i⟩)}).Walk a b),
        col a = col b := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        refine Eq.trans ?_ ih; rw [deleteEdges_adj] at hab
        rcases a with _ | ⟨j, u⟩ <;> rcases b with _ | ⟨k, v⟩
        · exact hab.1.elim
        · dsimp [col]; by_cases hki : k = i
          · subst hki; have hv : v = r k := hab.1; subst hv
            exact (hab.2 (Set.mem_singleton _)).elim
          · exact (decide_eq_false hki).symm
        · dsimp [col]; by_cases hji : j = i
          · subst hji; have hu : u = r j := hab.1; subst hu
            exact (hab.2 (by simp [Sym2.eq_swap])).elim
          · exact decide_eq_false hji
        · obtain ⟨hjk, -⟩ := hab.1; dsimp at hjk; subst hjk; rfl
    have hcontra := hpres p; simp [col] at hcontra
  have hbr_fiber : ∀ (i : ι) {u v : V i}, (G i).Adj u v →
      H.IsBridge s(some ⟨i, u⟩, some ⟨i, v⟩) := fun i {u v} huv ↦ by
    rw [isBridge_iff]; rintro ⟨p⟩
    let ret : Option (Σ j : ι, V j) → V i := fun
      | none => r i | some ⟨j, w⟩ => if h : j = i then h ▸ w else r i
    have hproj : ∀ {a b} (q : (H.deleteEdges {s(some ⟨i, u⟩, some ⟨i, v⟩)}).Walk a b),
        ((G i).deleteEdges {s(u, v)}).Reachable (ret a) (ret b) := fun q ↦ by
      induction q with
      | nil => exact Reachable.rfl
      | @cons a b _ hab _ ih =>
        refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hab
        rcases a with _ | ⟨j, x⟩ <;> rcases b with _ | ⟨k, y⟩
        · exact hab.1.elim
        · have hy : y = r k := hab.1; subst hy; dsimp [ret]; split_ifs with hki
          · subst hki; exact Reachable.rfl
          · exact Reachable.rfl
        · have hx : x = r j := hab.1; subst hx; dsimp [ret]; split_ifs with hji
          · subst hji; exact Reachable.rfl
          · exact Reachable.rfl
        · obtain ⟨hjk, hxy⟩ := hab.1; dsimp at hjk hxy; subst hjk
          dsimp [ret]; split_ifs with hji
          · subst hji; refine Adj.reachable (deleteEdges_adj.mpr ⟨hxy, fun hmem ↦ hab.2 ?_⟩)
            rw [Set.mem_singleton_iff] at hmem ⊢
            exact congrArg (Sym2.map (graftFiberEmbedding G r j)) hmem
          · exact Reachable.rfl
    have hreach_uv : ((G i).deleteEdges {s(u, v)}).Reachable u v := by simpa [ret] using hproj p
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (hG i).isAcyclic huv) hreach_uv
  refine ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
  · exact hab.elim
  · have hv : v = r j := hab; subst hv; exact hbr_root j
  · have hu : u = r i := hab; subst hu; rw [Sym2.eq_swap]; exact hbr_root i
  · obtain ⟨hij, huv⟩ := hab; dsimp at hij huv; subst hij; exact hbr_fiber i huv
/-- Equivalence between `ι` and the first-level children of `none` in `graftRootedTrees G r`. -/
def graftChildrenEquiv {G : ∀ i : ι, SimpleGraph (V i)} (hG : ∀ i : ι, (G i).IsTree)
    (r : ∀ i : ι, V i) : ι ≃ (isTree_graftRootedTrees hG r).children none none where
  toFun i := ⟨some ⟨i, r i⟩, ⟨rfl, (isTree_graftRootedTrees hG r).isAncestor_root _ _⟩⟩
  invFun | ⟨none, hc⟩ => hc.1.elim | ⟨some x, _⟩ => x.1
  left_inv _ := rfl
  right_inv
    | ⟨none, hc⟩ => hc.1.elim
    | ⟨some ⟨i, v⟩, hc⟩ => by have hv : v = r i := hc.1; subst hv; rfl
@[simp, grind =] theorem graftChildrenEquiv_apply_val {G : ∀ i : ι, SimpleGraph (V i)}
    (hG : ∀ i : ι, (G i).IsTree) (r : ∀ i : ι, V i) (i : ι) :
    ((graftChildrenEquiv hG r i : (isTree_graftRootedTrees hG r).children none none) :
      Option (Σ j : ι, V j)) = some ⟨i, r i⟩ := rfl
/-- Characterization of the sector below `some ⟨i, r i⟩` in `(graftRootedTrees G r, none)`. -/
theorem mem_sector_graftRootedTrees {G : ∀ i : ι, SimpleGraph (V i)}
    (hG : ∀ i : ι, (G i).IsTree) (r : ∀ i : ι, V i) (i : ι) (z : Option (Σ j : ι, V j)) :
    z ∈ (isTree_graftRootedTrees hG r).sector none (some ⟨i, r i⟩) ↔
      ∃ v : V i, z = some ⟨i, v⟩ := by
  let hH := isTree_graftRootedTrees hG r
  have hmem_fiber : ∀ (j : ι) (v : V j), some ⟨j, v⟩ ∈ hH.sector none (some ⟨j, r j⟩) := by
    intro j v
    let φ := graftFiberEmbedding G r j
    let p := ((hG j).uniquePath (r j) v).map φ.toHom
    have hp_path : p.IsPath := ((hG j).uniquePath_isPath (r j) v).map φ.injective
    have hnone : none ∉ p.support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨_, -, h⟩; cases h
    have hadj : (graftRootedTrees G r).Adj none (φ.toHom (r j)) := rfl
    have hcons : (Walk.cons hadj p).IsPath := Walk.IsPath.cons hp_path hnone
    have hmem : φ.toHom (r j) ∈ (hH.uniquePath none (φ.toHom v)).support := by
      rw [← hH.uniquePath_eq_of_isPath hcons, Walk.support_cons, List.mem_cons]
      exact Or.inr p.start_mem_support
    exact hmem
  refine ⟨fun hz ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ hmem_fiber i v⟩
  rcases z with _ | ⟨j, v⟩
  · exact (Option.some_ne_none _ (hH.isAncestor_root_iff.mp hz)).elim
  · by_cases hji : j = i
    · subst hji; exact ⟨v, rfl⟩
    · have hc_i : hH.IsChild none none (some ⟨i, r i⟩) := ⟨rfl, hH.isAncestor_root _ _⟩
      have hc_j : hH.IsChild none none (some ⟨j, r j⟩) := ⟨rfl, hH.isAncestor_root _ _⟩
      have hne : (some ⟨i, r i⟩ : Option (Σ k, V k)) ≠ some ⟨j, r j⟩ := fun h ↦
        hji (Sigma.mk.inj (Option.some.inj h)).1.symm
      exact (Set.disjoint_left.mp (hH.disjoint_sector_of_isChild_ne hc_i hc_j hne) hz
        (hmem_fiber j v)).elim
/-- Canonical `TreeRootedIso` identifying `(G i, r i)` with the sector subtree at `some ⟨i, r i⟩`
in `(graftRootedTrees G r, none)`. -/
def graftSectorIso {G : ∀ i : ι, SimpleGraph (V i)} (hG : ∀ i : ι, (G i).IsTree)
    (r : ∀ i : ι, V i) (i : ι) :
    TreeRootedIso (hG i) (r i)
      ((isTree_graftRootedTrees hG r).isTree_sectorGraph none (some ⟨i, r i⟩))
      ((isTree_graftRootedTrees hG r).sectorRoot none (some ⟨i, r i⟩)) where
  toFun v := ⟨some ⟨i, v⟩, (mem_sector_graftRootedTrees hG r i _).mpr ⟨v, rfl⟩⟩
  invFun
    | ⟨none, hz⟩ =>
      (Option.some_ne_none _ ((isTree_graftRootedTrees hG r).isAncestor_root_iff.mp hz)).elim
    | ⟨some ⟨j, v⟩, hz⟩ =>
      (show i = j from by
        obtain ⟨_, hw⟩ := (mem_sector_graftRootedTrees hG r i (some ⟨j, v⟩)).mp hz
        exact (Sigma.mk.inj (Option.some.inj hw)).1.symm) ▸ v
  left_inv _ := rfl
  right_inv
    | ⟨none, hz⟩ =>
      (Option.some_ne_none _ ((isTree_graftRootedTrees hG r).isAncestor_root_iff.mp hz)).elim
    | ⟨some ⟨j, v⟩, hz⟩ => by
      obtain ⟨_, hw⟩ := (mem_sector_graftRootedTrees hG r i (some ⟨j, v⟩)).mp hz
      obtain ⟨rfl, hwv⟩ := Sigma.mk.inj (Option.some.inj hw); cases hwv; rfl
  map_rel_iff' := graftRootedTrees_adj_some_some_same G r i _ _
  map_root' := Subtype.ext rfl
@[simp, grind =] theorem graftSectorIso_apply_coe {G : ∀ i : ι, SimpleGraph (V i)}
    (hG : ∀ i : ι, (G i).IsTree) (r : ∀ i : ι, V i) (i : ι) (v : V i) :
    ((graftSectorIso hG r i v :
      (isTree_graftRootedTrees hG r).sector none (some ⟨i, r i⟩)) :
      Option (Σ j : ι, V j)) = some ⟨i, v⟩ := rfl
/-- Rooted tree isomorphism between `graftRootedTrees` induced by an index equivalence `σ` and
fiberwise rooted tree isomorphisms. -/
def graftRootedTreesIso {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*}
    {G₁ : ∀ i : ι₁, SimpleGraph (V₁ i)} {G₂ : ∀ j : ι₂, SimpleGraph (V₂ j)}
    {hG₁ : ∀ i : ι₁, (G₁ i).IsTree} {hG₂ : ∀ j : ι₂, (G₂ j).IsTree}
    {r₁ : ∀ i : ι₁, V₁ i} {r₂ : ∀ j : ι₂, V₂ j} (σ : ι₁ ≃ ι₂)
    (e : ∀ i : ι₁, TreeRootedIso (hG₁ i) (r₁ i) (hG₂ (σ i)) (r₂ (σ i))) :
    TreeRootedIso (isTree_graftRootedTrees hG₁ r₁) none
      (isTree_graftRootedTrees hG₂ r₂) none where
  toEquiv := Equiv.optionCongr (σ.sigmaCongr fun i ↦ (e i).toEquiv)
  map_rel_iff' := by
    rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩)
    · exact Iff.rfl
    · change e j v = r₂ (σ j) ↔ v = r₁ j
      exact ⟨fun h ↦ (e j).injective (h.trans (e j).map_root.symm),
        fun h ↦ by rw [h, (e j).map_root]⟩
    · change e i u = r₂ (σ i) ↔ u = r₁ i
      exact ⟨fun h ↦ (e i).injective (h.trans (e i).map_root.symm),
        fun h ↦ by rw [h, (e i).map_root]⟩
    · change (∃ h : σ i = σ j, (G₂ (σ j)).Adj (h ▸ e i u) (e j v)) ↔
        (∃ h : i = j, (G₁ j).Adj (h ▸ u) v)
      refine ⟨fun ⟨hσ, hadj⟩ ↦ ?_, fun ⟨hij, hadj⟩ ↦ ?_⟩
      · have hij : i = j := σ.injective hσ; subst hij
        have htr : hσ = rfl := Subsingleton.elim _ _; subst htr
        exact ⟨rfl, (e i).map_adj_iff.mp hadj⟩
      · subst hij; exact ⟨rfl, (e i).map_adj_iff.mpr hadj⟩
  map_root' := rfl
/-- **Labeled root-removal reconstruction**: any rooted tree `(T, o)` is canonically isomorphic via
`TreeRootedIso` to `graftRootedTrees` applied to its family of first-level sector subtrees. -/
noncomputable def graftSectorSubtreesIso {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (o : W) :
    TreeRootedIso
      (isTree_graftRootedTrees (fun c : hT.children o o ↦ hT.isTree_sectorGraph o c.1)
        (fun c : hT.children o o ↦ hT.sectorRoot o c.1))
      none hT o where
  toEquiv :=
    { toFun := fun | none => o | some p => (hT.sigmaChildrenSectorEquiv o o p).1
      invFun := fun w ↦ by
        classical
        exact if hw : w = o then none
          else some ((hT.sigmaChildrenSectorEquiv o o).symm
            ⟨w, hT.mem_sector_iff.mpr (hT.isAncestor_root o w), hw⟩)
      left_inv := fun
        | none => by simp
        | some p => by
          classical
          have hne : (hT.sigmaChildrenSectorEquiv o o p).1 ≠ o :=
            (hT.sigmaChildrenSectorEquiv o o p).2.2
          simp only [hne, ↓reduceDIte]
          exact congrArg Option.some ((hT.sigmaChildrenSectorEquiv o o).symm_apply_apply p)
      right_inv := fun w ↦ by classical by_cases hw : w = o <;> simp [hw] }
  map_rel_iff' := by
    rintro (_ | ⟨c₁, x₁⟩) (_ | ⟨c₂, x₂⟩)
    · exact ⟨fun h ↦ (T.loopless.irrefl o h).elim, fun h ↦ h.elim⟩
    · change T.Adj o x₂.1 ↔ x₂ = hT.sectorRoot o c₂.1
      refine ⟨fun hadj ↦ Subtype.ext ?_, fun hx ↦ hx ▸ c₂.2.adj⟩
      have h1 : T.dist o x₂.1 = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 : T.dist o c₂.1 = 1 := dist_eq_one_iff_adj.mpr c₂.2.adj
      have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp x₂.2
      exact (hT.connected.dist_eq_zero_iff.mp (by omega : T.dist c₂.1 x₂.1 = 0)).symm
    · change T.Adj x₁.1 o ↔ x₁ = hT.sectorRoot o c₁.1
      refine ⟨fun hadj ↦ Subtype.ext ?_, fun hx ↦ hx ▸ c₁.2.adj.symm⟩
      have h1 : T.dist o x₁.1 = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      have h2 : T.dist o c₁.1 = 1 := dist_eq_one_iff_adj.mpr c₁.2.adj
      have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp x₁.2
      exact (hT.connected.dist_eq_zero_iff.mp (by omega : T.dist c₁.1 x₁.1 = 0)).symm
    · change T.Adj x₁.1 x₂.1 ↔ ∃ h : c₁ = c₂, (hT.sectorGraph o c₂.1).Adj (h ▸ x₁) x₂
      refine ⟨fun hadj ↦ ?_, fun ⟨hc, hadj⟩ ↦ by subst hc; exact hadj⟩
      have hc_eq : c₁ = c₂ := by
        by_contra hne
        have hdisj := hT.disjoint_sector_of_isChild_ne c₁.2 c₂.2 (fun h ↦ hne (Subtype.ext h))
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with h12 | h21
        · exact Set.disjoint_left.mp hdisj (hT.isAncestor_trans x₁.2 h12.isAncestor) x₂.2
        · exact Set.disjoint_left.mp hdisj x₁.2 (hT.isAncestor_trans x₂.2 h21.isAncestor)
      subst hc_eq; exact ⟨rfl, hadj⟩
  map_root' := rfl

end Grafting

section MultisetDecomposition
/-- The multiset of unlabeled child-sector subtrees of a finite vertex-rooted tree `(T, o)`. -/
noncomputable def childSectorMultiset {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : Multiset UnlabeledRootedTree :=
  (@Finset.univ (hT.children o o) (Fintype.ofFinite _)).val.map fun c ↦
    toUnlabeledRootedTree (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1)
private theorem univ_val_eq_of_fintype {α : Type*} (i₁ i₂ : Fintype α) :
    (@Finset.univ α i₁).val = (@Finset.univ α i₂).val :=
  congrArg Finset.val (Finset.ext fun x ↦
    ⟨fun _ ↦ @Finset.mem_univ α i₂ x, fun _ ↦ @Finset.mem_univ α i₁ x⟩)
private theorem val_map_equiv_univ {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Finset.univ : Finset α).val.map e = (Finset.univ : Finset β).val := by
  have h : Finset.univ.map e.toEmbedding = (Finset.univ : Finset β) :=
    Finset.ext fun _ ↦ by simp only [Finset.mem_map_equiv, Finset.mem_univ]
  exact congrArg Finset.val h
/-- Rooted tree isomorphisms preserve `childSectorMultiset`. -/
theorem treeRootedIso_childSectorMultiset_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree}
    {o₁ : V₁} {o₂ : V₂} (e : TreeRootedIso hT₁ o₁ hT₂ o₂) :
    childSectorMultiset hT₁ o₁ = childSectorMultiset hT₂ o₂ := by
  let _ : Fintype (hT₁.children o₁ o₁) := Fintype.ofFinite _
  let _ : Fintype (hT₂.children o₂ o₂) := Fintype.ofFinite _
  let eChild : hT₁.children o₁ o₁ ≃ hT₂.children o₂ o₂ :=
    { toFun := fun c ↦ ⟨e c.1, by
        have h := e.map_isChild_iff (u := o₁) (v := c.1); rw [e.map_root] at h; exact h.mpr c.2⟩
      invFun := fun d ↦ ⟨e.symm d.1, by
        have h := e.symm.map_isChild_iff (u := o₂) (v := d.1)
        rw [e.symm.map_root] at h; exact h.mpr d.2⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.1)
      right_inv := fun d ↦ Subtype.ext (e.apply_symm_apply d.1) }
  have hsec : ∀ c : hT₁.children o₁ o₁,
      toUnlabeledRootedTree (hT₁.isTree_sectorGraph o₁ c.1) (hT₁.sectorRoot o₁ c.1) =
        toUnlabeledRootedTree (hT₂.isTree_sectorGraph o₂ (eChild c).1)
          (hT₂.sectorRoot o₂ (eChild c).1) := fun c ↦
    toUnlabeledRootedTree_eq_iff.mpr ⟨e.restrictSector c.1⟩
  let g : hT₂.children o₂ o₂ → UnlabeledRootedTree := fun d ↦
    toUnlabeledRootedTree (hT₂.isTree_sectorGraph o₂ d.1) (hT₂.sectorRoot o₂ d.1)
  calc childSectorMultiset hT₁ o₁
      = Finset.univ.val.map (fun c ↦ g (eChild c)) := Multiset.map_congr rfl fun c _ ↦ hsec c
    _ = (Finset.univ.val.map eChild).map g := (Multiset.map_map g eChild Finset.univ.val).symm
    _ = childSectorMultiset hT₂ o₂ := by rw [val_map_equiv_univ eChild]; rfl
private theorem exists_fin_equiv_of_perm {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₂[(σ i).1] = L₁[i.1] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨{ toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
             invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
             left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
             right_inv := fun j ↦ Fin.cases rfl (fun i ↦ by simp) j },
      fun i ↦ Fin.cases rfl (fun j ↦ hσ j) i⟩
  | @swap x y l =>
    let f : Fin (l.length + 2) → Fin (l.length + 2)
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨0, by omega⟩
      | ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
    have hf : ∀ i, f (f i) = i := fun
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, _⟩ => rfl
    exact ⟨⟨f, f, hf, hf⟩, fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, _⟩ => rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₂ (σ₁ i)).trans (hσ₁ i)⟩
/-- Graft a list of unlabeled rooted trees onto a fresh root `none`. -/
noncomputable def graftListUnlabeled (L : List UnlabeledRootedTree) : UnlabeledRootedTree :=
  toUnlabeledRootedTree
    (isTree_graftRootedTrees
      (G := fun i : Fin L.length ↦ (Quotient.out L[i.1]).2.1.1)
      (fun i ↦ (Quotient.out L[i.1]).2.2)
      (fun i ↦ (Quotient.out L[i.1]).2.1.2))
    none
private theorem out_toUnlabeledRootedTree (t : UnlabeledRootedTree) :
    toUnlabeledRootedTree (Quotient.out t).2.2 (Quotient.out t).2.1.2 = t :=
  (quotient_mk_eq_toUnlabeledRootedTree (Quotient.out t)).symm.trans (Quotient.out_eq t)
/-- Permutation invariance of `graftListUnlabeled`. -/
theorem graftListUnlabeled_congr_perm {L₁ L₂ : List UnlabeledRootedTree} (hp : L₁.Perm L₂) :
    graftListUnlabeled L₁ = graftListUnlabeled L₂ := by
  obtain ⟨σ, hσ⟩ := exists_fin_equiv_of_perm hp
  have he : ∀ i : Fin L₁.length,
      Nonempty (TreeRootedIso (Quotient.out L₁[i.1]).2.2 (Quotient.out L₁[i.1]).2.1.2
        (Quotient.out L₂[(σ i).1]).2.2 (Quotient.out L₂[(σ i).1]).2.1.2) := fun i ↦
    toUnlabeledRootedTree_eq_iff.mp
      ((out_toUnlabeledRootedTree L₁[i.1]).trans ((hσ i).symm.trans
        (out_toUnlabeledRootedTree L₂[(σ i).1]).symm))
  exact toUnlabeledRootedTree_eq_iff.mpr
    ⟨graftRootedTreesIso (G₁ := fun i : Fin L₁.length ↦ (Quotient.out L₁[i.1]).2.1.1)
      (G₂ := fun j : Fin L₂.length ↦ (Quotient.out L₂[j.1]).2.1.1)
      (hG₁ := fun i ↦ (Quotient.out L₁[i.1]).2.2) (hG₂ := fun j ↦ (Quotient.out L₂[j.1]).2.2)
      (r₁ := fun i ↦ (Quotient.out L₁[i.1]).2.1.2) (r₂ := fun j ↦ (Quotient.out L₂[j.1]).2.1.2)
      σ fun i ↦ Classical.choice (he i)⟩
private theorem univ_fin_val_map_getElem {α : Type*} (L : List α) :
    (Finset.univ : Finset (Fin L.length)).val.map (fun i : Fin L.length ↦ L[i.1]) =
      (L : Multiset α) := by
  have huniv : (Finset.univ : Finset (Fin L.length)).val = ↑(List.finRange L.length) := by
    have hfin : Finset.univ = (List.finRange L.length).toFinset := Finset.ext fun _ ↦ by simp
    rw [hfin, List.toFinset_val, (List.nodup_finRange L.length).dedup]
  rw [huniv, Multiset.map_coe]
  exact congrArg Multiset.ofList (List.ext_getElem (by simp) (by simp))
/-- **Rooted-tree multiset decomposition**: canonical bijection between unlabeled finite
vertex-rooted trees and finite multisets of unlabeled finite vertex-rooted trees, sending a rooted
tree to the multiset of its rooted child-sector subtrees and grafting a multiset onto a fresh
root. -/
noncomputable def unlabeledRootedTreeEquivMultiset :
    UnlabeledRootedTree ≃ Multiset UnlabeledRootedTree where
  toFun := Quotient.lift (fun x ↦ childSectorMultiset x.2.2 x.2.1.2)
    fun _ _ ⟨e⟩ ↦ treeRootedIso_childSectorMultiset_eq e
  invFun := Quotient.lift graftListUnlabeled fun _ _ hp ↦ graftListUnlabeled_congr_perm hp
  left_inv t := by
    induction t using UnlabeledRootedTree.ind with
    | mk T hT o =>
      have hto : Quotient.lift (s := unlabeledRootedTreeSetoid)
          (fun x ↦ childSectorMultiset x.2.2 x.2.1.2)
          (fun _ _ ⟨e⟩ ↦ treeRootedIso_childSectorMultiset_eq e)
          (toUnlabeledRootedTree hT o) = childSectorMultiset hT o :=
        (treeRootedIso_childSectorMultiset_eq (isoFinRep hT o)).symm
      rw [hto]
      let _ : Fintype (hT.children o o) := Fintype.ofFinite _
      let cList : List (hT.children o o) := Finset.univ.toList
      let f : hT.children o o → UnlabeledRootedTree := fun c ↦
        toUnlabeledRootedTree (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1)
      let L : List UnlabeledRootedTree := cList.map f
      have hval : childSectorMultiset hT o = (L : Multiset UnlabeledRootedTree) := by
        dsimp [childSectorMultiset, L, cList, f]
        rw [← Finset.coe_toList Finset.univ, Multiset.map_coe]
      rw [hval]
      change graftListUnlabeled L = toUnlabeledRootedTree hT o
      have hlen : L.length = cList.length := List.length_map f
      have hbij : Function.Bijective (fun i : Fin L.length ↦ cList[i.1]'(i.2.trans_eq hlen)) :=
        ⟨fun _ _ hij ↦ Fin.ext
          ((List.Nodup.getElem_inj_iff (Finset.nodup_toList Finset.univ)).mp hij), fun c ↦ by
            obtain ⟨k, hk, rfl⟩ :=
              List.mem_iff_getElem.mp (Finset.mem_toList.mpr (Finset.mem_univ c))
            exact ⟨⟨k, hk.trans_eq hlen.symm⟩, rfl⟩⟩
      let σ : Fin L.length ≃ hT.children o o := Equiv.ofBijective _ hbij
      have he : ∀ i : Fin L.length,
          Nonempty (TreeRootedIso (Quotient.out L[i.1]).2.2 (Quotient.out L[i.1]).2.1.2
            (hT.isTree_sectorGraph o (σ i).1) (hT.sectorRoot o (σ i).1)) := fun i ↦ by
        refine toUnlabeledRootedTree_eq_iff.mp ?_
        rw [out_toUnlabeledRootedTree]; simp [L, σ, f]
      exact toUnlabeledRootedTree_eq_iff.mpr
        ⟨(graftRootedTreesIso
          (G₁ := fun i : Fin L.length ↦ (Quotient.out L[i.1]).2.1.1)
          (G₂ := fun c : hT.children o o ↦ hT.sectorGraph o c.1)
          (hG₁ := fun i ↦ (Quotient.out L[i.1]).2.2)
          (hG₂ := fun c ↦ hT.isTree_sectorGraph o c.1)
          (r₁ := fun i ↦ (Quotient.out L[i.1]).2.1.2)
          (r₂ := fun c ↦ hT.sectorRoot o c.1)
          σ fun i ↦ Classical.choice (he i)).trans (graftSectorSubtreesIso hT o)⟩
  right_inv m := by
    refine Quotient.inductionOn m fun L ↦ ?_
    let hG : ∀ i : Fin L.length, (Quotient.out L[i.1]).2.1.1.IsTree :=
      fun i ↦ (Quotient.out L[i.1]).2.2
    let r : ∀ i : Fin L.length, Fin (Quotient.out L[i.1]).1 :=
      fun i ↦ (Quotient.out L[i.1]).2.1.2
    let hH := isTree_graftRootedTrees hG r
    have hto : Quotient.lift (s := unlabeledRootedTreeSetoid)
        (fun x ↦ childSectorMultiset x.2.2 x.2.1.2)
        (fun _ _ ⟨e⟩ ↦ treeRootedIso_childSectorMultiset_eq e)
        (graftListUnlabeled L) = childSectorMultiset hH none :=
      (treeRootedIso_childSectorMultiset_eq (isoFinRep hH none)).symm
    change Quotient.lift (s := unlabeledRootedTreeSetoid)
      (fun x ↦ childSectorMultiset x.2.2 x.2.1.2)
      (fun _ _ ⟨e⟩ ↦ treeRootedIso_childSectorMultiset_eq e)
      (graftListUnlabeled L) = (L : Multiset UnlabeledRootedTree)
    rw [hto]
    let _ : Fintype (hH.children none none) := Fintype.ofFinite _
    have hsec : ∀ i : Fin L.length,
        toUnlabeledRootedTree (hH.isTree_sectorGraph none (graftChildrenEquiv hG r i).1)
          (hH.sectorRoot none (graftChildrenEquiv hG r i).1) = L[i.1] := fun i ↦
      (toUnlabeledRootedTree_eq_iff.mpr ⟨graftSectorIso hG r i⟩).symm.trans
        (out_toUnlabeledRootedTree L[i.1])
    dsimp [childSectorMultiset]
    rw [← val_map_equiv_univ (graftChildrenEquiv hG r), Multiset.map_map]
    exact (Multiset.map_congr rfl fun i _ ↦ hsec i).trans (univ_fin_val_map_getElem L)
/-- Companion decomposition equivalence `UnlabeledRootedTree ≃ Unit × Multiset UnlabeledRootedTree`
separating the single unlabeled root vertex from the multiset of rooted subtrees. -/
noncomputable def unlabeledRootedTreeEquivUnitProdMultiset :
    UnlabeledRootedTree ≃ Unit × Multiset UnlabeledRootedTree :=
  unlabeledRootedTreeEquivMultiset.trans (Equiv.punitProd (Multiset UnlabeledRootedTree)).symm
@[simp, grind =] theorem unlabeledRootedTreeEquivUnitProdMultiset_snd (t : UnlabeledRootedTree) :
    (unlabeledRootedTreeEquivUnitProdMultiset t).2 = unlabeledRootedTreeEquivMultiset t := rfl
/-- Explicit evaluation of `unlabeledRootedTreeEquivMultiset` on `toUnlabeledRootedTree hT o` via
`(Finset.univ : Finset (hT.children o o)).val`. -/
theorem unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    [Fintype (hT.children o o)] :
    unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o) =
      (Finset.univ : Finset (hT.children o o)).val.map fun c ↦
        toUnlabeledRootedTree (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1) := by
  have hto : unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o) =
      childSectorMultiset hT o :=
    (treeRootedIso_childSectorMultiset_eq (isoFinRep hT o)).symm
  rw [hto, childSectorMultiset, univ_val_eq_of_fintype (Fintype.ofFinite _) ‹_›]
/-- Explicit evaluation of `unlabeledRootedTreeEquivMultiset` on `toUnlabeledRootedTree hT o` via
`(hT.childrenFinset o o).val` when `T` is locally finite. -/
theorem unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree_childrenFinset
    {V : Type*} [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V) :
    unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o) =
      (hT.childrenFinset o o).val.map fun c ↦
        toUnlabeledRootedTree (hT.isTree_sectorGraph o c) (hT.sectorRoot o c) := by
  let _ : Fintype (hT.children o o) := Fintype.ofFinite _
  rw [unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree]
  let e : {c : V // c ∈ hT.childrenFinset o o} ≃ hT.children o o :=
    Equiv.subtypeEquivRight fun _ ↦ hT.mem_childrenFinset_iff
  have hattach : (Finset.univ : Finset {c : V // c ∈ hT.childrenFinset o o}).val =
      (hT.childrenFinset o o).attach.val :=
    congrArg Finset.val (Finset.ext fun _ ↦ by simp)
  have hval : (hT.childrenFinset o o).attach.val.map Subtype.val = (hT.childrenFinset o o).val :=
    Multiset.attach_map_val (hT.childrenFinset o o).val
  rw [← val_map_equiv_univ e, hattach, Multiset.map_map, ← hval, Multiset.map_map]; rfl
/-- The cardinality of `unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o)` equals the
number of children of `o` in `(T, o)`. -/
@[simp] theorem card_unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree
    {V : Type*} [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V) :
    (unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o)).card =
      (hT.childrenFinset o o).card := by
  rw [unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree_childrenFinset, Multiset.card_map,
    Finset.card_def]
/-- **Size preservation of the rooted-tree multiset decomposition**: the size of any unlabeled
rooted tree equals $1$ (for the root) plus the sum of the sizes of its child-sector subtrees. -/
theorem size_eq_one_add_multisetSize_decomp (t : UnlabeledRootedTree) :
    t.size = 1 + multisetSize UnlabeledRootedTree.size
      (unlabeledRootedTreeEquivMultiset t) := by
  induction t using UnlabeledRootedTree.ind with
  | mk T hT o =>
    let _ : Fintype (hT.children o o) := Fintype.ofFinite _
    let _ : ∀ c : hT.children o o, Fintype (hT.sector o c.1) := fun _ ↦ Fintype.ofFinite _
    rw [size_toUnlabeledRootedTree, unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree,
      multisetSize_def, Multiset.map_map]
    have hcard : Nat.card (Fin _) =
        Nat.card (Option (Σ c : hT.children o o, hT.sector o c.1)) :=
      Nat.card_congr (graftSectorSubtreesIso hT o).toEquiv.symm
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm _ 1,
      Finset.sum_eq_multiset_sum]
    congr 2; refine Multiset.map_congr rfl fun c _ ↦ ?_
    change Fintype.card (hT.sector o c.1) =
      (toUnlabeledRootedTree (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1)).size
    rw [size_toUnlabeledRootedTree, Nat.card_eq_fintype_card]
/-- Size preservation stated for `unlabeledRootedTreeEquivUnitProdMultiset`. -/
theorem size_eq_unlabeledRootedTreeEquivUnitProdMultiset (t : UnlabeledRootedTree) :
    t.size = (fun _ : Unit ↦ 1) (unlabeledRootedTreeEquivUnitProdMultiset t).1 +
      multisetSize UnlabeledRootedTree.size
        (unlabeledRootedTreeEquivUnitProdMultiset t).2 :=
  size_eq_one_add_multisetSize_decomp t

/-! #### Worked Example: Decomposition of the $7$-Vertex Rooted Tree -/
/-- The $7$-vertex labeled tree on `Fin 7` (matching vertices $1,\dots,7$ via $i \mapsto i - 1$),
rooted at vertex $4$ (`3 : Fin 7`) with edges $\{3,0\}$, $\{3,2\}$, $\{3,5\}$, $\{0,4\}$,
$\{0,6\}$, and $\{5,1\}$. -/
def figFourTree : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 3 ∧ (v = 0 ∨ v = 2 ∨ v = 5)) ∨ (v = 3 ∧ (u = 0 ∨ u = 2 ∨ u = 5)) ∨
    (u = 0 ∧ (v = 4 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 6)) ∨
    (u = 5 ∧ v = 1) ∨ (v = 5 ∧ u = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩
/-- Definitional unfolding of adjacency in `figFourTree`. -/
theorem figFourTree_def (u v : Fin 7) :
    figFourTree.Adj u v ↔
      (u = 3 ∧ (v = 0 ∨ v = 2 ∨ v = 5)) ∨ (v = 3 ∧ (u = 0 ∨ u = 2 ∨ u = 5)) ∨
      (u = 0 ∧ (v = 4 ∨ v = 6)) ∨ (v = 0 ∧ (u = 4 ∨ u = 6)) ∨
      (u = 5 ∧ v = 1) ∨ (v = 5 ∧ u = 1) := Iff.rfl
/-- Decidability of adjacency in `figFourTree`. -/
instance instDecidableRelFigFourTreeAdj : DecidableRel figFourTree.Adj := fun u v ↦ by
  dsimp [figFourTree]; infer_instance
/-- The $7$-vertex graph `figFourTree` is a tree. -/
theorem isTree_figFourTree : figFourTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fin 7, figFourTree.Reachable 3 v := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (5 : Fin 7)) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact (Adj.reachable (v := (0 : Fin 7)) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (0 : Fin 7)) (by decide)).trans (Adj.reachable (by decide))
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨3⟩⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_fin]; decide
/-- Decomposing `figFourTree` rooted at `3` (`4` in $1$-indexed labels) yields three rooted subtrees
of vertex sizes $\{3, 1, 2\}$. -/
theorem map_size_unlabeledRootedTreeEquivMultiset_figFourTree :
    (unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree isTree_figFourTree 3)).map
      UnlabeledRootedTree.size = ({3, 1, 2} : Multiset ℕ) := by
  let hT := isTree_figFourTree
  have hch : hT.childrenFinset 3 3 = ({0, 2, 5} : Finset (Fin 7)) := by
    have heq : hT.childrenFinset 3 3 = figFourTree.neighborFinset 3 := Finset.ext fun v ↦ by
      rw [hT.mem_childrenFinset_iff, mem_neighborFinset, hT.isChild_def]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT.isAncestor_root 3 v⟩⟩
    rw [heq]; decide
  have hc0 : hT.IsChild 3 3 0 := ⟨by decide, hT.isAncestor_root 3 0⟩
  have hc2 : hT.IsChild 3 3 2 := ⟨by decide, hT.isAncestor_root 3 2⟩
  have hc5 : hT.IsChild 3 3 5 := ⟨by decide, hT.isAncestor_root 3 5⟩
  have h04 : (4 : Fin 7) ∈ hT.sector 3 0 :=
    hT.mem_splitSide_of_adj_ne hc0.adj.symm (by decide) (by decide)
  have h06 : (6 : Fin 7) ∈ hT.sector 3 0 :=
    hT.mem_splitSide_of_adj_ne hc0.adj.symm (by decide) (by decide)
  have h51 : (1 : Fin 7) ∈ hT.sector 3 5 :=
    hT.mem_splitSide_of_adj_ne hc5.adj.symm (by decide) (by decide)
  let tag : Fin 7 → Fin 7 := ![0, 5, 2, 3, 0, 5, 0]
  have hmem_tag : ∀ w : Fin 7, w ≠ 3 → w ∈ hT.sector 3 (tag w) := fun w hw ↦ by
    fin_cases w
    · exact hT.self_mem_sector 3 0
    · exact h51
    · exact hT.self_mem_sector 3 2
    · exact (hw rfl).elim
    · exact h04
    · exact hT.self_mem_sector 3 5
    · exact h06
  have htag_ch : ∀ w : Fin 7, w ≠ 3 → hT.IsChild 3 3 (tag w) := fun w hw ↦ by
    fin_cases w <;> first | exact hc0 | exact hc2 | exact hc5 | exact (hw rfl).elim
  have hsec_iff : ∀ (c : Fin 7), hT.IsChild 3 3 c → ∀ w : Fin 7,
      w ∈ hT.sector 3 c ↔ w ≠ 3 ∧ tag w = c := fun c hc w ↦ by
    refine ⟨fun hw ↦ ?_, fun ⟨hw3, htc⟩ ↦ htc ▸ hmem_tag w hw3⟩
    have hw3 : w ≠ 3 := fun h ↦ hT.notMem_sector_of_isChild hc (h ▸ hw)
    refine ⟨hw3, by_contra fun hne ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne (htag_ch w hw3) hc hne) (hmem_tag w hw3) hw⟩
  have hcard : ∀ (c : Fin 7), hT.IsChild 3 3 c →
      Nat.card (hT.sector 3 c) = (Finset.univ.filter fun w : Fin 7 ↦ w ≠ 3 ∧ tag w = c).card :=
    fun c hc ↦ by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsec_iff c hc w])
  have hn0 : Nat.card (hT.sector 3 0) = 3 := (hcard 0 hc0).trans (by decide)
  have hn2 : Nat.card (hT.sector 3 2) = 1 := (hcard 2 hc2).trans (by decide)
  have hn5 : Nat.card (hT.sector 3 5) = 2 := (hcard 5 hc5).trans (by decide)
  have hval : ({0, 2, 5} : Finset (Fin 7)).val = (0 : Fin 7) ::ₘ (2 : Fin 7) ::ₘ {5} := by
    have hnd : ([0, 2, 5] : List (Fin 7)).Nodup := by decide
    have hto : ([0, 2, 5] : List (Fin 7)).toFinset = ({0, 2, 5} : Finset (Fin 7)) := by decide
    rw [← hto, List.toFinset_val, hnd.dedup]; rfl
  rw [unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree_childrenFinset, hch, hval]
  simp [size_toUnlabeledRootedTree, hn0, hn2, hn5]

end MultisetDecomposition

/-! ### 3. Joining and Splitting Two Rooted Trees Along a Root Edge -/

section JoinRootedTrees

variable {V₁ V₂ : Type*}
/-- Join two vertex-rooted graphs `(G₁, r₁)` and `(G₂, r₂)` on `V₁ ⊕ V₂` by adding a single bridge
edge between `Sum.inl r₁` and `Sum.inr r₂`. -/
def joinRootedTrees (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl x, .inl y => G₁.Adj x y | .inr x, .inr y => G₂.Adj x y
    | .inl x, .inr y => x = r₁ ∧ y = r₂ | .inr x, .inl y => x = r₂ ∧ y = r₁
  symm := ⟨fun
    | .inl _, .inl _, h => h.symm | .inr _, .inr _, h => h.symm
    | .inl _, .inr _, h => ⟨h.2, h.1⟩ | .inr _, .inl _, h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun | .inl x => G₁.loopless.irrefl x | .inr y => G₂.loopless.irrefl y⟩
/-- Definitional unfolding of adjacency in `joinRootedTrees`. -/
theorem joinRootedTrees_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂)
    (a b : V₁ ⊕ V₂) :
    (joinRootedTrees G₁ G₂ r₁ r₂).Adj a b ↔ match a, b with
      | .inl x, .inl y => G₁.Adj x y | .inr x, .inr y => G₂.Adj x y
      | .inl x, .inr y => x = r₁ ∧ y = r₂ | .inr x, .inl y => x = r₂ ∧ y = r₁ := Iff.rfl
/-- Decidability of adjacency in `joinRootedTrees G₁ G₂ r₁ r₂`. -/
instance instDecidableRelJoinRootedTreesAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : V₁) (r₂ : V₂) : DecidableRel (joinRootedTrees G₁ G₂ r₁ r₂).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [joinRootedTrees] <;> infer_instance
@[simp, grind =] theorem joinRootedTrees_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) (x y : V₁) :
    (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inl x) (.inl y) ↔ G₁.Adj x y := Iff.rfl
@[simp, grind =] theorem joinRootedTrees_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) (x y : V₂) :
    (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inr x) (.inr y) ↔ G₂.Adj x y := Iff.rfl
@[simp, grind =] theorem joinRootedTrees_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) (x : V₁) (y : V₂) :
    (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inl x) (.inr y) ↔ x = r₁ ∧ y = r₂ := Iff.rfl
@[simp, grind =] theorem joinRootedTrees_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) (x : V₂) (y : V₁) :
    (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inr x) (.inl y) ↔ x = r₂ ∧ y = r₁ := Iff.rfl
/-- The two roots `Sum.inl r₁` and `Sum.inr r₂` are adjacent in `joinRootedTrees G₁ G₂ r₁ r₂`. -/
theorem joinRootedTrees_adj_roots (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) : (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inl r₁) (.inr r₂) := ⟨rfl, rfl⟩
/-- Canonical symmetry isomorphism swapping the two components of `joinRootedTrees`. -/
def joinRootedTreesSymmIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) :
    joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees G₂ G₁ r₂ r₁ where
  toEquiv := Equiv.sumComm V₁ V₂
  map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp [and_comm]
@[simp, grind =] theorem joinRootedTreesSymmIso_apply_inl (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    joinRootedTreesSymmIso G₁ G₂ r₁ r₂ (.inl x) = .inr x := rfl
@[simp, grind =] theorem joinRootedTreesSymmIso_apply_inr (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (r₁ : V₁) (r₂ : V₂) (y : V₂) :
    joinRootedTreesSymmIso G₁ G₂ r₁ r₂ (.inr y) = .inl y := rfl
/-- `joinRootedTreesSymmIso` maps the bridge edge `s(inl r₁, inr r₂)` to `s(inl r₂, inr r₁)`. -/
theorem joinRootedTreesSymmIso_map_bridge (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) :
    Sym2.map (joinRootedTreesSymmIso G₁ G₂ r₁ r₂) s(.inl r₁, .inr r₂) = s(.inl r₂, .inr r₁) := by
  simp [Sym2.eq_swap]
private theorem isBridge_joinRootedTrees_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (r₁ : V₁) (r₂ : V₂) {x y : V₁} (hxy : G₁.Adj x y) :
    (joinRootedTrees G₁ G₂ r₁ r₂).IsBridge s(.inl x, .inl y) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  let ret : V₁ ⊕ V₂ → V₁ := Sum.elim id (fun _ ↦ r₁)
  have hproj : ∀ {a b} (q : ((joinRootedTrees G₁ G₂ r₁ r₂).deleteEdges {s(.inl x, .inl y)}).Walk
      a b), (G₁.deleteEdges {s(x, y)}).Reachable (ret a) (ret b) := fun q ↦ by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b _ hab _ ih =>
      refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hab
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
      · refine Adj.reachable (deleteEdges_adj.mpr ⟨hab.1, fun h ↦ hab.2 ?_⟩)
        dsimp [ret] at h; simpa [Sym2.eq_iff] using h
      · rcases hab.1 with ⟨rfl, -⟩; exact Reachable.rfl
      · rcases hab.1 with ⟨-, rfl⟩; exact Reachable.rfl
      · exact Reachable.rfl
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h₁.isAcyclic hxy) (hproj p)
/-- Joining two trees `(G₁, r₁)` and `(G₂, r₂)` by an edge between their roots yields a tree. -/
theorem isTree_joinRootedTrees {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    (joinRootedTrees G₁ G₂ r₁ r₂).IsTree := by
  let J := joinRootedTrees G₁ G₂ r₁ r₂
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl r₁⟩
  have hreach : ∀ z : V₁ ⊕ V₂, J.Reachable (.inl r₁) z := fun
    | .inl x => (h₁.connected r₁ x).map ⟨Sum.inl, fun h ↦ h⟩
    | .inr y => (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂).reachable.trans
        ((h₂.connected r₂ y).map ⟨Sum.inr, fun h ↦ h⟩)
  have hbr_roots : J.IsBridge s(.inl r₁, .inr r₂) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    have hpres : ∀ {a b} (q : (J.deleteEdges {s(.inl r₁, .inr r₂)}).Walk a b),
        a.isLeft = b.isLeft := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        refine Eq.trans ?_ ih; rw [deleteEdges_adj] at hab
        rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
        · rfl
        · rcases hab.1 with ⟨rfl, rfl⟩; exact (hab.2 (Set.mem_singleton _)).elim
        · rcases hab.1 with ⟨rfl, rfl⟩; exact (hab.2 (by simp [Sym2.eq_swap])).elim
        · rfl
    have hcontra := hpres p; simp at hcontra
  refine ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | x <;> rcases b with y | y
  · exact isBridge_joinRootedTrees_inl h₁ r₁ r₂ hab
  · rcases hab with ⟨rfl, rfl⟩; exact hbr_roots
  · rcases hab with ⟨rfl, rfl⟩; rw [Sym2.eq_swap]; exact hbr_roots
  · have hbr := isBridge_joinRootedTrees_inl (G₂ := G₁) h₂ r₂ r₁ hab
    let hiso := joinRootedTreesSymmIso G₁ G₂ r₁ r₂
    rw [isBridge_iff]; rintro ⟨p⟩
    refine isBridge_iff.mp hbr ⟨(p.map ⟨hiso, fun {c d} hcd ↦ by
      rw [deleteEdges_adj] at hcd ⊢
      refine ⟨hiso.map_rel_iff.mpr hcd.1, fun h ↦ hcd.2 (Set.mem_singleton_iff.mpr ?_)⟩
      exact Sym2.map.injective hiso.injective
        (by simpa [hiso, joinRootedTreesSymmIso] using Set.mem_singleton_iff.mp h)⟩).copy rfl rfl⟩
/-- In `joinRootedTrees G₁ G₂ r₁ r₂`, the left root `Sum.inl r₁` has degree `G₁.degree r₁ + 1`. -/
@[simp] theorem degree_joinRootedTrees_inl_root (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) [Fintype (G₁.neighborSet r₁)]
    [Fintype ((joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inl r₁))] :
    (joinRootedTrees G₁ G₂ r₁ r₂).degree (.inl r₁) = G₁.degree r₁ + 1 := by
  let e : (joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inl r₁) ≃ Option (G₁.neighborSet r₁) :=
    { toFun := fun | ⟨.inl y, hy⟩ => some ⟨y, hy⟩ | ⟨.inr _, _⟩ => none
      invFun := fun | none => ⟨.inr r₂, rfl, rfl⟩ | some ⟨y, hy⟩ => ⟨.inl y, hy⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, ⟨_, rfl⟩⟩ => rfl
      right_inv := fun | none => rfl | some ⟨_, _⟩ => rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, Fintype.card_congr e,
    Fintype.card_option]
/-- In `joinRootedTrees G₁ G₂ r₁ r₂`, the right root `Sum.inr r₂` has degree `G₂.degree r₂ + 1`. -/
@[simp] theorem degree_joinRootedTrees_inr_root (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) [Fintype (G₂.neighborSet r₂)]
    [Fintype ((joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inr r₂))] :
    (joinRootedTrees G₁ G₂ r₁ r₂).degree (.inr r₂) = G₂.degree r₂ + 1 := by
  let e : (joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inr r₂) ≃ Option (G₂.neighborSet r₂) :=
    { toFun := fun | ⟨.inr y, hy⟩ => some ⟨y, hy⟩ | ⟨.inl _, _⟩ => none
      invFun := fun | none => ⟨.inl r₁, rfl, rfl⟩ | some ⟨y, hy⟩ => ⟨.inr y, hy⟩
      left_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, ⟨_, rfl⟩⟩ => rfl
      right_inv := fun | none => rfl | some ⟨_, _⟩ => rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, Fintype.card_congr e,
    Fintype.card_option]
/-- Non-root left vertices keep their exact degree in `joinRootedTrees G₁ G₂ r₁ r₂`. -/
theorem degree_joinRootedTrees_inl_of_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {r₁ x : V₁} (r₂ : V₂) (hx : x ≠ r₁) [Fintype (G₁.neighborSet x)]
    [Fintype ((joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inl x))] :
    (joinRootedTrees G₁ G₂ r₁ r₂).degree (.inl x) = G₁.degree x := by
  let e : (joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inl x) ≃ G₁.neighborSet x :=
    { toFun := fun | ⟨.inl y, hy⟩ => ⟨y, hy⟩ | ⟨.inr _, ⟨hxr, _⟩⟩ => (hx hxr).elim
      invFun := fun ⟨y, hy⟩ ↦ ⟨.inl y, hy⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, ⟨hxr, _⟩⟩ => (hx hxr).elim
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, Fintype.card_congr e]
/-- Non-root right vertices keep their exact degree in `joinRootedTrees G₁ G₂ r₁ r₂`. -/
theorem degree_joinRootedTrees_inr_of_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) {r₂ y : V₂} (hy : y ≠ r₂) [Fintype (G₂.neighborSet y)]
    [Fintype ((joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inr y))] :
    (joinRootedTrees G₁ G₂ r₁ r₂).degree (.inr y) = G₂.degree y := by
  let e : (joinRootedTrees G₁ G₂ r₁ r₂).neighborSet (.inr y) ≃ G₂.neighborSet y :=
    { toFun := fun | ⟨.inr z, hz⟩ => ⟨z, hz⟩ | ⟨.inl _, ⟨hyr, _⟩⟩ => (hy hyr).elim
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, hz⟩
      left_inv := fun | ⟨.inr _, _⟩ => rfl | ⟨.inl _, ⟨hyr, _⟩⟩ => (hy hyr).elim
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, Fintype.card_congr e]

section JoinCongr
variable {W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  {h₁ : G₁.IsTree} {h₂ : G₂.IsTree} {hH₁ : H₁.IsTree} {hH₂ : H₂.IsTree}
  {r₁ : V₁} {r₂ : V₂} {s₁ : W₁} {s₂ : W₂}
/-- Congruence isomorphism for `joinRootedTrees` induced by `TreeRootedIso`s on the two sides,
preserving the bridge edge between the roots. -/
def joinRootedTreesIso (e₁ : TreeRootedIso h₁ r₁ hH₁ s₁) (e₂ : TreeRootedIso h₂ r₂ hH₂ s₂) :
    joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees H₁ H₂ s₁ s₂ where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | x <;> rcases b with y | y
    · exact e₁.map_adj_iff
    · change (e₁ x = s₁ ∧ e₂ y = s₂) ↔ (x = r₁ ∧ y = r₂)
      exact and_congr
        ⟨fun h ↦ e₁.injective (h.trans e₁.map_root.symm), fun h ↦ by rw [h, e₁.map_root]⟩
        ⟨fun h ↦ e₂.injective (h.trans e₂.map_root.symm), fun h ↦ by rw [h, e₂.map_root]⟩
    · change (e₂ x = s₂ ∧ e₁ y = s₁) ↔ (x = r₂ ∧ y = r₁)
      exact and_congr
        ⟨fun h ↦ e₂.injective (h.trans e₂.map_root.symm), fun h ↦ by rw [h, e₂.map_root]⟩
        ⟨fun h ↦ e₁.injective (h.trans e₁.map_root.symm), fun h ↦ by rw [h, e₁.map_root]⟩
    · exact e₂.map_adj_iff
@[simp, grind =] theorem joinRootedTreesIso_apply_inl
    (e₁ : TreeRootedIso h₁ r₁ hH₁ s₁) (e₂ : TreeRootedIso h₂ r₂ hH₂ s₂) (x : V₁) :
    joinRootedTreesIso e₁ e₂ (.inl x) = .inl (e₁ x) := rfl
@[simp, grind =] theorem joinRootedTreesIso_apply_inr
    (e₁ : TreeRootedIso h₁ r₁ hH₁ s₁) (e₂ : TreeRootedIso h₂ r₂ hH₂ s₂) (y : V₂) :
    joinRootedTreesIso e₁ e₂ (.inr y) = .inr (e₂ y) := rfl
/-- `joinRootedTreesIso` maps the source bridge edge `s(inl r₁, inr r₂)` to `s(inl s₁, inr s₂)`. -/
theorem joinRootedTreesIso_map_bridge
    (e₁ : TreeRootedIso h₁ r₁ hH₁ s₁) (e₂ : TreeRootedIso h₂ r₂ hH₂ s₂) :
    Sym2.map (joinRootedTreesIso e₁ e₂) s(.inl r₁, .inr r₂) = s(.inl s₁, .inr s₂) := by simp

end JoinCongr
/-- For any tree `T` and vertices `v, w`, the induced subgraph on `hT.splitSide v w` is a tree. -/
theorem isTree_induce_splitSide {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v w : V) : (T.induce (hT.splitSide v w)).IsTree := hT.isTree_sectorGraph w v
/-- **Split-then-join round-trip isomorphism**: cutting any tree `T` along an edge `v ~ w` into
`T.induce (hT.splitSide v w)` and `T.induce (hT.splitSide w v)` and joining them along their roots
`v` and `w` via `joinRootedTrees` canonically recovers `T`. -/
noncomputable def joinSplitSideIso {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w) :
    joinRootedTrees (T.induce (hT.splitSide v w)) (T.induce (hT.splitSide w v))
      ⟨v, hT.self_mem_splitSide v w⟩ ⟨w, hT.self_mem_splitSide w v⟩ ≃g T where
  toEquiv :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun u ↦ by
        classical
        exact if hu : u ∈ hT.splitSide v w then .inl ⟨u, hu⟩
          else .inr ⟨u, by rwa [← hT.compl_splitSide hadj]⟩
      left_inv := fun
        | .inl x => by simp [x.2]
        | .inr y => by
          have hnot : y.1 ∉ hT.splitSide v w :=
            Set.disjoint_left.mp (hT.disjoint_splitSide hadj).symm y.2
          simp [hnot]
      right_inv := fun u ↦ by classical by_cases hu : u ∈ hT.splitSide v w <;> simp [hu] }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | x <;> rcases b with y | y
    · exact Iff.rfl
    · change T.Adj x.1 y.1 ↔ x = ⟨v, _⟩ ∧ y = ⟨w, _⟩
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact ⟨fun hxy ↦ hT.eq_endpoints_of_adj_of_mem_splitSide hadj hxy x.2 y.2,
        fun ⟨hx, hy⟩ ↦ by dsimp at hx hy; rw [hx, hy]; exact hadj⟩
    · change T.Adj x.1 y.1 ↔ x = ⟨w, _⟩ ∧ y = ⟨v, _⟩
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact ⟨fun hxy ↦ hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm hxy x.2 y.2,
        fun ⟨hx, hy⟩ ↦ by dsimp at hx hy; rw [hx, hy]; exact hadj.symm⟩
    · exact Iff.rfl
@[simp, grind =] theorem joinSplitSideIso_apply_inl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w) (x : hT.splitSide v w) :
    joinSplitSideIso hT hadj (.inl x) = x.1 := rfl
@[simp, grind =] theorem joinSplitSideIso_apply_inr {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w) (y : hT.splitSide w v) :
    joinSplitSideIso hT hadj (.inr y) = y.1 := rfl
@[simp] theorem joinSplitSideIso_map_bridge {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w) :
    Sym2.map (joinSplitSideIso hT hadj)
      s(.inl ⟨v, hT.self_mem_splitSide v w⟩, .inr ⟨w, hT.self_mem_splitSide w v⟩) = s(v, w) := rfl
/-- Any graph isomorphism `α : G ≃g H` between trees induces a `TreeRootedIso` between the
`splitSide` subtrees along any edge `u ~ v` and its image `α u ~ α v`. -/
def splitSideRootedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (α : G ≃g H) {u v : V} (huv : G.Adj u v) :
    TreeRootedIso (isTree_induce_splitSide hG u v) ⟨u, hG.self_mem_splitSide u v⟩
      (isTree_induce_splitSide hH (α u) (α v)) ⟨α u, hH.self_mem_splitSide (α u) (α v)⟩ where
  toFun x := ⟨α x.1, by
    rw [hH.mem_splitSide_iff_dist_lt (α.map_rel_iff.mpr huv), α.dist_eq, α.dist_eq]
    exact (hG.mem_splitSide_iff_dist_lt huv).mp x.2⟩
  invFun y := ⟨α.symm y.1, by
    rw [hG.mem_splitSide_iff_dist_lt huv, ← α.dist_eq, ← α.dist_eq, α.apply_symm_apply]
    exact (hH.mem_splitSide_iff_dist_lt (α.map_rel_iff.mpr huv)).mp y.2⟩
  left_inv x := Subtype.ext (α.symm_apply_apply x.1)
  right_inv y := Subtype.ext (α.apply_symm_apply y.1)
  map_rel_iff' := α.map_rel_iff
  map_root' := rfl
/-- Every `Sum.inl x` lies on the `Sum.inl r₁`-side when splitting `joinRootedTrees G₁ G₂ r₁ r₂`
along `Sum.inl r₁ ~ Sum.inr r₂`. -/
theorem inl_mem_splitSide_joinRootedTrees {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (x : V₁) :
    Sum.inl x ∈ (isTree_joinRootedTrees h₁ h₂ r₁ r₂).splitSide (.inl r₁) (.inr r₂) := by
  let hJ := isTree_joinRootedTrees h₁ h₂ r₁ r₂
  let emb : G₁ ↪g joinRootedTrees G₁ G₂ r₁ r₂ := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  let p := (h₁.uniquePath r₁ x).map emb.toHom
  have hp_path : p.IsPath := (h₁.uniquePath_isPath r₁ x).map emb.injective
  have hinr : Sum.inr r₂ ∉ p.support := by
    rw [Walk.support_map, List.mem_map]; rintro ⟨_, -, h⟩; cases h
  have hadj : (joinRootedTrees G₁ G₂ r₁ r₂).Adj (.inr r₂) (emb.toHom r₁) := ⟨rfl, rfl⟩
  have hcons : (Walk.cons hadj p).IsPath := Walk.IsPath.cons hp_path hinr
  have hmem : emb.toHom r₁ ∈ (hJ.uniquePath (.inr r₂) (emb.toHom x)).support := by
    rw [← hJ.uniquePath_eq_of_isPath hcons, Walk.support_cons, List.mem_cons]
    exact Or.inr p.start_mem_support
  exact hmem
/-- Every `Sum.inr y` lies on the `Sum.inr r₂`-side when splitting `joinRootedTrees G₁ G₂ r₁ r₂`
along `Sum.inl r₁ ~ Sum.inr r₂`. -/
theorem inr_mem_splitSide_joinRootedTrees {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (y : V₂) :
    Sum.inr y ∈ (isTree_joinRootedTrees h₁ h₂ r₁ r₂).splitSide (.inr r₂) (.inl r₁) :=
  (splitSideRootedIso (isTree_joinRootedTrees h₂ h₁ r₂ r₁) (isTree_joinRootedTrees h₁ h₂ r₁ r₂)
    (joinRootedTreesSymmIso G₂ G₁ r₂ r₁) (joinRootedTrees_adj_roots G₂ G₁ r₂ r₁)
    ⟨.inl y, inl_mem_splitSide_joinRootedTrees h₂ h₁ r₂ r₁ y⟩).2
/-- Splitting `joinRootedTrees G₁ G₂ r₁ r₂` along `Sum.inl r₁ ~ Sum.inr r₂` puts precisely the
`Sum.inl` vertices on the `Sum.inl r₁`-side. -/
theorem mem_splitSide_joinRootedTrees_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (z : V₁ ⊕ V₂) :
    z ∈ (isTree_joinRootedTrees h₁ h₂ r₁ r₂).splitSide (.inl r₁) (.inr r₂) ↔
      ∃ x : V₁, z = .inl x := by
  rcases z with x | y
  · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ inl_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ x⟩
  · refine ⟨fun hy ↦ False.elim ?_, fun ⟨_, h⟩ ↦ by cases h⟩
    exact Set.disjoint_left.mp ((isTree_joinRootedTrees h₁ h₂ r₁ r₂).disjoint_splitSide
      (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂)) hy (inr_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ y)
/-- Splitting `joinRootedTrees G₁ G₂ r₁ r₂` along `Sum.inl r₁ ~ Sum.inr r₂` puts precisely the
`Sum.inr` vertices on the `Sum.inr r₂`-side. -/
theorem mem_splitSide_joinRootedTrees_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) (z : V₁ ⊕ V₂) :
    z ∈ (isTree_joinRootedTrees h₁ h₂ r₁ r₂).splitSide (.inr r₂) (.inl r₁) ↔
      ∃ y : V₂, z = .inr y := by
  rcases z with x | y
  · refine ⟨fun hx ↦ False.elim ?_, fun ⟨_, h⟩ ↦ by cases h⟩
    exact Set.disjoint_left.mp ((isTree_joinRootedTrees h₁ h₂ r₁ r₂).disjoint_splitSide
      (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂)) (inl_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ x) hx
  · exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ inr_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ y⟩
/-- **Join-then-split left recovery**: splitting `joinRootedTrees G₁ G₂ r₁ r₂` along
`Sum.inl r₁ ~ Sum.inr r₂` recovers `(G₁, r₁)` up to `TreeRootedIso` on the `Sum.inl r₁`-side. -/
def joinRootedTreesSplitLeftIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    TreeRootedIso h₁ r₁
      (isTree_induce_splitSide (isTree_joinRootedTrees h₁ h₂ r₁ r₂) (.inl r₁) (.inr r₂))
      ⟨.inl r₁, (isTree_joinRootedTrees h₁ h₂ r₁ r₂).self_mem_splitSide (.inl r₁) (.inr r₂)⟩ where
  toFun x := ⟨.inl x, inl_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ x⟩
  invFun
    | ⟨.inl x, _⟩ => x
    | ⟨.inr y, hy⟩ => False.elim <| Set.disjoint_left.mp
        ((isTree_joinRootedTrees h₁ h₂ r₁ r₂).disjoint_splitSide
          (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂))
        hy (inr_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ y)
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr y, hy⟩ => False.elim <| Set.disjoint_left.mp
        ((isTree_joinRootedTrees h₁ h₂ r₁ r₂).disjoint_splitSide
          (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂))
        hy (inr_mem_splitSide_joinRootedTrees h₁ h₂ r₁ r₂ y)
  map_rel_iff' := Iff.rfl
  map_root' := rfl
/-- **Join-then-split right recovery**: splitting `joinRootedTrees G₁ G₂ r₁ r₂` along
`Sum.inl r₁ ~ Sum.inr r₂` recovers `(G₂, r₂)` up to `TreeRootedIso` on the `Sum.inr r₂`-side. -/
def joinRootedTreesSplitRightIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    TreeRootedIso h₂ r₂
      (isTree_induce_splitSide (isTree_joinRootedTrees h₁ h₂ r₁ r₂) (.inr r₂) (.inl r₁))
      ⟨.inr r₂, (isTree_joinRootedTrees h₁ h₂ r₁ r₂).self_mem_splitSide (.inr r₂) (.inl r₁)⟩ :=
  (joinRootedTreesSplitLeftIso h₂ h₁ r₂ r₁).trans
    (splitSideRootedIso (isTree_joinRootedTrees h₂ h₁ r₂ r₁) (isTree_joinRootedTrees h₁ h₂ r₁ r₂)
      (joinRootedTreesSymmIso G₂ G₁ r₂ r₁) (joinRootedTrees_adj_roots G₂ G₁ r₂ r₁))

section ExtractRootedIsos
variable {W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
/-- Left `TreeRootedIso` extracted from a graph isomorphism between two `joinRootedTrees`
mapping `Sum.inl r₁ ↦ Sum.inl s₁` and `Sum.inr r₂ ↦ Sum.inr s₂`. -/
def joinRootedTreesLeftIsoOfIso (h₁ : G₁.IsTree) (h₂ : G₂.IsTree)
    (hH₁ : H₁.IsTree) (hH₂ : H₂.IsTree) {r₁ : V₁} {r₂ : V₂} {s₁ : W₁} {s₂ : W₂}
    (α : joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees H₁ H₂ s₁ s₂)
    (hα₁ : α (.inl r₁) = .inl s₁) (hα₂ : α (.inr r₂) = .inr s₂) :
    TreeRootedIso h₁ r₁ hH₁ s₁ := by
  let hJG := isTree_joinRootedTrees h₁ h₂ r₁ r₂
  let hJH := isTree_joinRootedTrees hH₁ hH₂ s₁ s₂
  have hcast :
      TreeRootedIso (isTree_induce_splitSide hJH (α (.inl r₁)) (α (.inr r₂)))
        ⟨α (.inl r₁), hJH.self_mem_splitSide _ _⟩
        (isTree_induce_splitSide hJH (.inl s₁) (.inr s₂))
        ⟨.inl s₁, hJH.self_mem_splitSide _ _⟩ := by
    rw [hα₁, hα₂]; exact TreeRootedIso.refl _ _
  exact (joinRootedTreesSplitLeftIso h₁ h₂ r₁ r₂).trans
    (((splitSideRootedIso hJG hJH α (joinRootedTrees_adj_roots G₁ G₂ r₁ r₂)).trans hcast).trans
      (joinRootedTreesSplitLeftIso hH₁ hH₂ s₁ s₂).symm)
/-- Right `TreeRootedIso` extracted from a graph isomorphism between two `joinRootedTrees`
mapping `Sum.inl r₁ ↦ Sum.inl s₁` and `Sum.inr r₂ ↦ Sum.inr s₂`. -/
def joinRootedTreesRightIsoOfIso (h₁ : G₁.IsTree) (h₂ : G₂.IsTree)
    (hH₁ : H₁.IsTree) (hH₂ : H₂.IsTree) {r₁ : V₁} {r₂ : V₂} {s₁ : W₁} {s₂ : W₂}
    (α : joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees H₁ H₂ s₁ s₂)
    (hα₁ : α (.inl r₁) = .inl s₁) (hα₂ : α (.inr r₂) = .inr s₂) :
    TreeRootedIso h₂ r₂ hH₂ s₂ :=
  joinRootedTreesLeftIsoOfIso h₂ h₁ hH₂ hH₁
    ((joinRootedTreesSymmIso G₂ G₁ r₂ r₁).trans (α.trans (joinRootedTreesSymmIso H₁ H₂ s₁ s₂)))
    (by simp [hα₂]) (by simp [hα₁])
/-- Any graph isomorphism between `joinRootedTrees G₁ G₂ r₁ r₂` and `joinRootedTrees H₁ H₂ s₁ s₂`
preserving the ordered root pair `(Sum.inl r₁, Sum.inr r₂)` induces rooted tree isomorphisms on both
factors. -/
theorem nonempty_treeRootedIso_of_joinRootedTrees_iso (h₁ : G₁.IsTree) (h₂ : G₂.IsTree)
    (hH₁ : H₁.IsTree) (hH₂ : H₂.IsTree) {r₁ : V₁} {r₂ : V₂} {s₁ : W₁} {s₂ : W₂}
    (α : joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees H₁ H₂ s₁ s₂)
    (hα₁ : α (.inl r₁) = .inl s₁) (hα₂ : α (.inr r₂) = .inr s₂) :
    Nonempty (TreeRootedIso h₁ r₁ hH₁ s₁) ∧ Nonempty (TreeRootedIso h₂ r₂ hH₂ s₂) :=
  ⟨⟨joinRootedTreesLeftIsoOfIso h₁ h₂ hH₁ hH₂ α hα₁ hα₂⟩,
    ⟨joinRootedTreesRightIsoOfIso h₁ h₂ hH₁ hH₂ α hα₁ hα₂⟩⟩
/-- Any graph isomorphism between `joinRootedTrees G₁ G₂ r₁ r₂` and `joinRootedTrees H₁ H₂ s₁ s₂`
preserving the unordered bridge edge `s(Sum.inl r₁, Sum.inr r₂)` induces rooted tree isomorphisms
either directly or after swapping the two factors. -/
theorem nonempty_treeRootedIso_of_joinRootedTrees_bridge_eq (h₁ : G₁.IsTree) (h₂ : G₂.IsTree)
    (hH₁ : H₁.IsTree) (hH₂ : H₂.IsTree) {r₁ : V₁} {r₂ : V₂} {s₁ : W₁} {s₂ : W₂}
    (α : joinRootedTrees G₁ G₂ r₁ r₂ ≃g joinRootedTrees H₁ H₂ s₁ s₂)
    (hbr : Sym2.map α s(.inl r₁, .inr r₂) = s(.inl s₁, .inr s₂)) :
    (Nonempty (TreeRootedIso h₁ r₁ hH₁ s₁) ∧ Nonempty (TreeRootedIso h₂ r₂ hH₂ s₂)) ∨
      (Nonempty (TreeRootedIso h₁ r₁ hH₂ s₂) ∧ Nonempty (TreeRootedIso h₂ r₂ hH₁ s₁)) := by
  change s(α (.inl r₁), α (.inr r₂)) = s(.inl s₁, .inr s₂) at hbr
  rcases Sym2.eq_iff.mp hbr with ⟨hα₁, hα₂⟩ | ⟨hα₁, hα₂⟩
  · exact Or.inl (nonempty_treeRootedIso_of_joinRootedTrees_iso h₁ h₂ hH₁ hH₂ α hα₁ hα₂)
  · exact Or.inr (nonempty_treeRootedIso_of_joinRootedTrees_iso h₁ h₂ hH₂ hH₁
      (α.trans (joinRootedTreesSymmIso H₁ H₂ s₁ s₂)) (by simp [hα₁]) (by simp [hα₂]))

end ExtractRootedIsos
end JoinRootedTrees

/-! ### 4. Children vs Degree and $S$-Trees -/

section STrees
/-- At the root `o` of a locally finite tree `T`, every neighbor of `o` is a child of `o`, so
`(hT.childrenFinset o o).card = T.degree o`. -/
theorem card_childrenFinset_self {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) : (hT.childrenFinset o o).card = T.degree o := by
  rw [← T.card_neighborFinset_eq_degree o]; congr 1; ext v
  rw [hT.mem_childrenFinset_iff, mem_neighborFinset, hT.isChild_def]
  exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, hT.isAncestor_root o v⟩⟩
/-- At any non-root vertex `v ≠ o` of a locally finite tree `T`, the neighbors of `v` consist of
its unique parent together with its children, so `(hT.childrenFinset o v).card + 1 = T.degree v`. -/
theorem card_childrenFinset_add_one_eq_degree {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o v : V} (hv : v ≠ o) :
    (hT.childrenFinset o v).card + 1 = T.degree v := by
  classical
  have hnotmem : hT.treeParent o v ∉ hT.childrenFinset o v := fun hmem ↦
    (hT.notMem_sector_of_isChild (hT.isChild_treeParent hv))
      (hT.mem_childrenFinset_iff.mp hmem).isAncestor
  have hneigh : T.neighborFinset v = insert (hT.treeParent o v) (hT.childrenFinset o v) := by
    ext w; rw [mem_neighborFinset, Finset.mem_insert, hT.mem_childrenFinset_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hvw | hwv
      · exact Or.inr hvw
      · exact Or.inl (hwv.unique_parent (hT.isChild_treeParent hv))
    · rcases h with rfl | hchild
      · exact (hT.adj_treeParent hv).symm
      · exact hchild.adj
  rw [← T.card_neighborFinset_eq_degree v, hneigh, Finset.card_insert_of_notMem hnotmem]
/-- A rooted tree `(T, o)` is an **$S$-tree** if no vertex has a unique child relative to `o`. -/
def IsSTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V) : Prop :=
  ∀ v : V, ¬ ∃! c : V, hT.IsChild o v c
/-- Definitional unfolding of `Papers.arxiv_2305_03157.IsSTree`. -/
theorem isSTree_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    IsSTree hT o = ∀ v : V, ¬ ∃! c : V, hT.IsChild o v c := rfl
@[grind =] theorem isSTree_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {o : V} :
    IsSTree hT o ↔ ∀ v : V, ¬ ∃! c : V, hT.IsChild o v c := Iff.rfl
private theorem card_eq_one_iff_existsUnique_mem {α : Type*} (s : Finset α) :
    s.card = 1 ↔ ∃! a : α, a ∈ s := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, by simp [ha], fun b hb ↦ by simpa [ha] using hb⟩,
    fun ⟨a, ha, huniq⟩ ↦ ⟨a, Finset.ext fun b ↦ ?_⟩⟩
  rw [Finset.mem_singleton]; exact ⟨fun hb ↦ huniq b hb, fun hba ↦ hba ▸ ha⟩
/-- On a locally finite (in particular, finite) tree, `(T, o)` is an $S$-tree if and only if no
vertex has child finset of cardinality $1$. -/
theorem isSTree_iff_card_childrenFinset_ne_one {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o : V} :
    IsSTree hT o ↔ ∀ v : V, (hT.childrenFinset o v).card ≠ 1 := by
  refine forall_congr' fun v ↦ not_congr ?_
  rw [card_eq_one_iff_existsUnique_mem]
  exact existsUnique_congr fun _ ↦ hT.mem_childrenFinset_iff.symm
/-- **Degree characterization of $S$-trees**: a locally finite (in particular, finite) rooted tree
`(T, o)` is an $S$-tree if and only if the root does not have degree $1$ and no non-root vertex has
degree $2$. -/
theorem isSTree_iff_degree {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} :
    IsSTree hT o ↔ T.degree o ≠ 1 ∧ ∀ v : V, v ≠ o → T.degree v ≠ 2 := by
  rw [isSTree_iff_card_childrenFinset_ne_one]
  refine ⟨fun h ↦ ⟨card_childrenFinset_self hT o ▸ h o, fun v hv ↦ ?_⟩,
    fun ⟨ho, hne⟩ v ↦ ?_⟩
  · have := card_childrenFinset_add_one_eq_degree hT hv; have := h v; omega
  · by_cases hv : v = o
    · subst hv; rw [card_childrenFinset_self hT v]; exact ho
    · have := card_childrenFinset_add_one_eq_degree hT hv; have := hne v hv; omega
private theorem treeRootedIso_imp_isSTree {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree}
    {o₁ : V₁} {o₂ : V₂} (f : TreeRootedIso hT₁ o₁ hT₂ o₂) (hs : IsSTree hT₁ o₁) :
    IsSTree hT₂ o₂ := fun w ⟨c, hwc, huniq⟩ ↦
  hs (f.symm w) ⟨f.symm c,
    f.map_isChild_iff.mp (by rwa [f.apply_symm_apply, f.apply_symm_apply]),
    fun c' hc' ↦ by
      have hfc' : hT₂.IsChild o₂ w (f c') := by
        have h := f.map_isChild_iff.mpr hc'; rwa [f.apply_symm_apply] at h
      calc c' = f.symm (f c') := (f.symm_apply_apply c').symm
        _ = f.symm c := congrArg f.symm (huniq (f c') hfc')⟩
/-- Rooted tree isomorphisms preserve the $S$-tree property. -/
theorem treeRootedIso_isSTree_iff {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {hT₁ : T₁.IsTree} {hT₂ : T₂.IsTree} {o₁ : V₁} {o₂ : V₂}
    (e : TreeRootedIso hT₁ o₁ hT₂ o₂) : IsSTree hT₁ o₁ ↔ IsSTree hT₂ o₂ :=
  ⟨treeRootedIso_imp_isSTree e, treeRootedIso_imp_isSTree e.symm⟩
/-- **Recursive sector characterization of $S$-trees**: `(T, o)` is an $S$-tree if and only if the
root `o` does not have a unique child and every first-level child-sector subtree is an $S$-tree. -/
theorem isSTree_iff_root_and_sectors {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    IsSTree hT o ↔ (¬ ∃! c : V, hT.IsChild o o c) ∧
      ∀ c : hT.children o o, IsSTree (hT.isTree_sectorGraph o c.1) (hT.sectorRoot o c.1) := by
  have sector_uniq : ∀ (c : hT.children o o) (x : hT.sector o c.1),
      (∃! y : hT.sector o c.1,
          (hT.isTree_sectorGraph o c.1).IsChild (hT.sectorRoot o c.1) x y) ↔
        (∃! w : V, hT.IsChild o x.1 w) := fun c x ↦
    ⟨fun ⟨y, hxy, huniq⟩ ↦ ⟨y.1, hT.isChild_sectorGraph_iff.mp hxy, fun w hw ↦
        congrArg Subtype.val (huniq ⟨w, hT.isAncestor_trans x.2 hw.isAncestor⟩
          (hT.isChild_sectorGraph_iff.mpr hw))⟩,
      fun ⟨w, hxw, huniq⟩ ↦ ⟨⟨w, hT.isAncestor_trans x.2 hxw.isAncestor⟩,
        hT.isChild_sectorGraph_iff.mpr hxw,
        fun y hy ↦ Subtype.ext (huniq y.1 (hT.isChild_sectorGraph_iff.mp hy))⟩⟩
  refine ⟨fun hs ↦ ⟨hs o, fun c x hx ↦ hs x.1 ((sector_uniq c x).mp hx)⟩,
    fun ⟨ho, hsec⟩ v ↦ ?_⟩
  by_cases hv : v = o
  · subst hv; exact ho
  · let p := (hT.sigmaChildrenSectorEquiv o o).symm ⟨v, hT.isAncestor_root o v, hv⟩
    have hp : p.2.1 = v := hT.sigmaChildrenSectorEquiv_symm_snd_val o o _
    rw [← hp, ← sector_uniq p.1 p.2]; exact hsec p.1 p.2
/-- Joining two locally finite rooted trees `(G₁, r₁)` and `(G₂, r₂)` by an edge between their roots
yields a tree with no vertices of degree $2$ if and only if both `(G₁, r₁)` and `(G₂, r₂)` are
$S$-trees. -/
theorem forall_degree_ne_two_joinRootedTrees_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    [(joinRootedTrees G₁ G₂ r₁ r₂).LocallyFinite] :
    (∀ z : V₁ ⊕ V₂, (joinRootedTrees G₁ G₂ r₁ r₂).degree z ≠ 2) ↔
      IsSTree h₁ r₁ ∧ IsSTree h₂ r₂ := by
  rw [isSTree_iff_degree, isSTree_iff_degree]
  refine ⟨fun h ↦ ⟨⟨?_, fun x hx ↦ ?_⟩, ⟨?_, fun y hy ↦ ?_⟩⟩,
    fun ⟨⟨hr₁, h₁_ne⟩, ⟨hr₂, h₂_ne⟩⟩ z ↦ ?_⟩
  · have := h (.inl r₁); rw [degree_joinRootedTrees_inl_root] at this; omega
  · have := h (.inl x); rwa [degree_joinRootedTrees_inl_of_ne G₁ G₂ r₂ hx] at this
  · have := h (.inr r₂); rw [degree_joinRootedTrees_inr_root] at this; omega
  · have := h (.inr y); rwa [degree_joinRootedTrees_inr_of_ne G₁ G₂ r₁ hy] at this
  · rcases z with x | y
    · by_cases hx : x = r₁
      · subst hx; rw [degree_joinRootedTrees_inl_root]; omega
      · rw [degree_joinRootedTrees_inl_of_ne G₁ G₂ r₂ hx]; exact h₁_ne x hx
    · by_cases hy : y = r₂
      · subst hy; rw [degree_joinRootedTrees_inr_root]; omega
      · rw [degree_joinRootedTrees_inr_of_ne G₁ G₂ r₁ hy]; exact h₂_ne y hy
/-- Descended $S$-tree predicate on `UnlabeledRootedTree`. -/
def UnlabeledRootedTree.IsSTree : UnlabeledRootedTree → Prop :=
  Quotient.lift (fun x ↦ Papers.arxiv_2305_03157.IsSTree x.2.2 x.2.1.2) fun _ _ ⟨e⟩ ↦
    propext (treeRootedIso_isSTree_iff e)
/-- Definitional unfolding of `UnlabeledRootedTree.IsSTree`. -/
theorem UnlabeledRootedTree.isSTree_def (t : UnlabeledRootedTree) :
    t.IsSTree = Quotient.lift (s := unlabeledRootedTreeSetoid)
      (fun x ↦ Papers.arxiv_2305_03157.IsSTree x.2.2 x.2.1.2)
      (fun _ _ ⟨e⟩ ↦ propext (treeRootedIso_isSTree_iff e)) t := rfl
@[simp, grind =] theorem isSTree_toUnlabeledRootedTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : (toUnlabeledRootedTree hT o).IsSTree ↔ IsSTree hT o :=
  (treeRootedIso_isSTree_iff (isoFinRep hT o)).symm
/-- An unlabeled rooted tree `t` is an $S$-tree if and only if its child-sector multiset has
cardinality different from $1$ and every member of that multiset is an $S$-tree. -/
theorem UnlabeledRootedTree.isSTree_iff_decomp (t : UnlabeledRootedTree) :
    t.IsSTree ↔ (unlabeledRootedTreeEquivMultiset t).card ≠ 1 ∧
      ∀ s ∈ unlabeledRootedTreeEquivMultiset t, s.IsSTree := by
  induction t using UnlabeledRootedTree.ind with
  | mk T hT o =>
    classical
    rw [isSTree_toUnlabeledRootedTree, isSTree_iff_root_and_sectors hT o,
      card_unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree]
    have hcard : (¬ ∃! c : Fin _, hT.IsChild o o c) ↔ (hT.childrenFinset o o).card ≠ 1 := by
      refine not_congr ?_
      rw [card_eq_one_iff_existsUnique_mem]
      exact existsUnique_congr fun _ ↦ hT.mem_childrenFinset_iff.symm
    have hmem : (∀ c : hT.children o o,
          Papers.arxiv_2305_03157.IsSTree (hT.isTree_sectorGraph o c.1)
            (hT.sectorRoot o c.1)) ↔
        ∀ s ∈ unlabeledRootedTreeEquivMultiset (toUnlabeledRootedTree hT o), s.IsSTree := by
      rw [unlabeledRootedTreeEquivMultiset_toUnlabeledRootedTree]
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, isSTree_toUnlabeledRootedTree]
    exact and_congr hcard hmem
/-- The subtype of **unlabeled finite $S$-trees**: isomorphism classes of finite vertex-rooted trees
in which no vertex has a unique child. -/
abbrev UnlabeledSTree : Type := {t : UnlabeledRootedTree // t.IsSTree}
/-- The **size** (number of vertices) of an unlabeled $S$-tree. -/
def UnlabeledSTree.size (t : UnlabeledSTree) : ℕ := t.1.size
/-- Definitional unfolding of `UnlabeledSTree.size`. -/
theorem UnlabeledSTree.size_def (t : UnlabeledSTree) : t.size = t.1.size := rfl
@[simp, grind =] theorem UnlabeledSTree.size_mk (t : UnlabeledRootedTree) (ht : t.IsSTree) :
    UnlabeledSTree.size ⟨t, ht⟩ = t.size := rfl
/-- Every unlabeled $S$-tree has positive size. -/
theorem UnlabeledSTree.size_pos (t : UnlabeledSTree) : 0 < t.size := t.1.size_pos
/-- For every $n \in \mathbb{N}$, there are only finitely many unlabeled $S$-trees of size $n$. -/
theorem hasFiniteSizeFibers_unlabeledSTree_size :
    HasFiniteSizeFibers UnlabeledSTree.size := fun n ↦
  (hasFiniteSizeFibers_unlabeledRootedTree_size n).preimage fun _ _ _ _ h ↦ Subtype.ext h
/-- **$S$-tree multiset decomposition**: canonical bijection between unlabeled $S$-trees and
multisets of unlabeled $S$-trees of cardinality different from $1$. -/
noncomputable def unlabeledSTreeEquivMultiset :
    UnlabeledSTree ≃ {m : Multiset UnlabeledSTree // m.card ≠ 1} where
  toFun t :=
    let h := (UnlabeledRootedTree.isSTree_iff_decomp t.1).mp t.2
    ⟨(unlabeledRootedTreeEquivMultiset t.1).pmap (fun s hs ↦ ⟨s, hs⟩) h.2, by
      rw [Multiset.card_pmap]; exact h.1⟩
  invFun m :=
    ⟨unlabeledRootedTreeEquivMultiset.symm (m.1.map Subtype.val), by
      rw [UnlabeledRootedTree.isSTree_iff_decomp,
        unlabeledRootedTreeEquivMultiset.apply_symm_apply, Multiset.card_map]
      refine ⟨m.2, fun s hs ↦ ?_⟩
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hs; exact u.2⟩
  left_inv t := by
    apply Subtype.ext; dsimp
    have hmap :
        ((unlabeledRootedTreeEquivMultiset t.1).pmap (fun s hs ↦ (⟨s, hs⟩ : UnlabeledSTree))
          ((UnlabeledRootedTree.isSTree_iff_decomp t.1).mp t.2).2).map Subtype.val =
        unlabeledRootedTreeEquivMultiset t.1 := by
      rw [Multiset.map_pmap, Multiset.pmap_eq_map _ _ _, Multiset.map_id']
    rw [hmap, unlabeledRootedTreeEquivMultiset.symm_apply_apply]
  right_inv m := by
    apply Subtype.ext; dsimp
    have h_eq : unlabeledRootedTreeEquivMultiset
        (unlabeledRootedTreeEquivMultiset.symm (m.1.map Subtype.val)) = m.1.map Subtype.val :=
      unlabeledRootedTreeEquivMultiset.apply_symm_apply _
    generalize_proofs hp; revert hp; rw [h_eq]; intro hp
    exact Multiset.map_injective Subtype.val_injective (by
      rw [Multiset.map_pmap, Multiset.pmap_eq_map _ _ _, Multiset.map_id'])
@[simp] theorem map_val_unlabeledSTreeEquivMultiset (t : UnlabeledSTree) :
    (unlabeledSTreeEquivMultiset t).1.map Subtype.val =
      unlabeledRootedTreeEquivMultiset t.1 := by
  dsimp [unlabeledSTreeEquivMultiset]
  rw [Multiset.map_pmap, Multiset.pmap_eq_map _ _ _, Multiset.map_id']
/-- **Size preservation of the $S$-tree multiset decomposition**: the size of any unlabeled $S$-tree
equals $1$ plus the sum of the sizes of its child-sector $S$-trees. -/
theorem size_eq_one_add_multisetSize_unlabeledSTree (t : UnlabeledSTree) :
    t.size = 1 + multisetSize UnlabeledSTree.size
      (unlabeledSTreeEquivMultiset t).1 := by
  rw [UnlabeledSTree.size_def, size_eq_one_add_multisetSize_decomp t.1]
  congr 1; rw [multisetSize_def, multisetSize_def,
    ← map_val_unlabeledSTreeEquivMultiset t, Multiset.map_map]; rfl

end STrees

end Papers.arxiv_2305_03157

end
