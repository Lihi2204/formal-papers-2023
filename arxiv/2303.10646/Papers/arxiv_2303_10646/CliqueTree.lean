module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.Finset.Max

/-!
# Nice Clique Trees for Chordal Graphs (`arXiv:2303.10646`, Section 2.1)

This module formalizes the core definitions and structural bridge of Section 2.1 (`sec:treedec`) of
Bousquet–Deschamps–Parreau (`arXiv:2303.10646`):

- Graph-theoretic tree decompositions (`SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`,
  reused directly from `PaperLib.Combinatorics.GraphMinor.Treewidth`), nice clique tree
  decompositions (`IsNiceCliqueTreeDecomp`), and the algebraic rooted `NiceCliqueTree` syntax
  with bridge `NiceCliqueTree.IsNiceCliqueTreeOf.toIsNiceCliqueTreeDecomp`.
- Subtree separation invariants (`NiceCliqueTree.SubtreeValid`,
  `NiceCliqueTree.IsNiceCliqueTreeOf.subtreeValid`) used by the bottom-up dynamic programming
  correctness proofs.
- `treewidth_eq_cliqueNum_sub_one_of_isChordal`.
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### Graph-theoretic nice clique tree decompositions -/

section GraphNiceCliqueTree

variable {V I : Type*}

/-- Classification of a node `i` in a rooted tree decomposition `(T, X)` with root `root` into one
of the four nice-clique-tree node types from `arXiv:2303.10646` (Lemmas `tree_dec_inter` and
`tree_dec`): leaf (`|X i| = 1`), introduce (`X i = insert v (X j)`), forget
(`X i = X j \ {v}`), or join (`X i = X i₁ = X i₂` with two distinct children). -/
@[expose, nolint defsWithUnderscore]
def IsNiceNode {T : SimpleGraph I} (hT : T.IsTree) (X : I → Set V) (root i : I) : Prop :=
  (hT.children root i = ∅ ∧ (X i).ncard = 1) ∨
  (∃ j, hT.children root i = {j} ∧ ∃ v, v ∉ X j ∧ X i = insert v (X j)) ∨
  (∃ j, hT.children root i = {j} ∧ ∃ v ∈ X j, X i = X j \ {v}) ∨
  (∃ i₁ i₂, i₁ ≠ i₂ ∧ hT.children root i = {i₁, i₂} ∧ X i = X i₁ ∧ X i = X i₂)

/-- A graph-theoretic *nice clique tree decomposition* of `G` (`arXiv:2303.10646`,
Lemmas `tree_dec_inter` and `tree_dec`): a tree decomposition `(T, X)` rooted at `root` whose
bags are all cliques of `G` and whose every node satisfies `IsNiceNode`. -/
@[expose, nolint defsWithUnderscore]
def IsNiceCliqueTreeDecomp (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (root : I) : Prop :=
  ∃ hTD : G.IsTreeDecomposition T X,
    (∀ i : I, G.IsClique (X i)) ∧ ∀ i : I, IsNiceNode hTD.isTree X root i

/-- In a nice clique tree decomposition, every child's bag either equals its parent's bag, or
differs from it by inserting or deleting a single vertex. -/
theorem IsNiceCliqueTreeDecomp.bag_diff_child {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {root : I} (h : IsNiceCliqueTreeDecomp G T X root) {p c : I}
    (hc : h.1.isTree.IsChild root p c) :
    X p = X c ∨ (∃ v, v ∉ X c ∧ X p = insert v (X c)) ∨ (∃ v ∈ X c, X p = X c \ {v}) := by
  have hc_mem : c ∈ h.1.isTree.children root p := hc
  rcases h.2.2 p with ⟨hemp, -⟩ | ⟨j, hj, v, hv, hEq⟩ | ⟨j, hj, v, hv, hEq⟩ |
      ⟨i₁, i₂, -, hij, h1, h2⟩
  · rw [hemp] at hc_mem; exact hc_mem.elim
  · rw [hj, Set.mem_singleton_iff] at hc_mem
    subst hc_mem; exact Or.inr (Or.inl ⟨v, hv, hEq⟩)
  · rw [hj, Set.mem_singleton_iff] at hc_mem
    subst hc_mem; exact Or.inr (Or.inr ⟨v, hv, hEq⟩)
  · rw [hij, Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact Or.inl h1
    · exact Or.inl h2

/-- Across any tree edge `u ~ w` in a nice clique tree decomposition, `X u \ X w` is a
subsingleton (has at most one element). -/
theorem IsNiceCliqueTreeDecomp.sdiff_subsingleton_of_adj {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {root : I} (h : IsNiceCliqueTreeDecomp G T X root) {u w : I}
    (hadj : T.Adj u w) : (X u \ X w).Subsingleton := by
  rcases h.1.isTree.adj_iff_isChild_or_isChild.mp hadj with hchild | hchild
  · rcases h.bag_diff_child hchild with hEq | ⟨v, -, hEq⟩ | ⟨v, -, hEq⟩
    · rw [hEq, Set.sdiff_self]; exact Set.subsingleton_empty
    · rw [hEq]
      intro a ha b hb
      rcases Set.mem_insert_iff.mp ha.1 with rfl | ha'
      · rcases Set.mem_insert_iff.mp hb.1 with rfl | hb'
        · rfl
        · exact (hb.2 hb').elim
      · exact (ha.2 ha').elim
    · rw [hEq]
      intro a ha
      exact (ha.2 ha.1.1).elim
  · rcases h.bag_diff_child hchild with hEq | ⟨v, -, hEq⟩ | ⟨v, -, hEq⟩
    · rw [hEq, Set.sdiff_self]; exact Set.subsingleton_empty
    · rw [hEq]
      intro a ha
      exact (ha.2 (Set.mem_insert_of_mem v ha.1)).elim
    · rw [hEq]
      intro a ha b hb
      have hav : a = v := by
        by_contra hne; exact ha.2 ⟨ha.1, hne⟩
      have hbv : b = v := by
        by_contra hne; exact hb.2 ⟨hb.1, hne⟩
      exact hav.trans hbv.symm

/-- On a finite chordal graph, the treewidth equals the clique number minus one
(`arXiv:2303.10646`, Section 1). -/
theorem treewidth_eq_cliqueNum_sub_one_of_isChordal [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : G.treewidth = G.cliqueNum - 1 :=
  hG.treewidth_eq_cliqueNum_sub_one

end GraphNiceCliqueTree

/-! ### Algebraic rooted nice clique trees -/

/-- Algebraic inductive representation of a rooted nice clique tree over vertex type `V`
(`arXiv:2303.10646`, Section 2.1): leaves carry a singleton vertex, introduce nodes add a fresh
vertex adjacent to the child bag, forget nodes remove a vertex while keeping the bag nonempty,
and join nodes merge two subtrees with identical bags. -/
inductive NiceCliqueTree (V : Type*)
  | leaf (v : V) : NiceCliqueTree V
  | introduce (v : V) (child : NiceCliqueTree V) : NiceCliqueTree V
  | forget (v : V) (child : NiceCliqueTree V) : NiceCliqueTree V
  | join (left right : NiceCliqueTree V) : NiceCliqueTree V
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore] instDecidableEqNiceCliqueTree
  instDecidableEqNiceCliqueTree.decEq instReprNiceCliqueTree instReprNiceCliqueTree.repr

namespace NiceCliqueTree

variable {V : Type*}

/-- Number of nodes in a `NiceCliqueTree`. -/
@[expose, nolint defsWithUnderscore]
def size : NiceCliqueTree V → ℕ
  | .leaf _ => 1
  | .introduce _ c => c.size + 1
  | .forget _ c => c.size + 1
  | .join l r => l.size + r.size + 1

@[simp] theorem size_leaf (v : V) : (leaf v).size = 1 := rfl
@[simp] theorem size_introduce (v : V) (c : NiceCliqueTree V) :
    (introduce v c).size = c.size + 1 := rfl
@[simp] theorem size_forget (v : V) (c : NiceCliqueTree V) :
    (forget v c).size = c.size + 1 := rfl
@[simp] theorem size_join (l r : NiceCliqueTree V) :
    (join l r).size = l.size + r.size + 1 := rfl

/-- Every `NiceCliqueTree` has at least one node. -/
theorem size_pos (T : NiceCliqueTree V) : 0 < T.size := by
  cases T <;> simp

/-- Parent index function on `Fin T.size` (root `0` maps to `0`, every `i > 0` maps to `< i`). -/
private def nodeParent : (T : NiceCliqueTree V) → Fin T.size → Fin T.size
  | .leaf _, i => i
  | .introduce _ c, i =>
      if h0 : i.1 = 0 then ⟨0, by simp⟩
      else if h1 : i.1 = 1 then ⟨0, by simp⟩
      else
        let p := nodeParent c ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
        ⟨p.1 + 1, by simp only [size]; have := p.2; omega⟩
  | .forget _ c, i =>
      if h0 : i.1 = 0 then ⟨0, by simp⟩
      else if h1 : i.1 = 1 then ⟨0, by simp⟩
      else
        let p := nodeParent c ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
        ⟨p.1 + 1, by simp only [size]; have := p.2; omega⟩
  | .join l r, i =>
      if h0 : i.1 = 0 then ⟨0, by simp⟩
      else if hl : i.1 - 1 < l.size then
        if h1 : i.1 = 1 then ⟨0, by simp⟩
        else
          let p := nodeParent l ⟨i.1 - 1, hl⟩
          ⟨p.1 + 1, by simp only [size]; have := p.2; omega⟩
      else
        if hr1 : i.1 = 1 + l.size then ⟨0, by simp⟩
        else
          let p := nodeParent r ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩
          ⟨p.1 + 1 + l.size, by simp only [size]; have := p.2; omega⟩

private lemma nodeParent_lt (T : NiceCliqueTree V) (i : Fin T.size) (hi : 0 < i.1) :
    (nodeParent T i).1 < i.1 := by
  induction T with
  | leaf v =>
    have := i.2; simp only [size] at this; omega
  | introduce v c ih =>
    simp only [nodeParent]
    split_ifs with h0 h1
    · omega
    · omega
    · have hi' : i.1 - 1 < c.size := by have := i.2; simp only [size] at this; omega
      have hlt := ih ⟨i.1 - 1, hi'⟩ (by dsimp only; omega)
      dsimp only at hlt ⊢; omega
  | forget v c ih =>
    simp only [nodeParent]
    split_ifs with h0 h1
    · omega
    · omega
    · have hi' : i.1 - 1 < c.size := by have := i.2; simp only [size] at this; omega
      have hlt := ih ⟨i.1 - 1, hi'⟩ (by dsimp only; omega)
      dsimp only at hlt ⊢; omega
  | join l r ihl ihr =>
    simp only [nodeParent]
    split_ifs with h0 hl h1 hr1
    · omega
    · omega
    · have hlt := ihl ⟨i.1 - 1, hl⟩ (by dsimp only; omega)
      dsimp only at hlt ⊢; omega
    · omega
    · have hi' : i.1 - 1 - l.size < r.size := by have := i.2; simp only [size] at this; omega
      have hlt := ihr ⟨i.1 - 1 - l.size, hi'⟩ (by dsimp only; omega)
      dsimp only at hlt ⊢; omega

/-- Underlying tree graph defined by a strictly decreasing parent map `p : Fin m → Fin m`
(`p i < i` for every `i > 0`). -/
private def parentTree {m : ℕ} (p : Fin m → Fin m)
    (hp : ∀ i : Fin m, 0 < i.1 → (p i).1 < i.1) : SimpleGraph (Fin m) where
  Adj i j := (0 < i.1 ∧ p i = j) ∨ (0 < j.1 ∧ p j = i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨hi, heq⟩ | ⟨hi, heq⟩ <;>
    · have hlt := hp i hi; rw [heq] at hlt; omega⟩

private lemma parentTree_reachable_zero {m : ℕ} (hm : 0 < m) (p : Fin m → Fin m)
    (hp : ∀ i : Fin m, 0 < i.1 → (p i).1 < i.1) (i : Fin m) :
    (parentTree p hp).Reachable ⟨0, hm⟩ i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Reachable.refl _
    · have hlt : (p ⟨k, hk⟩).1 < k := hp ⟨k, hk⟩ hpos
      have hr := ih (p ⟨k, hk⟩).1 hlt (p ⟨k, hk⟩).2
      exact hr.trans (Adj.reachable (Or.inl ⟨hpos, rfl⟩)).symm

private lemma parentTree_isTree {m : ℕ} (hm : 0 < m) (p : Fin m → Fin m)
    (hp : ∀ i : Fin m, 0 < i.1 → (p i).1 < i.1) : (parentTree p hp).IsTree := by
  classical
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ (parentTree_reachable_zero hm p hp u).symm.trans
    (parentTree_reachable_zero hm p hp v), ⟨⟨0, hm⟩⟩⟩, ?_⟩
  intro u c hc
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image Fin.val hne
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let cr := c.rotate w hw_supp
  have hcr : cr.IsCycle := hc.rotate hw_supp
  have h1 : (parentTree p hp).Adj w cr.snd := cr.adj_snd hcr.not_nil
  have h2 : (parentTree p hp).Adj cr.penultimate w := cr.adj_penultimate hcr.not_nil
  have hsnd_le : cr.snd.1 ≤ w.1 := by
    apply hw_max
    rw [List.mem_toFinset]
    exact (Walk.mem_support_rotate_iff c w hw_supp).mp (cr.getVert_mem_support 1)
  have hpen_le : cr.penultimate.1 ≤ w.1 := by
    apply hw_max
    rw [List.mem_toFinset]
    exact (Walk.mem_support_rotate_iff c w hw_supp).mp (cr.getVert_mem_support (cr.length - 1))
  have hsnd_eq : p w = cr.snd := by
    rcases h1 with ⟨_, hpw⟩ | ⟨hs, hps⟩
    · exact hpw
    · have hlt := hp cr.snd hs; rw [hps] at hlt; omega
  have hpen_eq : p w = cr.penultimate := by
    rcases h2 with ⟨hp1, hpp⟩ | ⟨_, hpw⟩
    · have hlt := hp cr.penultimate hp1; rw [hpp] at hlt; omega
    · exact hpw
  exact hcr.snd_ne_penultimate (hsnd_eq.symm.trans hpen_eq)

private lemma parentTree_isChild_iff {m : ℕ} (hm : 0 < m) (p : Fin m → Fin m)
    (hp : ∀ i : Fin m, 0 < i.1 → (p i).1 < i.1) (w v : Fin m) :
    (parentTree_isTree hm p hp).IsChild ⟨0, hm⟩ w v ↔ 0 < v.1 ∧ p v = w := by
  let hT := parentTree_isTree hm p hp
  have hpath_le : ∀ j : Fin m,
      ∃ q : (parentTree p hp).Walk ⟨0, hm⟩ j, ∀ z ∈ q.support, z.1 ≤ j.1 := by
    intro ⟨r, hr⟩
    induction r using Nat.strongRecOn with
    | ind r ihr =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact ⟨.nil, fun z hz ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl⟩
      · have hlt := hp ⟨r, hr⟩ hrpos
        obtain ⟨q, hq⟩ := ihr (p ⟨r, hr⟩).1 hlt (p ⟨r, hr⟩).2
        have hadj : (parentTree p hp).Adj ⟨(p ⟨r, hr⟩).1, (p ⟨r, hr⟩).2⟩ ⟨r, hr⟩ :=
          Or.inr ⟨hrpos, rfl⟩
        refine ⟨q.concat hadj, fun z hz ↦ ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz' | rfl
        · exact (hq z hz').trans (Nat.le_of_lt hlt)
        · exact le_rfl
  have hp_child : ∀ i : Fin m, 0 < i.1 → hT.IsChild ⟨0, hm⟩ (p i) i := by
    intro i hi
    have hadj : (parentTree p hp).Adj (p i) i := Or.inr ⟨hi, rfl⟩
    rcases hT.adj_iff_isChild_or_isChild.mp hadj with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨q, hq⟩ := hpath_le (p i)
      have hq_eq : q.toPath.val = hT.uniquePath ⟨0, hm⟩ (p i) :=
        hT.uniquePath_eq_of_isPath q.toPath.property
      have hk_mem : i ∈ (hT.uniquePath ⟨0, hm⟩ (p i)).support := h2.isAncestor
      rw [← hq_eq] at hk_mem
      have hle := hq i (q.support_toPath_subset_support hk_mem)
      have hlt := hp i hi
      omega
  constructor
  · intro hc
    have hv_ne : v ≠ ⟨0, hm⟩ := hc.ne_root
    have hv_pos : 0 < v.1 := Nat.pos_of_ne_zero (fun h0 ↦ hv_ne (Fin.ext h0))
    exact ⟨hv_pos, (hp_child v hv_pos).unique_parent hc⟩
  · rintro ⟨hv_pos, rfl⟩
    exact hp_child v hv_pos

section Decidable

variable [DecidableEq V]

/-- Root bag `X_i` of a `NiceCliqueTree`. -/
@[expose, nolint defsWithUnderscore]
def bag : NiceCliqueTree V → Finset V
  | .leaf v => {v}
  | .introduce v c => insert v c.bag
  | .forget v c => c.bag.erase v
  | .join l _ => l.bag

@[simp] theorem bag_leaf (v : V) : (leaf v).bag = {v} := rfl
@[simp] theorem bag_introduce (v : V) (c : NiceCliqueTree V) :
    (introduce v c).bag = insert v c.bag := rfl
@[simp] theorem bag_forget (v : V) (c : NiceCliqueTree V) :
    (forget v c).bag = c.bag.erase v := rfl
@[simp] theorem bag_join (l r : NiceCliqueTree V) : (join l r).bag = l.bag := rfl

/-- Subtree vertex set `T(X_i)`: union of all bags in the subtree rooted at `T`. -/
@[expose, nolint defsWithUnderscore]
def subtreeVerts : NiceCliqueTree V → Finset V
  | .leaf v => {v}
  | .introduce v c => insert v c.subtreeVerts
  | .forget _ c => c.subtreeVerts
  | .join l r => l.subtreeVerts ∪ r.subtreeVerts

@[simp] theorem subtreeVerts_leaf (v : V) : (leaf v).subtreeVerts = {v} := rfl
@[simp] theorem subtreeVerts_introduce (v : V) (c : NiceCliqueTree V) :
    (introduce v c).subtreeVerts = insert v c.subtreeVerts := rfl
@[simp] theorem subtreeVerts_forget (v : V) (c : NiceCliqueTree V) :
    (forget v c).subtreeVerts = c.subtreeVerts := rfl
@[simp] theorem subtreeVerts_join (l r : NiceCliqueTree V) :
    (join l r).subtreeVerts = l.subtreeVerts ∪ r.subtreeVerts := rfl

/-- The root bag is always a subset of `subtreeVerts`. -/
theorem bag_subset_subtreeVerts (T : NiceCliqueTree V) : T.bag ⊆ T.subtreeVerts := by
  induction T with
  | leaf v => exact Finset.Subset.rfl
  | introduce v c ih => exact Finset.insert_subset_insert v ih
  | forget v c ih => exact (Finset.erase_subset v _).trans ih
  | join l _ ihl _ => exact ihl.trans Finset.subset_union_left

/-- Maximum cardinality of any bag in `T`. -/
@[expose, nolint defsWithUnderscore]
def maxBagCard : NiceCliqueTree V → ℕ
  | .leaf _ => 1
  | .introduce v c => max (insert v c.bag).card c.maxBagCard
  | .forget v c => max (c.bag.erase v).card c.maxBagCard
  | .join l r => max l.bag.card (max l.maxBagCard r.maxBagCard)

/-- The root bag has cardinality at most `T.maxBagCard`. -/
theorem card_bag_le_maxBagCard (T : NiceCliqueTree V) : T.bag.card ≤ T.maxBagCard := by
  cases T <;> simp [bag, maxBagCard]

/-- Local structural invariant of a `NiceCliqueTree` for a graph `G`:
every introduce node adds a vertex outside the child's subtree adjacent to every vertex of the
child bag, every forget node removes a vertex from a bag of size `≥ 2`, and every join node
combines two children with identical bags whose forgotten vertices are disjoint. -/
@[expose, nolint defsWithUnderscore]
def LocalValid (G : SimpleGraph V) : NiceCliqueTree V → Prop
  | .leaf _ => True
  | .introduce v c => v ∉ c.subtreeVerts ∧ (∀ u ∈ c.bag, G.Adj v u) ∧ c.LocalValid G
  | .forget v c => v ∈ c.bag ∧ 2 ≤ c.bag.card ∧ c.LocalValid G
  | .join l r =>
      l.bag = r.bag ∧ Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      l.LocalValid G ∧ r.LocalValid G

/-- Every bag of a locally valid `NiceCliqueTree` is nonempty. -/
theorem LocalValid.bag_nonempty {G : SimpleGraph V} {T : NiceCliqueTree V}
    (h : T.LocalValid G) : T.bag.Nonempty := by
  induction T with
  | leaf v => exact Finset.singleton_nonempty v
  | introduce v c _ => exact Finset.insert_nonempty v c.bag
  | forget v c _ =>
    obtain ⟨hv, h2, -⟩ := h
    have hcard : 0 < (c.bag.erase v).card := by
      rw [Finset.card_erase_of_mem hv]; omega
    exact Finset.card_pos.mp hcard
  | join l _ ihl _ => exact ihl h.2.2.1

/-- Every bag of a locally valid `NiceCliqueTree` is a clique in `G`. -/
theorem LocalValid.bag_isClique {G : SimpleGraph V} {T : NiceCliqueTree V}
    (h : T.LocalValid G) : G.IsClique (T.bag : Set V) := by
  induction T with
  | leaf v => simp [bag]
  | introduce v c ih =>
    obtain ⟨-, hadj, hc⟩ := h
    simp only [bag, Finset.coe_insert, isClique_insert]
    exact ⟨ih hc, fun u hu _ ↦ hadj u hu⟩
  | forget v c ih =>
    obtain ⟨-, -, hc⟩ := h
    exact (ih hc).subset (by simp)
  | join l _ ihl _ => exact ihl h.2.2.1

/-- Symmetry of the join disjointness condition. -/
theorem disjoint_join_right {l r : NiceCliqueTree V} (hbag : l.bag = r.bag)
    (hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts) :
    Disjoint (r.subtreeVerts \ r.bag) l.subtreeVerts := by
  rw [Finset.disjoint_left] at hdisj ⊢
  intro x hxR hxL
  rw [Finset.mem_sdiff, ← hbag] at hxR
  exact hdisj (Finset.mem_sdiff.mpr ⟨hxL, hxR.2⟩) hxR.1

/-- For a join node, `l.subtreeVerts ∩ r.subtreeVerts = l.bag`. -/
theorem join_subtreeVerts_inter {l r : NiceCliqueTree V} (hbag : l.bag = r.bag)
    (hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts) :
    l.subtreeVerts ∩ r.subtreeVerts = l.bag := by
  ext x
  simp only [Finset.mem_inter]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun hx ↦ ⟨l.bag_subset_subtreeVerts hx,
    r.bag_subset_subtreeVerts (hbag ▸ hx)⟩⟩
  by_contra hnot
  exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hl, hnot⟩) hr

/-- Every bag in a locally valid `NiceCliqueTree` has size at most `G.cliqueNum`. -/
theorem LocalValid.maxBagCard_le_cliqueNum [Finite V] {G : SimpleGraph V} {T : NiceCliqueTree V}
    (h : T.LocalValid G) : T.maxBagCard ≤ G.cliqueNum := by
  induction T with
  | leaf v =>
    have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp
    simpa [maxBagCard] using hcl.card_le_cliqueNum
  | introduce v c ih =>
    exact max_le h.bag_isClique.card_le_cliqueNum (ih h.2.2)
  | forget v c ih =>
    exact max_le h.bag_isClique.card_le_cliqueNum (ih h.2.2)
  | join l r ihl ihr =>
    exact max_le h.bag_isClique.card_le_cliqueNum (max_le (ihl h.2.2.1) (ihr h.2.2.2))

/-- Predicate asserting that some bag in `T` contains both `u` and `v`. -/
@[expose, nolint defsWithUnderscore]
def CoversPair (u v : V) : NiceCliqueTree V → Prop
  | .leaf x => u ∈ ({x} : Finset V) ∧ v ∈ ({x} : Finset V)
  | .introduce x c => (u ∈ insert x c.bag ∧ v ∈ insert x c.bag) ∨ c.CoversPair u v
  | .forget x c => (u ∈ c.bag.erase x ∧ v ∈ c.bag.erase x) ∨ c.CoversPair u v
  | .join l r => (u ∈ l.bag ∧ v ∈ l.bag) ∨ l.CoversPair u v ∨ r.CoversPair u v

/-- If `T.CoversPair u v`, then both `u` and `v` lie in `T.subtreeVerts`. -/
theorem CoversPair.mem_subtreeVerts {u v : V} {T : NiceCliqueTree V}
    (h : T.CoversPair u v) : u ∈ T.subtreeVerts ∧ v ∈ T.subtreeVerts := by
  induction T with
  | leaf x => exact h
  | introduce x c ih =>
    rcases h with ⟨hu, hv⟩ | hc
    · exact ⟨(introduce x c).bag_subset_subtreeVerts hu, (introduce x c).bag_subset_subtreeVerts hv⟩
    · exact ⟨Finset.mem_insert_of_mem (ih hc).1, Finset.mem_insert_of_mem (ih hc).2⟩
  | forget x c ih =>
    rcases h with ⟨hu, hv⟩ | hc
    · exact ⟨(forget x c).bag_subset_subtreeVerts hu, (forget x c).bag_subset_subtreeVerts hv⟩
    · exact ih hc
  | join l r ihl ihr =>
    rcases h with ⟨hu, hv⟩ | hl | hr
    · exact ⟨(join l r).bag_subset_subtreeVerts hu, (join l r).bag_subset_subtreeVerts hv⟩
    · exact ⟨Finset.mem_union_left _ (ihl hl).1, Finset.mem_union_left _ (ihl hl).2⟩
    · exact ⟨Finset.mem_union_right _ (ihr hr).1, Finset.mem_union_right _ (ihr hr).2⟩

/-- A `NiceCliqueTree` is a valid nice clique tree of a finite graph `G` if it is locally valid,
covers all vertices in `subtreeVerts`, and covers every edge of `G` in some bag. -/
@[expose, nolint defsWithUnderscore]
def IsNiceCliqueTreeOf [Fintype V] (G : SimpleGraph V) (T : NiceCliqueTree V) : Prop :=
  T.LocalValid G ∧ T.subtreeVerts = Finset.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v → T.CoversPair u v

/-- A `NiceCliqueTree` is rooted at `{r}` for `G` if it is a nice clique tree of `G` with root
bag `{r}`. -/
@[expose, nolint defsWithUnderscore]
def IsNiceCliqueTreeRootedAt [Fintype V] (G : SimpleGraph V) (T : NiceCliqueTree V) (r : V) :
    Prop :=
  T.IsNiceCliqueTreeOf G ∧ T.bag = {r}

/-- A subtree `t` of `T` (reflexive transitive closure of child subterms). -/
inductive SubtreeOf (t : NiceCliqueTree V) : NiceCliqueTree V → Prop
  | refl : SubtreeOf t t
  | introduce {c : NiceCliqueTree V} (v : V) : SubtreeOf t c → SubtreeOf t (.introduce v c)
  | forget {c : NiceCliqueTree V} (v : V) : SubtreeOf t c → SubtreeOf t (.forget v c)
  | joinLeft {l r : NiceCliqueTree V} : SubtreeOf t l → SubtreeOf t (.join l r)
  | joinRight {l r : NiceCliqueTree V} : SubtreeOf t r → SubtreeOf t (.join l r)

omit [DecidableEq V] in
/-- Transitivity of `SubtreeOf`. -/
theorem SubtreeOf.trans {s t T : NiceCliqueTree V} (h1 : SubtreeOf s t) (h2 : SubtreeOf t T) :
    SubtreeOf s T := by
  induction h2 with
  | refl => exact h1
  | introduce v _ ih => exact .introduce v ih
  | forget v _ ih => exact .forget v ih
  | joinLeft _ ih => exact .joinLeft ih
  | joinRight _ ih => exact .joinRight ih

/-- Any subtree of a locally valid `NiceCliqueTree` is locally valid. -/
theorem SubtreeOf.localValid {G : SimpleGraph V} {t T : NiceCliqueTree V}
    (hsub : SubtreeOf t T) (hT : T.LocalValid G) : t.LocalValid G := by
  induction hsub with
  | refl => exact hT
  | introduce _ _ ih => exact ih hT.2.2
  | forget _ _ ih => exact ih hT.2.2
  | joinLeft _ ih => exact ih hT.2.2.1
  | joinRight _ ih => exact ih hT.2.2.2

/-- Vertices forgotten inside a subtree `t` remain forgotten (in `subtreeVerts \ bag`) in every
enclosing locally valid tree `T`. -/
theorem SubtreeOf.sdiff_subset {G : SimpleGraph V} {t T : NiceCliqueTree V}
    (hsub : SubtreeOf t T) (hT : T.LocalValid G) :
    t.subtreeVerts \ t.bag ⊆ T.subtreeVerts \ T.bag := by
  induction hsub with
  | refl => exact Finset.Subset.rfl
  | @introduce c v _ ih =>
    intro u hu
    have huc := ih hT.2.2 hu
    obtain ⟨hu_sub, hu_nbag⟩ := Finset.mem_sdiff.mp huc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu_sub, ?_⟩
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hT.1 hu_sub
    · exact hu_nbag hmem'
  | @forget c v _ ih =>
    intro u hu
    obtain ⟨hu_sub, hu_nbag⟩ := Finset.mem_sdiff.mp (ih hT.2.2 hu)
    exact Finset.mem_sdiff.mpr ⟨hu_sub, fun hmem ↦ hu_nbag (Finset.erase_subset v _ hmem)⟩
  | @joinLeft l r _ ih =>
    intro u hu
    obtain ⟨hu_sub, hu_nbag⟩ := Finset.mem_sdiff.mp (ih hT.2.2.1 hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hu_sub, hu_nbag⟩
  | @joinRight l r _ ih =>
    intro u hu
    obtain ⟨hu_sub, hu_nbag⟩ := Finset.mem_sdiff.mp (ih hT.2.2.2 hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu_sub, fun hmem ↦ hu_nbag (hT.1 ▸ hmem)⟩

/-- If `u` is a forgotten vertex of a subtree `t` of a locally valid tree `T` (`u ∈ t.subtreeVerts`
and `u ∉ t.bag`), then any pair `(u, w)` covered by `T` is already covered inside `t`. -/
theorem SubtreeOf.coversPair_of_mem_sdiff {G : SimpleGraph V} {t T : NiceCliqueTree V}
    (hsub : SubtreeOf t T) (hT : T.LocalValid G) {u w : V}
    (hu : u ∈ t.subtreeVerts \ t.bag) (hcov : T.CoversPair u w) : t.CoversPair u w := by
  induction hsub with
  | refl => exact hcov
  | @introduce c v hsc ih =>
    have hu_in := (SubtreeOf.introduce v hsc).sdiff_subset hT hu
    rcases hcov with ⟨hu', -⟩ | hcov'
    · exact ((Finset.mem_sdiff.mp hu_in).2 hu').elim
    · exact ih hT.2.2 hcov'
  | @forget c v hsc ih =>
    have hu_in := (SubtreeOf.forget v hsc).sdiff_subset hT hu
    rcases hcov with ⟨hu', -⟩ | hcov'
    · exact ((Finset.mem_sdiff.mp hu_in).2 hu').elim
    · exact ih hT.2.2 hcov'
  | @joinLeft l r hsl ih =>
    obtain ⟨-, hdisj, hl, -⟩ := hT
    have hu_l := hsl.sdiff_subset hl hu
    rcases hcov with ⟨hu', -⟩ | hlcov | hrcov
    · exact ((Finset.mem_sdiff.mp hu_l).2 hu').elim
    · exact ih hl hlcov
    · exact (Finset.disjoint_left.mp hdisj hu_l hrcov.mem_subtreeVerts.1).elim
  | @joinRight l r hsr ih =>
    obtain ⟨hbag, hdisj, -, hr⟩ := hT
    have hdisj' := disjoint_join_right hbag hdisj
    have hu_r := hsr.sdiff_subset hr hu
    rcases hcov with ⟨hu', -⟩ | hlcov | hrcov
    · exact ((Finset.mem_sdiff.mp hu_r).2 (hbag ▸ hu')).elim
    · exact (Finset.disjoint_left.mp hdisj' hu_r hlcov.mem_subtreeVerts.1).elim
    · exact ih hr hrcov

/-- **Subtree separation property**: in any valid `NiceCliqueTree` of `G`, for every subtree `t`,
there is no edge between `t.subtreeVerts \ t.bag` and `(t.subtreeVerts)ᶜ`. -/
theorem SubtreeOf.not_adj_of_mem_sdiff [Fintype V] {G : SimpleGraph V} {t T : NiceCliqueTree V}
    (hsub : SubtreeOf t T) (hT : T.IsNiceCliqueTreeOf G) {u w : V}
    (hu : u ∈ t.subtreeVerts \ t.bag) (hw : w ∉ t.subtreeVerts) : ¬ G.Adj u w := by
  intro hadj
  have hcov : t.CoversPair u w := hsub.coversPair_of_mem_sdiff hT.1 hu (hT.2.2 hadj)
  exact hw hcov.mem_subtreeVerts.2

/-- Local recursive validity carrying subtree separation, suitable for bottom-up DP proofs. -/
@[expose, nolint defsWithUnderscore]
def SubtreeValid (G : SimpleGraph V) (t : NiceCliqueTree V) : Prop :=
  t.LocalValid G ∧
  (∀ ⦃u w : V⦄, u ∈ t.subtreeVerts \ t.bag → w ∉ t.subtreeVerts → ¬ G.Adj u w) ∧
  match t with
  | .leaf _ => True
  | .introduce _ c => c.SubtreeValid G
  | .forget _ c => c.SubtreeValid G
  | .join l r => l.SubtreeValid G ∧ r.SubtreeValid G

/-- Every subtree of a valid `NiceCliqueTree` satisfies `SubtreeValid`. -/
theorem SubtreeOf.subtreeValid [Fintype V] {G : SimpleGraph V} {t T : NiceCliqueTree V}
    (hsub : SubtreeOf t T) (hT : T.IsNiceCliqueTreeOf G) : t.SubtreeValid G := by
  induction t with
  | leaf v =>
    exact ⟨hsub.localValid hT.1, fun _ _ hu hw ↦ hsub.not_adj_of_mem_sdiff hT hu hw, trivial⟩
  | introduce v c ih =>
    exact ⟨hsub.localValid hT.1, fun _ _ hu hw ↦ hsub.not_adj_of_mem_sdiff hT hu hw,
      ih ((SubtreeOf.introduce v .refl).trans hsub)⟩
  | forget v c ih =>
    exact ⟨hsub.localValid hT.1, fun _ _ hu hw ↦ hsub.not_adj_of_mem_sdiff hT hu hw,
      ih ((SubtreeOf.forget v .refl).trans hsub)⟩
  | join l r ihl ihr =>
    exact ⟨hsub.localValid hT.1, fun _ _ hu hw ↦ hsub.not_adj_of_mem_sdiff hT hu hw,
      ihl ((SubtreeOf.joinLeft .refl).trans hsub),
      ihr ((SubtreeOf.joinRight .refl).trans hsub)⟩

/-- Any valid `NiceCliqueTree` of `G` satisfies `SubtreeValid`. -/
theorem IsNiceCliqueTreeOf.subtreeValid [Fintype V] {G : SimpleGraph V} {T : NiceCliqueTree V}
    (hT : T.IsNiceCliqueTreeOf G) : T.SubtreeValid G :=
  SubtreeOf.refl.subtreeValid hT

/-! ### Bridge from algebraic `NiceCliqueTree` to graph-theoretic `IsNiceCliqueTreeDecomp` -/

/-- Node bag lookup on `Fin T.size`, where `0` is the root. -/
private def nodeBag : (T : NiceCliqueTree V) → Fin T.size → Finset V
  | .leaf v, _ => {v}
  | .introduce v c, i =>
      if h : i.1 = 0 then insert v c.bag
      else nodeBag c ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
  | .forget v c, i =>
      if h : i.1 = 0 then c.bag.erase v
      else nodeBag c ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
  | .join l r, i =>
      if h0 : i.1 = 0 then l.bag
      else if hl : i.1 - 1 < l.size then nodeBag l ⟨i.1 - 1, hl⟩
      else nodeBag r ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩

private lemma nodeBag_zero (T : NiceCliqueTree V) :
    nodeBag T ⟨0, T.size_pos⟩ = T.bag := by
  cases T <;> simp [nodeBag, bag]

private lemma nodeBag_introduce_succ (v : V) (c : NiceCliqueTree V) (i : Fin c.size) :
    nodeBag (introduce v c) ⟨i.1 + 1, by simp only [size]; omega⟩ = nodeBag c i := by
  simp [nodeBag]

private lemma nodeBag_forget_succ (v : V) (c : NiceCliqueTree V) (i : Fin c.size) :
    nodeBag (forget v c) ⟨i.1 + 1, by simp only [size]; omega⟩ = nodeBag c i := by
  simp [nodeBag]

private lemma nodeBag_join_left (l r : NiceCliqueTree V) (i : Fin l.size) :
    nodeBag (join l r) ⟨i.1 + 1, by simp only [size]; omega⟩ = nodeBag l i := by
  simp [nodeBag, i.2]

private lemma nodeBag_join_right (l r : NiceCliqueTree V) (i : Fin r.size) :
    nodeBag (join l r) ⟨i.1 + 1 + l.size, by simp only [size]; omega⟩ = nodeBag r i := by
  have h1 : i.1 + 1 + l.size ≠ 0 := by omega
  have h2 : ¬ (i.1 + 1 + l.size - 1 < l.size) := by omega
  simp only [nodeBag, h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private lemma nodeBag_subset_subtreeVerts (T : NiceCliqueTree V) (i : Fin T.size) :
    nodeBag T i ⊆ T.subtreeVerts := by
  induction T with
  | leaf v => simp [nodeBag, subtreeVerts]
  | introduce v c ih =>
    simp only [nodeBag]
    split_ifs with h0
    · exact (introduce v c).bag_subset_subtreeVerts
    · exact (ih _).trans (Finset.subset_insert v _)
  | forget v c ih =>
    simp only [nodeBag]
    split_ifs with h0
    · exact (forget v c).bag_subset_subtreeVerts
    · exact ih _
  | join l r ihl ihr =>
    simp only [nodeBag]
    split_ifs with h0 hl
    · exact (join l r).bag_subset_subtreeVerts
    · exact (ihl _).trans Finset.subset_union_left
    · exact (ihr _).trans Finset.subset_union_right

private lemma exists_nodeBag_mem_of_mem_subtreeVerts (T : NiceCliqueTree V) {x : V}
    (hx : x ∈ T.subtreeVerts) : ∃ i : Fin T.size, x ∈ nodeBag T i := by
  induction T with
  | leaf v => exact ⟨⟨0, by simp⟩, hx⟩
  | introduce v c ih =>
    rcases Finset.mem_insert.mp hx with rfl | hxc
    · exact ⟨⟨0, by simp⟩, by simp [nodeBag]⟩
    · obtain ⟨i, hi⟩ := ih hxc
      exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_introduce_succ]; exact hi⟩
  | forget v c ih =>
    obtain ⟨i, hi⟩ := ih hx
    exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_forget_succ]; exact hi⟩
  | join l r ihl ihr =>
    rcases Finset.mem_union.mp hx with hxl | hxr
    · obtain ⟨i, hi⟩ := ihl hxl
      exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_join_left]; exact hi⟩
    · obtain ⟨i, hi⟩ := ihr hxr
      exact ⟨⟨i.1 + 1 + l.size, by simp only [size]; omega⟩,
        by rw [nodeBag_join_right]; exact hi⟩

private lemma exists_nodeBag_of_coversPair {T : NiceCliqueTree V} {u v : V}
    (h : T.CoversPair u v) : ∃ i : Fin T.size, u ∈ nodeBag T i ∧ v ∈ nodeBag T i := by
  induction T with
  | leaf x => exact ⟨⟨0, by simp⟩, h⟩
  | introduce x c ih =>
    rcases h with hroot | hc
    · exact ⟨⟨0, by simp⟩, by simpa [nodeBag] using hroot⟩
    · obtain ⟨i, hi⟩ := ih hc
      exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_introduce_succ]; exact hi⟩
  | forget x c ih =>
    rcases h with hroot | hc
    · exact ⟨⟨0, by simp⟩, by simpa [nodeBag] using hroot⟩
    · obtain ⟨i, hi⟩ := ih hc
      exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_forget_succ]; exact hi⟩
  | join l r ihl ihr =>
    rcases h with hroot | hl | hr
    · exact ⟨⟨0, by simp⟩, by simpa [nodeBag] using hroot⟩
    · obtain ⟨i, hi⟩ := ihl hl
      exact ⟨⟨i.1 + 1, by simp only [size]; omega⟩, by rw [nodeBag_join_left]; exact hi⟩
    · obtain ⟨i, hi⟩ := ihr hr
      exact ⟨⟨i.1 + 1 + l.size, by simp only [size]; omega⟩,
        by rw [nodeBag_join_right]; exact hi⟩

private lemma nodeBag_isClique {G : SimpleGraph V} {T : NiceCliqueTree V}
    (hT : T.LocalValid G) (i : Fin T.size) : G.IsClique (nodeBag T i : Set V) := by
  induction T with
  | leaf v => simp [nodeBag]
  | introduce v c ih =>
    simp only [nodeBag]
    split_ifs with h0
    · exact hT.bag_isClique
    · exact ih hT.2.2 _
  | forget v c ih =>
    simp only [nodeBag]
    split_ifs with h0
    · exact hT.bag_isClique
    · exact ih hT.2.2 _
  | join l r ihl ihr =>
    simp only [nodeBag]
    split_ifs with h0 hl
    · exact hT.bag_isClique
    · exact ihl hT.2.2.1 _
    · exact ihr hT.2.2.2 _

omit [DecidableEq V] in
private lemma nodeParent_introduce_succ (v : V) (c : NiceCliqueTree V) (i : Fin c.size)
    (hi : 0 < i.1) :
    nodeParent (introduce v c) ⟨i.1 + 1, by simp only [size]; omega⟩ =
      ⟨(nodeParent c i).1 + 1, by simp only [size]; have := (nodeParent c i).2; omega⟩ := by
  have h0 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (introduce v c).size).1 ≠ 0 := by
    dsimp only; omega
  have h1 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (introduce v c).size).1 ≠ 1 := by
    dsimp only; omega
  ext
  simp only [nodeParent, h0, h1, ↓reduceDIte]
  have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin c.size) = i := by ext; simp
  rw [heq]

omit [DecidableEq V] in
private lemma nodeParent_forget_succ (v : V) (c : NiceCliqueTree V) (i : Fin c.size)
    (hi : 0 < i.1) :
    nodeParent (forget v c) ⟨i.1 + 1, by simp only [size]; omega⟩ =
      ⟨(nodeParent c i).1 + 1, by simp only [size]; have := (nodeParent c i).2; omega⟩ := by
  have h0 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (forget v c).size).1 ≠ 0 := by
    dsimp only; omega
  have h1 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (forget v c).size).1 ≠ 1 := by
    dsimp only; omega
  ext
  simp only [nodeParent, h0, h1, ↓reduceDIte]
  have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin c.size) = i := by ext; simp
  rw [heq]

omit [DecidableEq V] in
private lemma nodeParent_join_left (l r : NiceCliqueTree V) (i : Fin l.size) (hi : 0 < i.1) :
    nodeParent (join l r) ⟨i.1 + 1, by simp only [size]; omega⟩ =
      ⟨(nodeParent l i).1 + 1, by simp only [size]; have := (nodeParent l i).2; omega⟩ := by
  have h0 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (join l r).size).1 ≠ 0 := by
    dsimp only; omega
  have hl : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (join l r).size).1 - 1 < l.size := by
    dsimp only; have := i.2; omega
  have h1 : (⟨i.1 + 1, by simp only [size]; omega⟩ : Fin (join l r).size).1 ≠ 1 := by
    dsimp only; omega
  ext
  simp only [nodeParent, h0, hl, h1, ↓reduceDIte]
  have heq : (⟨i.1 + 1 - 1, hl⟩ : Fin l.size) = i := by ext; simp
  rw [heq]

omit [DecidableEq V] in
private lemma nodeParent_join_right (l r : NiceCliqueTree V) (i : Fin r.size) (hi : 0 < i.1) :
    nodeParent (join l r) ⟨i.1 + 1 + l.size, by simp only [size]; omega⟩ =
      ⟨(nodeParent r i).1 + 1 + l.size,
        by simp only [size]; have := (nodeParent r i).2; omega⟩ := by
  have h0 : (⟨i.1 + 1 + l.size, by simp only [size]; omega⟩ : Fin (join l r).size).1 ≠ 0 := by
    dsimp only; omega
  have hl : ¬ ((⟨i.1 + 1 + l.size, by simp only [size]; omega⟩ : Fin (join l r).size).1 - 1 <
      l.size) := by dsimp only; omega
  have hr1 : (⟨i.1 + 1 + l.size, by simp only [size]; omega⟩ : Fin (join l r).size).1 ≠
      1 + l.size := by dsimp only; omega
  ext
  simp only [nodeParent, h0, hl, hr1, ↓reduceDIte]
  have heq : (⟨i.1 + 1 + l.size - 1 - l.size, by have := i.2; omega⟩ : Fin r.size) = i := by
    ext; dsimp only; omega
  rw [heq]

omit [DecidableEq V] in
private lemma nodeParent_introduce_one (v : V) (c : NiceCliqueTree V)
    (j : Fin (introduce v c).size) (hj : j.1 = 1) :
    (nodeParent (introduce v c) j).1 = 0 := by
  rw [nodeParent, dite_eq_right (by omega), dite_eq_left hj]

omit [DecidableEq V] in
private lemma nodeParent_forget_one (v : V) (c : NiceCliqueTree V)
    (j : Fin (forget v c).size) (hj : j.1 = 1) :
    (nodeParent (forget v c) j).1 = 0 := by
  rw [nodeParent, dite_eq_right (by omega), dite_eq_left hj]

omit [DecidableEq V] in
private lemma nodeParent_join_one (l r : NiceCliqueTree V)
    (j : Fin (join l r).size) (hj : j.1 = 1) :
    (nodeParent (join l r) j).1 = 0 := by
  have := l.size_pos
  rw [nodeParent, dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left hj]

omit [DecidableEq V] in
private lemma nodeParent_join_mid (l r : NiceCliqueTree V)
    (j : Fin (join l r).size) (hj : j.1 = 1 + l.size) :
    (nodeParent (join l r) j).1 = 0 := by
  rw [nodeParent, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj]

private lemma nodeBag_fiber_preconnected {G : SimpleGraph V} {T : NiceCliqueTree V}
    (hT : T.LocalValid G) (x : V) :
    ((parentTree (nodeParent T) (nodeParent_lt T)).induce
      {i : Fin T.size | x ∈ nodeBag T i}).Preconnected := by
  let liftShift {m k : ℕ} {p₁ : Fin m → Fin m} {hp₁ : ∀ i, 0 < i.1 → (p₁ i).1 < i.1}
      {p₂ : Fin k → Fin k} {hp₂ : ∀ i, 0 < i.1 → (p₂ i).1 < i.1}
      {B₁ : Fin m → Finset V} {B₂ : Fin k → Finset V}
      (f : Fin m → Fin k)
      (hbag : ∀ i, B₂ (f i) = B₁ i)
      (hadj : ∀ i j, (parentTree p₁ hp₁).Adj i j → (parentTree p₂ hp₂).Adj (f i) (f j))
      (hpre : ((parentTree p₁ hp₁).induce {i | x ∈ B₁ i}).Preconnected)
      {a b : Fin m} (ha : x ∈ B₂ (f a)) (hb : x ∈ B₂ (f b)) :
      ((parentTree p₂ hp₂).induce {i | x ∈ B₂ i}).Reachable ⟨f a, ha⟩ ⟨f b, hb⟩ := by
    let φ : (parentTree p₁ hp₁).induce {i | x ∈ B₁ i} →g
        (parentTree p₂ hp₂).induce {i | x ∈ B₂ i} :=
      { toFun := fun z ↦ ⟨f z.1, by rw [Set.mem_ofPred_eq, hbag]; exact z.2⟩
        map_rel' := fun h ↦ hadj _ _ h }
    obtain ⟨w⟩ := hpre ⟨a, by rw [Set.mem_ofPred_eq, ← hbag]; exact ha⟩
      ⟨b, by rw [Set.mem_ofPred_eq, ← hbag]; exact hb⟩
    exact ⟨w.map φ⟩
  induction T with
  | leaf v =>
    intro ⟨a, _⟩ ⟨b, _⟩
    have hab : a = b := Fin.ext (by have := a.2; have := b.2; simp only [size] at *; omega)
    subst hab; exact Reachable.refl _
  | introduce v c ih =>
    obtain ⟨hv_not, -, hc⟩ := hT
    have hpre_c := ih hc
    let f : Fin c.size → Fin (introduce v c).size := fun i ↦ ⟨i.1 + 1, by simp only [size]; omega⟩
    have hf_bag : ∀ i, nodeBag (introduce v c) (f i) = nodeBag c i := nodeBag_introduce_succ v c
    have hf_adj : ∀ i j, (parentTree (nodeParent c) (nodeParent_lt c)).Adj i j →
        (parentTree (nodeParent (introduce v c))
          (nodeParent_lt (introduce v c))).Adj (f i) (f j) := by
      intro i j h
      rcases h with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
      · exact Or.inl ⟨by simp [f], nodeParent_introduce_succ v c i hi⟩
      · exact Or.inr ⟨by simp [f], nodeParent_introduce_succ v c j hj⟩
    have hroot_child : (parentTree (nodeParent (introduce v c))
        (nodeParent_lt (introduce v c))).Adj ⟨0, by simp⟩ (f ⟨0, c.size_pos⟩) :=
      Or.inr ⟨by simp [f], Fin.ext (nodeParent_introduce_one v c _ rfl)⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩
    change x ∈ nodeBag (introduce v c) a at ha
    change x ∈ nodeBag (introduce v c) b at hb
    by_cases hxv : x = v
    · subst hxv
      have ha0 : a = ⟨0, by simp⟩ := by
        by_contra hne
        have ha_pos : a.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp only [nodeBag, ha_pos, ↓reduceDIte] at ha
        exact hv_not (nodeBag_subset_subtreeVerts c _ ha)
      have hb0 : b = ⟨0, by simp⟩ := by
        by_contra hne
        have hb_pos : b.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp only [nodeBag, hb_pos, ↓reduceDIte] at hb
        exact hv_not (nodeBag_subset_subtreeVerts c _ hb)
      subst ha0; subst hb0; exact Reachable.refl _
    · have to_child : ∀ (z : Fin (introduce v c).size) (hz : x ∈ nodeBag (introduce v c) z),
          ∃ i : Fin c.size, ∃ hi : x ∈ nodeBag (introduce v c) (f i),
            ((parentTree (nodeParent (introduce v c))
              (nodeParent_lt (introduce v c))).induce
              {i | x ∈ nodeBag (introduce v c) i}).Reachable ⟨z, hz⟩ ⟨f i, hi⟩ := by
        intro z hz
        by_cases hz0 : z.1 = 0
        · have hz_eq : z = ⟨0, by simp⟩ := Fin.ext hz0
          have hx_cbag : x ∈ c.bag := by
            simp only [nodeBag, hz0, ↓reduceDIte, Finset.mem_insert] at hz
            exact hz.resolve_left hxv
          have hf0 : x ∈ nodeBag (introduce v c) (f ⟨0, c.size_pos⟩) := by
            rw [hf_bag, nodeBag_zero]; exact hx_cbag
          refine ⟨⟨0, c.size_pos⟩, hf0, Adj.reachable ?_⟩
          simpa [hz_eq] using hroot_child
        · let i : Fin c.size := ⟨z.1 - 1, by have := z.2; simp only [size] at this; omega⟩
          have hfi : f i = z := Fin.ext (by simp [f, i]; omega)
          have hi : x ∈ nodeBag (introduce v c) (f i) := hfi.symm ▸ hz
          refine ⟨i, hi, ?_⟩
          have hsub : (⟨z, hz⟩ : {k | x ∈ nodeBag (introduce v c) k}) = ⟨f i, hi⟩ :=
            Subtype.ext hfi.symm
          rw [hsub]
      obtain ⟨ia, hia, hra⟩ := to_child a ha
      obtain ⟨ib, hib, hrb⟩ := to_child b hb
      exact (hra.trans (liftShift f hf_bag hf_adj hpre_c hia hib)).trans hrb.symm
  | forget v c ih =>
    obtain ⟨-, -, hc⟩ := hT
    have hpre_c := ih hc
    let f : Fin c.size → Fin (forget v c).size := fun i ↦ ⟨i.1 + 1, by simp only [size]; omega⟩
    have hf_bag : ∀ i, nodeBag (forget v c) (f i) = nodeBag c i := nodeBag_forget_succ v c
    have hf_adj : ∀ i j, (parentTree (nodeParent c) (nodeParent_lt c)).Adj i j →
        (parentTree (nodeParent (forget v c)) (nodeParent_lt (forget v c))).Adj (f i) (f j) := by
      intro i j h
      rcases h with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
      · exact Or.inl ⟨by simp [f], nodeParent_forget_succ v c i hi⟩
      · exact Or.inr ⟨by simp [f], nodeParent_forget_succ v c j hj⟩
    have hroot_child : (parentTree (nodeParent (forget v c))
        (nodeParent_lt (forget v c))).Adj ⟨0, by simp⟩ (f ⟨0, c.size_pos⟩) :=
      Or.inr ⟨by simp [f], Fin.ext (nodeParent_forget_one v c _ rfl)⟩
    have to_child : ∀ (z : Fin (forget v c).size) (hz : x ∈ nodeBag (forget v c) z),
        ∃ i : Fin c.size, ∃ hi : x ∈ nodeBag (forget v c) (f i),
          ((parentTree (nodeParent (forget v c)) (nodeParent_lt (forget v c))).induce
            {i | x ∈ nodeBag (forget v c) i}).Reachable ⟨z, hz⟩ ⟨f i, hi⟩ := by
      intro z hz
      by_cases hz0 : z.1 = 0
      · have hz_eq : z = ⟨0, by simp⟩ := Fin.ext hz0
        have hx_cbag : x ∈ c.bag := by
          simp only [nodeBag, hz0, ↓reduceDIte] at hz
          exact Finset.erase_subset v _ hz
        have hf0 : x ∈ nodeBag (forget v c) (f ⟨0, c.size_pos⟩) := by
          rw [hf_bag, nodeBag_zero]; exact hx_cbag
        refine ⟨⟨0, c.size_pos⟩, hf0, Adj.reachable ?_⟩
        simpa [hz_eq] using hroot_child
      · let i : Fin c.size := ⟨z.1 - 1, by have := z.2; simp only [size] at this; omega⟩
        have hfi : f i = z := Fin.ext (by simp [f, i]; omega)
        have hi : x ∈ nodeBag (forget v c) (f i) := hfi.symm ▸ hz
        refine ⟨i, hi, ?_⟩
        have hsub : (⟨z, hz⟩ : {k | x ∈ nodeBag (forget v c) k}) = ⟨f i, hi⟩ :=
          Subtype.ext hfi.symm
        rw [hsub]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    change x ∈ nodeBag (forget v c) a at ha
    change x ∈ nodeBag (forget v c) b at hb
    obtain ⟨ia, hia, hra⟩ := to_child a ha
    obtain ⟨ib, hib, hrb⟩ := to_child b hb
    exact (hra.trans (liftShift f hf_bag hf_adj hpre_c hia hib)).trans hrb.symm
  | join l r ihl ihr =>
    obtain ⟨hbag, hdisj, hl, hr⟩ := hT
    have hpre_l := ihl hl
    have hpre_r := ihr hr
    let fl : Fin l.size → Fin (join l r).size := fun i ↦ ⟨i.1 + 1, by simp only [size]; omega⟩
    let fr : Fin r.size → Fin (join l r).size :=
      fun i ↦ ⟨i.1 + 1 + l.size, by simp only [size]; omega⟩
    have hfl_bag : ∀ i, nodeBag (join l r) (fl i) = nodeBag l i := nodeBag_join_left l r
    have hfr_bag : ∀ i, nodeBag (join l r) (fr i) = nodeBag r i := nodeBag_join_right l r
    have hfl_adj : ∀ i j, (parentTree (nodeParent l) (nodeParent_lt l)).Adj i j →
        (parentTree (nodeParent (join l r)) (nodeParent_lt (join l r))).Adj (fl i) (fl j) := by
      intro i j h
      rcases h with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
      · exact Or.inl ⟨by simp [fl], nodeParent_join_left l r i hi⟩
      · exact Or.inr ⟨by simp [fl], nodeParent_join_left l r j hj⟩
    have hfr_adj : ∀ i j, (parentTree (nodeParent r) (nodeParent_lt r)).Adj i j →
        (parentTree (nodeParent (join l r)) (nodeParent_lt (join l r))).Adj (fr i) (fr j) := by
      intro i j h
      rcases h with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
      · exact Or.inl ⟨by simp [fr], nodeParent_join_right l r i hi⟩
      · exact Or.inr ⟨by simp [fr], nodeParent_join_right l r j hj⟩
    have hroot_l : (parentTree (nodeParent (join l r))
        (nodeParent_lt (join l r))).Adj ⟨0, by simp⟩ (fl ⟨0, l.size_pos⟩) :=
      Or.inr ⟨by simp [fl], Fin.ext (nodeParent_join_one l r _ rfl)⟩
    have hroot_r : (parentTree (nodeParent (join l r))
        (nodeParent_lt (join l r))).Adj ⟨0, by simp⟩ (fr ⟨0, r.size_pos⟩) :=
      Or.inr ⟨by simp [fr], Fin.ext (nodeParent_join_mid l r _ rfl)⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩
    change x ∈ nodeBag (join l r) a at ha
    change x ∈ nodeBag (join l r) b at hb
    by_cases hxbag : x ∈ l.bag
    · have h0 : x ∈ nodeBag (join l r) ⟨0, by simp⟩ := by simpa [nodeBag] using hxbag
      have to_zero : ∀ (z : Fin (join l r).size) (hz : x ∈ nodeBag (join l r) z),
          ((parentTree (nodeParent (join l r)) (nodeParent_lt (join l r))).induce
            {i | x ∈ nodeBag (join l r) i}).Reachable ⟨z, hz⟩ ⟨⟨0, by simp⟩, h0⟩ := by
        intro z hz
        by_cases hz0 : z.1 = 0
        · have hz_eq : z = ⟨0, by simp⟩ := Fin.ext hz0
          have hsub : (⟨z, hz⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨⟨0, by simp⟩, h0⟩ :=
            Subtype.ext hz_eq
          rw [hsub]
        · by_cases hzl : z.1 - 1 < l.size
          · let i : Fin l.size := ⟨z.1 - 1, hzl⟩
            have hfi : fl i = z := Fin.ext (by simp [fl, i]; omega)
            have hi : x ∈ nodeBag (join l r) (fl i) := hfi.symm ▸ hz
            have hfl0 : x ∈ nodeBag (join l r) (fl ⟨0, l.size_pos⟩) := by
              rw [hfl_bag, nodeBag_zero]; exact hxbag
            have hr1 := liftShift fl hfl_bag hfl_adj hpre_l hi hfl0
            have hsub : (⟨z, hz⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fl i, hi⟩ :=
              Subtype.ext hfi.symm
            rw [hsub]
            exact hr1.trans (Adj.reachable (show ((parentTree (nodeParent (join l r))
              (nodeParent_lt (join l r))).induce {i | x ∈ nodeBag (join l r) i}).Adj
              ⟨fl ⟨0, l.size_pos⟩, hfl0⟩ ⟨⟨0, by simp⟩, h0⟩ from hroot_l.symm))
          · let i : Fin r.size :=
              ⟨z.1 - 1 - l.size, by have := z.2; simp only [size] at this; omega⟩
            have hfi : fr i = z := Fin.ext (by simp [fr, i]; omega)
            have hi : x ∈ nodeBag (join l r) (fr i) := hfi.symm ▸ hz
            have hfr0 : x ∈ nodeBag (join l r) (fr ⟨0, r.size_pos⟩) := by
              rw [hfr_bag, nodeBag_zero, ← hbag]; exact hxbag
            have hr1 := liftShift fr hfr_bag hfr_adj hpre_r hi hfr0
            have hsub : (⟨z, hz⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fr i, hi⟩ :=
              Subtype.ext hfi.symm
            rw [hsub]
            exact hr1.trans (Adj.reachable (show ((parentTree (nodeParent (join l r))
              (nodeParent_lt (join l r))).induce {i | x ∈ nodeBag (join l r) i}).Adj
              ⟨fr ⟨0, r.size_pos⟩, hfr0⟩ ⟨⟨0, by simp⟩, h0⟩ from hroot_r.symm))
      exact (to_zero a ha).trans (to_zero b hb).symm
    · have ha0 : a.1 ≠ 0 := fun h0 ↦ hxbag (by simpa [nodeBag, h0] using ha)
      have hb0 : b.1 ≠ 0 := fun h0 ↦ hxbag (by simpa [nodeBag, h0] using hb)
      by_cases hal : a.1 - 1 < l.size
      · have hxl : x ∈ l.subtreeVerts := by
          simp only [nodeBag, ha0, hal, ↓reduceDIte] at ha
          exact nodeBag_subset_subtreeVerts l _ ha
        have hbl : b.1 - 1 < l.size := by
          by_contra hbr
          simp only [nodeBag, hb0, hbr, ↓reduceDIte] at hb
          have hxr : x ∈ r.subtreeVerts := nodeBag_subset_subtreeVerts r _ hb
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxl, hxbag⟩) hxr
        let ia : Fin l.size := ⟨a.1 - 1, hal⟩
        let ib : Fin l.size := ⟨b.1 - 1, hbl⟩
        have hfa : fl ia = a := Fin.ext (by simp [fl, ia]; omega)
        have hfb : fl ib = b := Fin.ext (by simp [fl, ib]; omega)
        have hia : x ∈ nodeBag (join l r) (fl ia) := hfa.symm ▸ ha
        have hib : x ∈ nodeBag (join l r) (fl ib) := hfb.symm ▸ hb
        have hsubA : (⟨a, ha⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fl ia, hia⟩ :=
          Subtype.ext hfa.symm
        have hsubB : (⟨b, hb⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fl ib, hib⟩ :=
          Subtype.ext hfb.symm
        rw [hsubA, hsubB]
        exact liftShift fl hfl_bag hfl_adj hpre_l hia hib
      · have hxr : x ∈ r.subtreeVerts := by
          simp only [nodeBag, ha0, hal, ↓reduceDIte] at ha
          exact nodeBag_subset_subtreeVerts r _ ha
        have hbr : ¬ (b.1 - 1 < l.size) := by
          intro hbl
          simp only [nodeBag, hb0, hbl, ↓reduceDIte] at hb
          have hxl : x ∈ l.subtreeVerts := nodeBag_subset_subtreeVerts l _ hb
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxl, hxbag⟩) hxr
        let ia : Fin r.size := ⟨a.1 - 1 - l.size, by have := a.2; simp only [size] at this; omega⟩
        let ib : Fin r.size := ⟨b.1 - 1 - l.size, by have := b.2; simp only [size] at this; omega⟩
        have hfa : fr ia = a := Fin.ext (by simp [fr, ia]; omega)
        have hfb : fr ib = b := Fin.ext (by simp [fr, ib]; omega)
        have hia : x ∈ nodeBag (join l r) (fr ia) := hfa.symm ▸ ha
        have hib : x ∈ nodeBag (join l r) (fr ib) := hfb.symm ▸ hb
        have hsubA : (⟨a, ha⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fr ia, hia⟩ :=
          Subtype.ext hfa.symm
        have hsubB : (⟨b, hb⟩ : {k | x ∈ nodeBag (join l r) k}) = ⟨fr ib, hib⟩ :=
          Subtype.ext hfb.symm
        rw [hsubA, hsubB]
        exact liftShift fr hfr_bag hfr_adj hpre_r hia hib

omit [DecidableEq V] in
private lemma isNiceNode_lift {m k : ℕ} {p₁ : Fin m → Fin m}
    {hp₁ : ∀ i, 0 < i.1 → (p₁ i).1 < i.1} (hm : 0 < m)
    {p₂ : Fin k → Fin k} {hp₂ : ∀ i, 0 < i.1 → (p₂ i).1 < i.1} (hk : 0 < k)
    {B₁ : Fin m → Finset V} {B₂ : Fin k → Finset V}
    (f : Fin m → Fin k) (hfinj : Function.Injective f)
    (hbag : ∀ i, B₂ (f i) = B₁ i)
    {ic : Fin m}
    (hch : ∀ j : Fin k,
      j ∈ (parentTree_isTree hk p₂ hp₂).children ⟨0, hk⟩ (f ic) ↔
      ∃ jc : Fin m, j = f jc ∧ jc ∈ (parentTree_isTree hm p₁ hp₁).children ⟨0, hm⟩ ic)
    (hnice : IsNiceNode (parentTree_isTree hm p₁ hp₁) (fun i ↦ (B₁ i : Set V)) ⟨0, hm⟩ ic) :
    IsNiceNode (parentTree_isTree hk p₂ hp₂) (fun i ↦ (B₂ i : Set V)) ⟨0, hk⟩ (f ic) := by
  rcases hnice with ⟨hemp, hcard⟩ | ⟨jc, hjc, u, hu, hEq⟩ |
      ⟨jc, hjc, u, hu, hEq⟩ | ⟨j1, j2, hne, hj12, h1, h2⟩
  · left
    refine ⟨Set.ext fun j ↦ ?_, by dsimp only; rw [hbag]; exact hcard⟩
    rw [hch, hemp]; simp
  · right; left
    refine ⟨f jc, Set.ext fun j ↦ ?_, u, by dsimp only; rw [hbag]; exact hu,
      by dsimp only; rw [hbag, hbag]; exact hEq⟩
    rw [hch, hjc, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, h'⟩ ↦ h' ▸ h, fun h ↦ ⟨jc, h, rfl⟩⟩
  · right; right; left
    refine ⟨f jc, Set.ext fun j ↦ ?_, u, by dsimp only; rw [hbag]; exact hu,
      by dsimp only; rw [hbag, hbag]; exact hEq⟩
    rw [hch, hjc, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, h'⟩ ↦ h' ▸ h, fun h ↦ ⟨jc, h, rfl⟩⟩
  · right; right; right
    refine ⟨f j1, f j2, fun h ↦ hne (hfinj h), Set.ext fun j ↦ ?_,
      by dsimp only; rw [hbag, hbag]; exact h1, by dsimp only; rw [hbag, hbag]; exact h2⟩
    rw [hch, hj12]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨j1, rfl, Or.inl rfl⟩; exact ⟨j2, rfl, Or.inr rfl⟩]

private lemma node_isNiceNode {G : SimpleGraph V} {T : NiceCliqueTree V} (hT : T.LocalValid G)
    (i : Fin T.size) :
    IsNiceNode (parentTree_isTree T.size_pos (nodeParent T) (nodeParent_lt T))
      (fun k ↦ (nodeBag T k : Set V)) ⟨0, T.size_pos⟩ i := by
  have hchild_eq : ∀ (S : NiceCliqueTree V) (u v : Fin S.size),
      v ∈ (parentTree_isTree S.size_pos (nodeParent S) (nodeParent_lt S)).children
        ⟨0, S.size_pos⟩ u ↔ 0 < v.1 ∧ nodeParent S v = u :=
    fun S u v ↦ parentTree_isChild_iff S.size_pos (nodeParent S) (nodeParent_lt S) u v
  induction T with
  | leaf v =>
    left
    refine ⟨?_, by simp [nodeBag]⟩
    ext j; rw [hchild_eq]; simp only [Set.mem_empty_iff_false, iff_false]
    have := j.2; simp only [size] at this; omega
  | introduce v c ih =>
    obtain ⟨hv_not, -, hc⟩ := hT
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, (introduce v c).size_pos⟩ := Fin.ext hi0
      subst hi_eq
      right; left
      let c0 : Fin (introduce v c).size := ⟨1, by simp only [size]; have := c.size_pos; omega⟩
      have hc0_bag : nodeBag (introduce v c) c0 = c.bag := by
        simpa [c0] using (nodeBag_introduce_succ v c ⟨0, c.size_pos⟩).trans (nodeBag_zero c)
      refine ⟨c0, ?_, v,
        by dsimp only; rw [hc0_bag]; exact fun hv ↦ hv_not (c.bag_subset_subtreeVerts hv),
        by dsimp only; rw [nodeBag_zero, hc0_bag, bag_introduce, Finset.coe_insert]⟩
      ext j
      rw [hchild_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hjpos, hpar⟩
        by_cases hj1 : j.1 = 1
        · exact Fin.ext hj1
        · exfalso
          have hval := congrArg Fin.val hpar
          have hj0 : j.1 ≠ 0 := by omega
          simp [nodeParent, hj0, hj1] at hval
      · rintro rfl
        exact ⟨by simp [c0], Fin.ext (nodeParent_introduce_one v c c0 rfl)⟩
    · let f : Fin c.size → Fin (introduce v c).size := fun k ↦ ⟨k.1 + 1, by simp only [size]; omega⟩
      have hfinj : Function.Injective f := fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      let ic : Fin c.size := ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
      have hfi : f ic = i := Fin.ext (by simp [f, ic]; omega)
      rw [← hfi]
      refine isNiceNode_lift c.size_pos (introduce v c).size_pos f hfinj
        (nodeBag_introduce_succ v c) (fun j ↦ ?_) (ih hc ic)
      rw [hchild_eq]
      constructor
      · rintro ⟨hjpos, hpar⟩
        have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by
          intro h1
          have hval := (nodeParent_introduce_one v c j h1).symm.trans (congrArg Fin.val hpar)
          dsimp [f] at hval; omega
        let jc : Fin c.size := ⟨j.1 - 1, by have := j.2; simp only [size] at this; omega⟩
        refine ⟨jc, Fin.ext (by simp [f, jc]; omega),
          (hchild_eq c ic jc).mpr ⟨by simp [jc]; omega, ?_⟩⟩
        have hval := congrArg Fin.val hpar
        simp only [nodeParent, hj0, hj1, ↓reduceDIte] at hval
        ext; dsimp only [f, ic, jc] at hval ⊢; omega
      · rintro ⟨jc, rfl, hjc⟩
        obtain ⟨hjc_pos, hjc_par⟩ := (hchild_eq c ic jc).mp hjc
        exact ⟨by simp [f], (nodeParent_introduce_succ v c jc hjc_pos).trans (by
          ext; dsimp [f]; rw [hjc_par])⟩
  | forget v c ih =>
    obtain ⟨hv_bag, -, hc⟩ := hT
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, (forget v c).size_pos⟩ := Fin.ext hi0
      subst hi_eq
      right; right; left
      let c0 : Fin (forget v c).size := ⟨1, by simp only [size]; have := c.size_pos; omega⟩
      have hc0_bag : nodeBag (forget v c) c0 = c.bag := by
        simpa [c0] using (nodeBag_forget_succ v c ⟨0, c.size_pos⟩).trans (nodeBag_zero c)
      refine ⟨c0, ?_, v, by dsimp only; rw [hc0_bag]; exact hv_bag,
        by dsimp only; rw [nodeBag_zero, hc0_bag, bag_forget, Finset.coe_erase]⟩
      ext j
      rw [hchild_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hjpos, hpar⟩
        by_cases hj1 : j.1 = 1
        · exact Fin.ext hj1
        · exfalso
          have hval := congrArg Fin.val hpar
          have hj0 : j.1 ≠ 0 := by omega
          simp [nodeParent, hj0, hj1] at hval
      · rintro rfl
        exact ⟨by simp [c0], Fin.ext (nodeParent_forget_one v c c0 rfl)⟩
    · let f : Fin c.size → Fin (forget v c).size := fun k ↦ ⟨k.1 + 1, by simp only [size]; omega⟩
      have hfinj : Function.Injective f := fun a b h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      let ic : Fin c.size := ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
      have hfi : f ic = i := Fin.ext (by simp [f, ic]; omega)
      rw [← hfi]
      refine isNiceNode_lift c.size_pos (forget v c).size_pos f hfinj
        (nodeBag_forget_succ v c) (fun j ↦ ?_) (ih hc ic)
      rw [hchild_eq]
      constructor
      · rintro ⟨hjpos, hpar⟩
        have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by
          intro h1
          have hval := (nodeParent_forget_one v c j h1).symm.trans (congrArg Fin.val hpar)
          dsimp [f] at hval; omega
        let jc : Fin c.size := ⟨j.1 - 1, by have := j.2; simp only [size] at this; omega⟩
        refine ⟨jc, Fin.ext (by simp [f, jc]; omega),
          (hchild_eq c ic jc).mpr ⟨by simp [jc]; omega, ?_⟩⟩
        have hval := congrArg Fin.val hpar
        simp only [nodeParent, hj0, hj1, ↓reduceDIte] at hval
        ext; dsimp only [f, ic, jc] at hval ⊢; omega
      · rintro ⟨jc, rfl, hjc⟩
        obtain ⟨hjc_pos, hjc_par⟩ := (hchild_eq c ic jc).mp hjc
        exact ⟨by simp [f], (nodeParent_forget_succ v c jc hjc_pos).trans (by
          ext; dsimp [f]; rw [hjc_par])⟩
  | join l r ihl ihr =>
    obtain ⟨hbag, -, hl, hr⟩ := hT
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, (join l r).size_pos⟩ := Fin.ext hi0
      subst hi_eq
      right; right; right
      let c1 : Fin (join l r).size := ⟨1, by simp only [size]; have := l.size_pos; omega⟩
      let c2 : Fin (join l r).size := ⟨1 + l.size, by simp only [size]; have := r.size_pos; omega⟩
      have hc1_bag : nodeBag (join l r) c1 = l.bag := by
        simpa [c1] using (nodeBag_join_left l r ⟨0, l.size_pos⟩).trans (nodeBag_zero l)
      have hc2_bag : nodeBag (join l r) c2 = r.bag := by
        have h2 := (nodeBag_join_right l r ⟨0, r.size_pos⟩).trans (nodeBag_zero r)
        simpa [c2] using h2
      refine ⟨c1, c2, fun h ↦ by
        have := congrArg Fin.val h; simp [c1, c2] at this; have := l.size_pos; omega,
        ?_, by dsimp only; rw [nodeBag_zero, hc1_bag, bag_join],
        by dsimp only; rw [nodeBag_zero, hc2_bag, bag_join, hbag]⟩
      ext j
      rw [hchild_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hjpos, hpar⟩
        have hj0 : j.1 ≠ 0 := by omega
        by_cases hjl : j.1 - 1 < l.size
        · by_cases hj1 : j.1 = 1
          · exact Or.inl (Fin.ext hj1)
          · exfalso
            have hval := congrArg Fin.val hpar
            simp [nodeParent, hj0, hjl, hj1] at hval
        · by_cases hjr1 : j.1 = 1 + l.size
          · exact Or.inr (Fin.ext hjr1)
          · exfalso
            have hval := congrArg Fin.val hpar
            simp [nodeParent, hj0, hjl, hjr1] at hval
      · rintro (rfl | rfl)
        · exact ⟨by simp [c1], Fin.ext (nodeParent_join_one l r c1 rfl)⟩
        · exact ⟨by simp [c2], Fin.ext (nodeParent_join_mid l r c2 rfl)⟩
    · by_cases hil : i.1 - 1 < l.size
      · let fl : Fin l.size → Fin (join l r).size := fun k ↦ ⟨k.1 + 1, by simp only [size]; omega⟩
        have hflinj : Function.Injective fl := fun a b h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [fl] at this; omega)
        let il : Fin l.size := ⟨i.1 - 1, hil⟩
        have hfi : fl il = i := Fin.ext (by simp [fl, il]; omega)
        rw [← hfi]
        refine isNiceNode_lift l.size_pos (join l r).size_pos fl hflinj
          (nodeBag_join_left l r) (fun j ↦ ?_) (ihl hl il)
        rw [hchild_eq]
        constructor
        · rintro ⟨hjpos, hpar⟩
          have hj0 : j.1 ≠ 0 := by omega
          have hval := congrArg Fin.val hpar
          by_cases hjl : j.1 - 1 < l.size
          · have hj1 : j.1 ≠ 1 := by
              intro h1
              have h0 := (nodeParent_join_one l r j h1).symm.trans hval
              dsimp [fl] at h0; omega
            let jl : Fin l.size := ⟨j.1 - 1, hjl⟩
            refine ⟨jl, Fin.ext (by simp [fl, jl]; omega),
              (hchild_eq l il jl).mpr ⟨by simp [jl]; omega, ?_⟩⟩
            simp only [nodeParent, hj0, hjl, hj1, ↓reduceDIte] at hval
            ext; dsimp only [fl, il, jl] at hval ⊢; omega
          · exfalso
            by_cases hjr1 : j.1 = 1 + l.size
            · have h0 := (nodeParent_join_mid l r j hjr1).symm.trans hval
              dsimp [fl] at h0; omega
            · simp only [nodeParent, hj0, hjl, hjr1, ↓reduceDIte, fl] at hval
              omega
        · rintro ⟨jl, rfl, hjl⟩
          obtain ⟨hjl_pos, hjl_par⟩ := (hchild_eq l il jl).mp hjl
          exact ⟨by simp [fl], (nodeParent_join_left l r jl hjl_pos).trans (by
            ext; dsimp [fl]; rw [hjl_par])⟩
      · let fr : Fin r.size → Fin (join l r).size :=
          fun k ↦ ⟨k.1 + 1 + l.size, by simp only [size]; omega⟩
        have hfrinj : Function.Injective fr := fun a b h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [fr] at this; omega)
        let ir : Fin r.size := ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩
        have hfi : fr ir = i := Fin.ext (by simp [fr, ir]; omega)
        rw [← hfi]
        refine isNiceNode_lift r.size_pos (join l r).size_pos fr hfrinj
          (nodeBag_join_right l r) (fun j ↦ ?_) (ihr hr ir)
        rw [hchild_eq]
        constructor
        · rintro ⟨hjpos, hpar⟩
          have hj0 : j.1 ≠ 0 := by omega
          have hval := congrArg Fin.val hpar
          by_cases hjl : j.1 - 1 < l.size
          · exfalso
            by_cases hj1 : j.1 = 1
            · have h0 := (nodeParent_join_one l r j hj1).symm.trans hval
              dsimp [fr] at h0; omega
            · simp only [nodeParent, hj0, hjl, hj1, ↓reduceDIte, fr] at hval
              have := (nodeParent l ⟨j.1 - 1, hjl⟩).2; omega
          · have hjr1 : j.1 ≠ 1 + l.size := by
              intro h1
              have h0 := (nodeParent_join_mid l r j h1).symm.trans hval
              dsimp [fr] at h0; omega
            let jr : Fin r.size :=
              ⟨j.1 - 1 - l.size, by have := j.2; simp only [size] at this; omega⟩
            refine ⟨jr, Fin.ext (by simp [fr, jr]; omega),
              (hchild_eq r ir jr).mpr ⟨by simp [jr]; omega, ?_⟩⟩
            simp only [nodeParent, hj0, hjl, hjr1, ↓reduceDIte] at hval
            ext; dsimp only [fr, ir, jr] at hval ⊢; omega
        · rintro ⟨jr, rfl, hjr⟩
          obtain ⟨hjr_pos, hjr_par⟩ := (hchild_eq r ir jr).mp hjr
          exact ⟨by simp [fr], (nodeParent_join_right l r jr hjr_pos).trans (by
            ext; dsimp [fr]; rw [hjr_par])⟩

/-- Every valid algebraic `NiceCliqueTree` of `G` induces a graph-theoretic
`IsNiceCliqueTreeDecomp` on `Fin T.size` with root `⟨0, T.size_pos⟩` and root bag `T.bag`. -/
theorem IsNiceCliqueTreeOf.toIsNiceCliqueTreeDecomp [Fintype V] {G : SimpleGraph V}
    {T : NiceCliqueTree V} (hT : T.IsNiceCliqueTreeOf G) :
    ∃ (tree : SimpleGraph (Fin T.size)) (X : Fin T.size → Set V),
      IsNiceCliqueTreeDecomp G tree X ⟨0, T.size_pos⟩ ∧ X ⟨0, T.size_pos⟩ = (T.bag : Set V) := by
  refine ⟨parentTree (nodeParent T) (nodeParent_lt T), fun i ↦ (nodeBag T i : Set V), ?_,
    by dsimp only; rw [nodeBag_zero]⟩
  refine ⟨⟨parentTree_isTree T.size_pos (nodeParent T) (nodeParent_lt T), ?_, ?_, ?_⟩,
    fun i ↦ nodeBag_isClique hT.1 i, fun i ↦ node_isNiceNode hT.1 i⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact exists_nodeBag_mem_of_mem_subtreeVerts T (hT.2.1 ▸ Finset.mem_univ x)
  · intro u v hadj
    exact exists_nodeBag_of_coversPair (hT.2.2 hadj)
  · intro x
    exact nodeBag_fiber_preconnected hT.1 x

/-- For a valid join-rooted `NiceCliqueTree.join l r`, the induced nice clique tree decomposition
splits at the root `0` into two disjoint child sectors whose bag unions equal `l.subtreeVerts` and
`r.subtreeVerts`. -/
theorem IsNiceCliqueTreeOf.toIsNiceCliqueTreeDecomp_join [Fintype V] {G : SimpleGraph V}
    {l r : NiceCliqueTree V} (hT : (join l r).IsNiceCliqueTreeOf G) :
    ∃ (tree : SimpleGraph (Fin (join l r).size)) (X : Fin (join l r).size → Set V)
      (hNice : IsNiceCliqueTreeDecomp G tree X ⟨0, (join l r).size_pos⟩)
      (c₁ c₂ : Fin (join l r).size),
      hNice.1.isTree.IsChild ⟨0, (join l r).size_pos⟩ ⟨0, (join l r).size_pos⟩ c₁ ∧
      hNice.1.isTree.IsChild ⟨0, (join l r).size_pos⟩ ⟨0, (join l r).size_pos⟩ c₂ ∧
      c₁ ≠ c₂ ∧
      X ⟨0, (join l r).size_pos⟩ = (l.bag : Set V) ∧
      (⋃ i ∈ hNice.1.isTree.sector ⟨0, (join l r).size_pos⟩ c₁, X i) = (l.subtreeVerts : Set V) ∧
      (⋃ j ∈ hNice.1.isTree.sector ⟨0, (join l r).size_pos⟩ c₂, X j) =
        (r.subtreeVerts : Set V) := by
  let tree := parentTree (nodeParent (join l r)) (nodeParent_lt (join l r))
  let htree := parentTree_isTree (join l r).size_pos
    (nodeParent (join l r)) (nodeParent_lt (join l r))
  let X : Fin (join l r).size → Set V := fun i ↦ (nodeBag (join l r) i : Set V)
  have hNice : IsNiceCliqueTreeDecomp G tree X ⟨0, (join l r).size_pos⟩ := by
    refine ⟨⟨htree, ?_, ?_, ?_⟩, fun i ↦ nodeBag_isClique hT.1 i, fun i ↦ node_isNiceNode hT.1 i⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Finset.mem_coe]
      exact exists_nodeBag_mem_of_mem_subtreeVerts (join l r) (hT.2.1 ▸ Finset.mem_univ x)
    · intro u v hadj
      exact exists_nodeBag_of_coversPair (hT.2.2 hadj)
    · intro x
      exact nodeBag_fiber_preconnected hT.1 x
  let c₁ : Fin (join l r).size := ⟨1, by simp only [size]; have := l.size_pos; omega⟩
  let c₂ : Fin (join l r).size := ⟨1 + l.size, by simp only [size]; have := r.size_pos; omega⟩
  have hc₁ : htree.IsChild ⟨0, (join l r).size_pos⟩ ⟨0, (join l r).size_pos⟩ c₁ :=
    (parentTree_isChild_iff (join l r).size_pos
      (nodeParent (join l r)) (nodeParent_lt (join l r)) _ _).mpr
      ⟨by simp [c₁], Fin.ext (nodeParent_join_one l r c₁ rfl)⟩
  have hc₂ : htree.IsChild ⟨0, (join l r).size_pos⟩ ⟨0, (join l r).size_pos⟩ c₂ :=
    (parentTree_isChild_iff (join l r).size_pos
      (nodeParent (join l r)) (nodeParent_lt (join l r)) _ _).mpr
      ⟨by simp [c₂], Fin.ext (nodeParent_join_mid l r c₂ rfl)⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ by
    have := congrArg Fin.val h; simp [c₁, c₂] at this; have := l.size_pos; omega
  have hanc_step : ∀ (m : ℕ) (hm : m < (join l r).size),
      (0 < m ∧ m - 1 < l.size →
        (⟨m, hm⟩ : Fin (join l r).size) ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₁) ∧
      (1 + l.size ≤ m →
        (⟨m, hm⟩ : Fin (join l r).size) ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₂) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      constructor
      · rintro ⟨hm0, hml⟩
        by_cases hm1 : m = 1
        · have heq : (⟨m, hm⟩ : Fin (join l r).size) = c₁ := Fin.ext hm1
          rw [heq]; exact htree.self_mem_sector _ _
        · have hpar := nodeParent_join_left l r ⟨m - 1, hml⟩ (by dsimp only; omega)
          let p := nodeParent (join l r) ⟨m, hm⟩
          have hp_lt : p.1 < m := nodeParent_lt (join l r) ⟨m, hm⟩ hm0
          have heq : (⟨(⟨m - 1, hml⟩ : Fin l.size).1 + 1, by simp only [size]; omega⟩ :
              Fin (join l r).size) = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
          have hp_val : p.1 = (nodeParent l ⟨m - 1, hml⟩).1 + 1 := by
            have := congrArg Fin.val (heq ▸ hpar)
            exact this
          have hp_pos : 0 < p.1 := by omega
          have hp_ml : p.1 - 1 < l.size := by
            have := (nodeParent l ⟨m - 1, hml⟩).2; omega
          have hp_sec : p ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₁ :=
            (ih p.1 hp_lt p.2).1 ⟨hp_pos, hp_ml⟩
          have hchild_p : htree.IsChild ⟨0, (join l r).size_pos⟩ p ⟨m, hm⟩ :=
            (parentTree_isChild_iff (join l r).size_pos
              (nodeParent (join l r)) (nodeParent_lt (join l r)) _ _).mpr ⟨hm0, rfl⟩
          exact htree.isAncestor_trans hp_sec hchild_p.isAncestor
      · intro hmr
        by_cases hmr1 : m = 1 + l.size
        · have heq : (⟨m, hm⟩ : Fin (join l r).size) = c₂ := Fin.ext hmr1
          rw [heq]; exact htree.self_mem_sector _ _
        · have hm0 : 0 < m := by omega
          have hmr_lt : m - 1 - l.size < r.size := by simp only [size] at hm; omega
          have hpar := nodeParent_join_right l r ⟨m - 1 - l.size, hmr_lt⟩ (by dsimp only; omega)
          let p := nodeParent (join l r) ⟨m, hm⟩
          have hp_lt : p.1 < m := nodeParent_lt (join l r) ⟨m, hm⟩ hm0
          have heq : (⟨(⟨m - 1 - l.size, hmr_lt⟩ : Fin r.size).1 + 1 + l.size,
              by simp only [size]; omega⟩ : Fin (join l r).size) = ⟨m, hm⟩ :=
            Fin.ext (by dsimp only; omega)
          have hp_val : p.1 = (nodeParent r ⟨m - 1 - l.size, hmr_lt⟩).1 + 1 + l.size := by
            have := congrArg Fin.val (heq ▸ hpar)
            exact this
          have hp_ge : 1 + l.size ≤ p.1 := by omega
          have hp_sec : p ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₂ :=
            (ih p.1 hp_lt p.2).2 hp_ge
          have hchild_p : htree.IsChild ⟨0, (join l r).size_pos⟩ p ⟨m, hm⟩ :=
            (parentTree_isChild_iff (join l r).size_pos
              (nodeParent (join l r)) (nodeParent_lt (join l r)) _ _).mpr ⟨hm0, rfl⟩
          exact htree.isAncestor_trans hp_sec hchild_p.isAncestor
  have hdisj := htree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne
  refine ⟨tree, X, hNice, c₁, c₂, hc₁, hc₂, hc_ne,
    by dsimp only [X]; rw [nodeBag_zero]; rfl, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, X]
    constructor
    · rintro ⟨i, hi_sec, hxi⟩
      have hi0 : i.1 ≠ 0 := fun h0 ↦ by
        have hiz : i = ⟨0, (join l r).size_pos⟩ := Fin.ext h0
        exact htree.notMem_sector_of_isChild hc₁ (hiz ▸ hi_sec)
      have hil : i.1 - 1 < l.size := by
        by_contra hge
        have hi_s2 : i ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₂ :=
          (hanc_step i.1 i.2).2 (by omega)
        exact Set.disjoint_left.mp hdisj hi_sec hi_s2
      have heq : (⟨(⟨i.1 - 1, hil⟩ : Fin l.size).1 + 1, by simp only [size]; omega⟩ :
          Fin (join l r).size) = i := Fin.ext (by dsimp only; omega)
      have hbag_eq : nodeBag (join l r) i = nodeBag l ⟨i.1 - 1, hil⟩ := by
        conv_lhs => rw [← heq]
        exact nodeBag_join_left l r ⟨i.1 - 1, hil⟩
      rw [hbag_eq] at hxi
      exact nodeBag_subset_subtreeVerts l _ hxi
    · intro hxl
      obtain ⟨j, hj⟩ := exists_nodeBag_mem_of_mem_subtreeVerts l hxl
      let i : Fin (join l r).size := ⟨j.1 + 1, by simp only [size]; omega⟩
      refine ⟨i, (hanc_step i.1 i.2).1 ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩, ?_⟩
      rw [show nodeBag (join l r) i = nodeBag l j from nodeBag_join_left l r j]
      exact hj
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, X]
    constructor
    · rintro ⟨i, hi_sec, hxi⟩
      have hi0 : i.1 ≠ 0 := fun h0 ↦ by
        have hiz : i = ⟨0, (join l r).size_pos⟩ := Fin.ext h0
        exact htree.notMem_sector_of_isChild hc₂ (hiz ▸ hi_sec)
      have hir : 1 + l.size ≤ i.1 := by
        by_contra hlt
        have hi_s1 : i ∈ htree.sector ⟨0, (join l r).size_pos⟩ c₁ :=
          (hanc_step i.1 i.2).1 ⟨by omega, by omega⟩
        exact Set.disjoint_left.mp hdisj hi_s1 hi_sec
      have hi_r : i.1 - 1 - l.size < r.size := by have := i.2; simp only [size] at this; omega
      have heq : (⟨(⟨i.1 - 1 - l.size, hi_r⟩ : Fin r.size).1 + 1 + l.size,
          by simp only [size]; omega⟩ : Fin (join l r).size) = i := Fin.ext (by dsimp only; omega)
      have hbag_eq : nodeBag (join l r) i = nodeBag r ⟨i.1 - 1 - l.size, hi_r⟩ := by
        conv_lhs => rw [← heq]
        exact nodeBag_join_right l r ⟨i.1 - 1 - l.size, hi_r⟩
      rw [hbag_eq] at hxi
      exact nodeBag_subset_subtreeVerts r _ hxi
    · intro hxr
      obtain ⟨j, hj⟩ := exists_nodeBag_mem_of_mem_subtreeVerts r hxr
      let i : Fin (join l r).size := ⟨j.1 + 1 + l.size, by simp only [size]; omega⟩
      refine ⟨i, (hanc_step i.1 i.2).2 (by dsimp [i]; omega), ?_⟩
      rw [show nodeBag (join l r) i = nodeBag r j from nodeBag_join_right l r j]
      exact hj

end Decidable

end NiceCliqueTree

end Papers.arxiv_2303_10646
