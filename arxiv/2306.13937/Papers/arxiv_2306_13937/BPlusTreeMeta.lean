module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.BPlusTree.Basic
public import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.DataStructure.BPlusTree.MinMax
public import Papers.arxiv_2306_13937.BPlusTreeJoin
public import Papers.arxiv_2306_13937.BPlusTreeLeafJoin
public import Papers.arxiv_2306_13937.BPlusTreeSplit

import Mathlib.Tactic.Linarith

/-!
# B+-Tree Leaf Chaining, Root-Cached Metadata, and Leaf Pointers (Appendix A)

Formalizes the leaf-chain (`leftmost_leaf`, `rightmost_leaf`, functional `nextLeafAt` over
`tr.leaves`), root-cached metadata (`height`, `leftmost`, `rightmost`), and explicit disk-page
`next_leaf` pointer store model from Appendix A (`main.tex:735-741, 776, 808-810, 824-826`) on
top of `Cslib.DataStructure.BPlusTree`:

* `leftmostLeaf`, `rightmostLeaf`, `nextLeafAt`: functional leaf-chain views over `tr.leaves`.
* `leaves_bPlusJoinM_of_two_le`: literal leaf-chain concatenation `tr.leaves = l.leaves ++
  r.leaves` for height `≥ 2` joins (`next_leaf(rightmost_leaf(T_left)) <- leftmost_leaf(T_right)`).
* `MetaBPlusTree`, `bPlusJoinMetaM`: $O(1)$ root-metadata-cached wrapper for Algorithm 3 reading
  `cachedHeight`, `leftmost`, and `rightmost` from the root arguments without descending the
  trees for `height` or `min?` and updating root metadata in $O(1)$, proved identical in
  underlying tree and disk-page cost to `bPlusJoinM` (`bPlusJoinMetaM_eq_bPlusJoinM`).
* `bPlusSplitMetaM`, `bPlusSplitMetaM_eq_bPlusSplitM`, `leaves_bPlusSplitMetaM`: genuine
  `MetaBPlusTree`-recursive Algorithm 4 that reads and propagates `(cachedHeight, leftmost,
  rightmost)` downward without calling `bPlusSplitM`, `bPlusJoinM`, `MetaBPlusTree.ofBPlusTree`,
  `.height`, or `min?`, combines partial results via `bPlusJoinMetaM`, and proves exact leaf-chain
  partition + `nextLeafAt` pointer preservation outside at most `5` boundary leaves.
* `LeafNode`, `LeafStore`, `LeafChainRep`, `linkJoinLeafStoreM`, `splitLeafNodeM`: explicit
  disk-page `next_leaf` pointer layer modeling mutable sibling-pointer updates (`main.tex:776,
  808-810, 824-826`) with formal preservation proofs for unsplit prefix/suffix leaf pages.
-/

public section

namespace Papers.arxiv_2306_13937

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure Cslib.DataStructure.BPlusTree

private theorem toTree_tree {α β : Type} (c : BPlusTree α β) :
    (InsertResult.tree c).toTree = c := rfl

private theorem toTree_split {α β : Type} (l : BPlusTree α β) (s : α) (r : BPlusTree α β) :
    (InsertResult.split l s r).toTree = BPlusTree.node l [(s, r)] := rfl

/-- Leftmost leaf entry list of a B+-tree (`leftmost_leaf`, `main.tex:737, 776`). -/
@[expose] def leftmostLeaf {α β : Type} : BPlusTree α β → List (α × β)
  | .leaf entries => entries
  | .node first _ => leftmostLeaf first

/-- Rightmost leaf entry list of a B+-tree (`rightmost_leaf`, `main.tex:737, 776`). -/
@[expose] def rightmostLeaf {α β : Type} : BPlusTree α β → List (α × β)
  | .leaf entries => entries
  | .node first [] => rightmostLeaf first
  | .node _ ((_, c) :: rest) => rightmostLeaf (.node c rest)
termination_by tr => sizeOf tr

private theorem rightmostLeaf_leaf {α β : Type} (entries : List (α × β)) :
    rightmostLeaf (.leaf entries) = entries := by
  rw [rightmostLeaf]

private theorem rightmostLeaf_node_nil {α β : Type} (first : BPlusTree α β) :
    rightmostLeaf (.node first []) = rightmostLeaf first := by
  conv_lhs => unfold rightmostLeaf

/-- Next sibling leaf in the left-to-right leaf chain `tr.leaves` (`next_leaf`, `main.tex:735`). -/
@[expose] def nextLeafAt {α β : Type} (tr : BPlusTree α β) (i : ℕ) : Option (List (α × β)) :=
  tr.leaves[i + 1]?

/-- The head of `tr.leaves` is `leftmostLeaf tr`. -/
theorem head?_leaves {α β : Type} (tr : BPlusTree α β) :
    tr.leaves.head? = some (leftmostLeaf tr) := by
  induction tr with
  | leaf entries => simp [leftmostLeaf]
  | node first rest ih _ =>
    rw [leaves_node, leftmostLeaf, List.head?_append_of_ne_nil _ (leaves_ne_nil first)]
    exact ih

/-- The last element of `tr.leaves` is `rightmostLeaf tr`. -/
theorem getLast?_leaves {α β : Type} (tr : BPlusTree α β) :
    tr.leaves.getLast? = some (rightmostLeaf tr) := by
  fun_induction rightmostLeaf tr with
  | case1 entries => simp
  | case2 first ih => simpa [leaves_node] using ih
  | case3 first s c rest ih =>
    have hne : (node c rest).leaves ≠ [] := leaves_ne_nil _
    rw [leaves_node, leavesRest]
    change (first.leaves ++ (c.leaves ++ leavesRest rest)).getLast? = _
    rw [← leaves_node, List.getLast?_append_of_ne_nil _ hne]
    exact ih

/-- On a well-formed B+-tree, `(leftmostLeaf tr).head?` equals `min? tr`. -/
theorem leftmostLeaf_head?_eq_min? {α β : Type} [LinearOrder α] {t : ℕ} {tr : BPlusTree α β}
    (hwf : IsWF t tr) : (leftmostLeaf tr).head? = min? tr := by
  induction tr with
  | leaf entries => simp [leftmostLeaf]
  | node first rest ih _ =>
    have hwf_first := hwf.of_mem_children (c := first) List.mem_cons_self
    simp only [leftmostLeaf, min?_node]
    exact ih hwf_first

/-- **Leaf-chain link preservation for Algorithm 3 (`main.tex:776`)**: whenever both `l` and `r`
are well-formed trees of height `≥ 2`, `bPlusJoinM` literally concatenates their left-to-right
leaf chains `tr.leaves = l.leaves ++ r.leaves`, preserving every internal `next_leaf` pointer and
linking `rightmostLeaf l` directly to `leftmostLeaf r` (`nextLeafAt tr (l.leaves.length - 1) =
some (leftmostLeaf r)`). -/
theorem leaves_bPlusJoinM_of_two_le {α β : Type} [LinearOrder α] {t : ℕ}
    {l r : BPlusTree α β} (hl : IsWF t l) (hr : IsWF t r)
    (hl2 : 2 ≤ l.height) (hr2 : 2 ≤ r.height) :
    let tr := (bPlusJoinM t l r).ret
    tr.leaves = l.leaves ++ r.leaves ∧
    leftmostLeaf tr = leftmostLeaf l ∧
    rightmostLeaf tr = rightmostLeaf r ∧
    nextLeafAt tr (l.leaves.length - 1) = some (leftmostLeaf r) := by
  have hner : r.toList ≠ [] := by
    cases r with
    | leaf _ => simp only [height_leaf] at hr2; omega
    | node rf rr => exact toList_ne_nil_of_isWF_ne_leaf_nil hr (by simp)
  obtain ⟨p, hp_min, _, _⟩ := exists_min?_of_isWF_ne_nil' hr hner
  have hnl : l ≠ .leaf [] := by
    intro hnil
    rw [hnil, height_leaf] at hl2
    omega
  have hnr : r ≠ .leaf [] := by
    intro hnil
    rw [hnil, height_leaf] at hr2
    omega
  have hret_core : (bPlusJoinM t l r).ret = (bPlusJoinCoreM t p.1 l r).ret :=
    congrArg TimeM.ret (bPlusJoinM_eq_core hnl hnr hp_min)
  have hleaves : (bPlusJoinM t l r).ret.leaves = l.leaves ++ r.leaves := by
    rw [hret_core, bPlusJoinCoreM_eq]
    by_cases hht : r.height ≤ l.height
    · simp only [TimeM.ret_bind, hht, ↓reduceIte]
      have heq := leaves_joinRightAux_of_two_le t p.1 (l.height - r.height) l r
        hl.balanced hr2 (by omega)
      cases hres : (joinRightAux t p.1 (l.height - r.height) l r).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure]
        rw [hres, toTree_tree] at heq
        exact heq
      | split a s b =>
        dsimp only
        rw [TimeM.ret_bind, TimeM.ret_pure, leaves_node, leavesRest_cons, leavesRest_nil,
          List.append_nil]
        rw [hres, toTree_split, leaves_node, leavesRest_cons, leavesRest_nil,
          List.append_nil] at heq
        exact heq
    · simp only [TimeM.ret_bind, hht, ↓reduceIte]
      have heq := leaves_joinLeftAux_of_two_le t p.1 (r.height - l.height) l r
        hr.balanced hl2 (by omega)
      cases hres : (joinLeftAux t p.1 (r.height - l.height) l r).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure]
        rw [hres, toTree_tree] at heq
        exact heq
      | split a s b =>
        dsimp only
        rw [TimeM.ret_bind, TimeM.ret_pure, leaves_node, leavesRest_cons, leavesRest_nil,
          List.append_nil]
        rw [hres, toTree_split, leaves_node, leavesRest_cons, leavesRest_nil,
          List.append_nil] at heq
        exact heq
  refine ⟨hleaves, ?_, ?_, ?_⟩
  · have h1 := head?_leaves (bPlusJoinM t l r).ret
    rw [hleaves, List.head?_append_of_ne_nil _ (leaves_ne_nil l), head?_leaves] at h1
    exact (Option.some.inj h1).symm
  · have h1 := getLast?_leaves (bPlusJoinM t l r).ret
    rw [hleaves, List.getLast?_append_of_ne_nil _ (leaves_ne_nil r), getLast?_leaves] at h1
    exact (Option.some.inj h1).symm
  · unfold nextLeafAt
    have hlen_pos : 0 < l.leaves.length := List.length_pos_of_ne_nil (leaves_ne_nil l)
    have hidx : l.leaves.length - 1 + 1 = l.leaves.length := Nat.sub_add_cancel hlen_pos
    rw [hleaves, hidx, List.getElem?_append_right le_rfl, Nat.sub_self]
    simpa [List.head?_eq_getElem?] using head?_leaves r

/-- **Root-cached B+-tree metadata carrier (`main.tex:737-740`)**: bundles a
`Cslib.DataStructure.BPlusTree` with the root's $O(1)$-cached `height`, `leftmost` leaf, and
`rightmost` leaf (`"In a real implementation, only the root node (the tree itself) must
maintain them"`). -/
@[ext]
structure MetaBPlusTree (α β : Type) where
  /-- Underlying canonical `Cslib.DataStructure.BPlusTree`. -/
  tree : BPlusTree α β
  /-- Cached height of the tree (`tree.height`). -/
  cachedHeight : ℕ
  /-- Cached pointer/contents of the leftmost leaf (`leftmostLeaf tree`). -/
  leftmost : List (α × β)
  /-- Cached pointer/contents of the rightmost leaf (`rightmostLeaf tree`). -/
  rightmost : List (α × β)

namespace MetaBPlusTree

/-- Invariant asserting that the cached root metadata matches the underlying `BPlusTree`. -/
@[expose] def Valid {α β : Type} (m : MetaBPlusTree α β) : Prop :=
  m.cachedHeight = m.tree.height ∧
  m.leftmost = leftmostLeaf m.tree ∧
  m.rightmost = rightmostLeaf m.tree

/-- Construct a `MetaBPlusTree` from a `BPlusTree`. -/
@[expose] def ofBPlusTree {α β : Type} (tr : BPlusTree α β) : MetaBPlusTree α β where
  tree := tr
  cachedHeight := tr.height
  leftmost := leftmostLeaf tr
  rightmost := rightmostLeaf tr

/-- `ofBPlusTree` always satisfies `Valid`. -/
theorem valid_ofBPlusTree {α β : Type} (tr : BPlusTree α β) : (ofBPlusTree tr).Valid :=
  ⟨rfl, rfl, rfl⟩

end MetaBPlusTree

private theorem leftmostLeaf_ofNode {α β : Type} (t : ℕ) (first : BPlusTree α β)
    (rest : List (Branch α β)) :
    leftmostLeaf (InsertResult.ofNode t first rest).toTree = leftmostLeaf first := by
  unfold InsertResult.ofNode
  split_ifs with h
  · rfl
  · cases rest.drop t with
    | nil => rfl
    | cons sc right => rfl

private theorem rightmostLeaf_append_singleton {α β : Type} (first : BPlusTree α β)
    (init : List (Branch α β)) (s : α) (c : BPlusTree α β) :
    rightmostLeaf (.node first (init ++ [(s, c)])) = rightmostLeaf c := by
  induction init generalizing first with
  | nil => simp [rightmostLeaf]
  | cons e es ih =>
    rcases e with ⟨s', c'⟩
    simp only [List.cons_append, rightmostLeaf]
    exact ih c'

private theorem rightmostLeaf_of_ne_nil {α β : Type} (first : BPlusTree α β)
    {rest : List (Branch α β)} (hrest : rest ≠ []) :
    ∃ init s c, rest = init ++ [(s, c)] ∧ rightmostLeaf (.node first rest) = rightmostLeaf c := by
  cases h : rest.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hrest
  | cons hd tl =>
    rcases hd with ⟨s, c⟩
    have hreq : rest = tl.reverse ++ [(s, c)] := by
      have := congrArg List.reverse h
      simpa using this
    exact ⟨tl.reverse, s, c, hreq, hreq ▸ rightmostLeaf_append_singleton first tl.reverse s c⟩

private theorem rightmostLeaf_toTree_ofNode {α β : Type} (t : ℕ) (first : BPlusTree α β)
    (rest : List (Branch α β)) :
    rightmostLeaf (InsertResult.ofNode t first rest).toTree =
      rightmostLeaf (.node first rest) := by
  have h1 := getLast?_leaves (InsertResult.ofNode t first rest).toTree
  have h2 := getLast?_leaves (.node first rest)
  rw [leaves_toTree_ofNode, h2] at h1
  exact (Option.some.inj h1).symm

private theorem rightmostLeaf_toTree_node_cons {α β : Type} (a b : BPlusTree α β) (s : α)
    (rr : List (Branch α β)) :
    rightmostLeaf (.node a ((s, b) :: rr)) = rightmostLeaf (.node b rr) := by
  conv_lhs => unfold rightmostLeaf

private theorem rightmostLeaf_node_replace_first {α β : Type} (a b : BPlusTree α β)
    {rr : List (Branch α β)} (hrr : rr ≠ []) :
    rightmostLeaf (.node a rr) = rightmostLeaf (.node b rr) := by
  obtain ⟨init, s, c, rfl, h1⟩ := rightmostLeaf_of_ne_nil a hrr
  rw [h1, rightmostLeaf_append_singleton]

private theorem leftmostLeaf_joinRightAux_of_pos {α β : Type} (t : ℕ) (sep : α)
    {d : ℕ} {l r : BPlusTree α β} (hd : 1 ≤ d) (hlh : l.height = r.height + d)
    (hlw : (∀ es, l ≠ .leaf es) → 1 ≤ l.width) :
    leftmostLeaf (joinRightAux t sep d l r).ret.toTree = leftmostLeaf l := by
  cases d with
  | zero => omega
  | succ d =>
    cases l with
    | leaf _ =>
      simp only [height_leaf] at hlh
      have := height_pos (tr := r)
      omega
    | node lf lr =>
      have hlr : lr ≠ [] := by
        intro hnil
        have hpos := hlw (fun _ h ↦ by cases h)
        simp [hnil] at hpos
      cases hrev : lr.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hlr
      | cons last revInit =>
        rcases last with ⟨sLast, cLast⟩
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind, leftmostLeaf]
        cases hres : (joinRightAux t sep d cLast r).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree, leftmostLeaf]
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, leftmostLeaf_ofNode]

private theorem rightmostLeaf_joinRightAux_leaf {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (l : BPlusTree α β) (rs : List (α × β)),
      Balanced l → l.height = 1 + d →
      rightmostLeaf (joinRightAux t sep d l (.leaf rs)).ret.toTree =
        rightmostLeaf (mergeOrShareLeaf t (rightmostLeaf l) rs).toTree := by
  intro d
  induction d with
  | zero =>
    intro l rs _ hlh
    cases l with
    | leaf ls =>
      rw [joinRightAux_zero_leaf, TimeM.ret_bind, TimeM.ret_pure]
      conv_rhs => rw [rightmostLeaf]
    | node first rest =>
      have := height_first_succ_le (first := first) (rest := rest)
      have := height_pos (tr := first)
      omega
  | succ d ih =>
    intro l rs hbl hlh
    cases l with
    | leaf _ =>
      simp only [height_leaf] at hlh
      omega
    | node lf lr =>
      cases hrev : lr.reverse with
      | nil =>
        have hnil : lr = [] := List.reverse_eq_nil_iff.mp hrev
        subst hnil
        have hfl : lf.height = 1 + d := by
          rw [hbl.height_node] at hlh; omega
        have hih := ih lf rs hbl.first hfl
        rw [joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind, rightmostLeaf]
        cases hres : (joinRightAux t sep d lf (.leaf rs)).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree]
          rw [hres, toTree_tree] at hih
          simpa [rightmostLeaf] using hih
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, rightmostLeaf_toTree_ofNode]
          rw [hres, toTree_split] at hih
          simpa [rightmostLeaf] using hih
      | cons last revInit =>
        rcases last with ⟨sLast, cLast⟩
        have hlr : lr = revInit.reverse ++ [(sLast, cLast)] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hc_mem : (sLast, cLast) ∈ lr := by rw [hlr]; simp
        have hcl_eq : cLast.height = lf.height := hbl.height_of_mem_rest hc_mem
        have hcl : cLast.height = 1 + d := by
          rw [hbl.height_node] at hlh
          omega
        have hih := ih cLast rs (hbl.of_mem_rest hc_mem) hcl
        have hrm_l : rightmostLeaf (.node lf lr) = rightmostLeaf cLast := by
          rw [hlr]
          exact rightmostLeaf_append_singleton lf revInit.reverse sLast cLast
        rw [hrm_l, joinRightAux_succ_node, hrev]
        simp only [TimeM.ret_bind]
        cases hres : (joinRightAux t sep d cLast (.leaf rs)).ret with
        | tree c =>
          dsimp only
          rw [TimeM.ret_pure, toTree_tree, rightmostLeaf_append_singleton]
          rw [hres, toTree_tree] at hih
          exact hih
        | split a s b =>
          dsimp only
          rw [TimeM.ret_pure, rightmostLeaf_toTree_ofNode]
          have happ : revInit.reverse ++ [(sLast, a), (s, b)] =
              (revInit.reverse ++ [(sLast, a)]) ++ [(s, b)] := by simp
          rw [happ, rightmostLeaf_append_singleton]
          rw [hres, toTree_split] at hih
          simpa [rightmostLeaf] using hih

private theorem rightmostLeaf_joinLeftAux_of_pos {α β : Type} (t : ℕ) (sep : α)
    {d : ℕ} {l r : BPlusTree α β} (hd : 1 ≤ d) (hrh : r.height = l.height + d)
    (hrw : (∀ es, r ≠ .leaf es) → 1 ≤ r.width) :
    rightmostLeaf (joinLeftAux t sep d l r).ret.toTree = rightmostLeaf r := by
  cases d with
  | zero => omega
  | succ d =>
    cases r with
    | leaf _ =>
      simp only [height_leaf] at hrh
      have := height_pos (tr := l)
      omega
    | node rf rr =>
      have hrr : rr ≠ [] := by
        intro hnil
        have hpos := hrw (fun _ h ↦ by cases h)
        simp [hnil] at hpos
      rw [joinLeftAux_succ_node]
      simp only [TimeM.ret_bind]
      cases hres : (joinLeftAux t sep d l rf).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure, toTree_tree]
        exact rightmostLeaf_node_replace_first c rf hrr
      | split a s b =>
        dsimp only
        rw [TimeM.ret_pure, rightmostLeaf_toTree_ofNode,
          rightmostLeaf_toTree_node_cons]
        exact rightmostLeaf_node_replace_first b rf hrr

private theorem leftmostLeaf_joinLeftAux_leaf {α β : Type} (t : ℕ) (sep : α) :
    ∀ (d : ℕ) (ls : List (α × β)) (r : BPlusTree α β),
      Balanced r → r.height = 1 + d →
      leftmostLeaf (joinLeftAux t sep d (.leaf ls) r).ret.toTree =
        leftmostLeaf (mergeOrShareLeaf t ls (leftmostLeaf r)).toTree := by
  intro d
  induction d with
  | zero =>
    intro ls r _ hrh
    cases r with
    | leaf rs =>
      rw [joinLeftAux_zero_leaf, TimeM.ret_bind, TimeM.ret_pure]
      conv_rhs => rw [leftmostLeaf]
    | node rf rr =>
      have := height_first_succ_le (first := rf) (rest := rr)
      have := height_pos (tr := rf)
      omega
  | succ d ih =>
    intro ls r hbr hrh
    cases r with
    | leaf _ =>
      simp only [height_leaf] at hrh
      omega
    | node rf rr =>
      have hrf : rf.height = 1 + d := by
        rw [hbr.height_node] at hrh; omega
      have hih := ih ls rf hbr.first hrf
      rw [joinLeftAux_succ_node]
      simp only [TimeM.ret_bind, leftmostLeaf]
      cases hres : (joinLeftAux t sep d (.leaf ls) rf).ret with
      | tree c =>
        dsimp only
        rw [TimeM.ret_pure, toTree_tree]
        rw [hres, toTree_tree] at hih
        simpa [leftmostLeaf] using hih
      | split a s b =>
        dsimp only
        rw [TimeM.ret_pure, leftmostLeaf_ofNode]
        rw [hres, toTree_split] at hih
        simpa [leftmostLeaf] using hih

/-- Package the resulting root metadata after `joinRightAux` / `joinLeftAux` in `O(1)` time. -/
@[expose] def finishJoinMeta {α β : Type} (baseH : ℕ) (newLeft newRight : List (α × β)) :
    InsertResult α β → TimeM ℕ (MetaBPlusTree α β)
  | .tree tr => pure ⟨tr, baseH, newLeft, newRight⟩
  | .split a s b => TimeM.tick 1 >>= fun _ ↦
      pure ⟨BPlusTree.node a [(s, b)], baseH + 1, newLeft, newRight⟩

/-- **Algorithm 3 with $O(1)$ root-cached metadata (`main.tex:737-740, 758-785`)**: reads
`height`, `leftmost`, and `rightmost` directly from root metadata (without descending `r` via
`min?` or recomputing heights) and maintains the root metadata in $O(1)$ time. -/
@[expose] def bPlusJoinMetaM {α β : Type} (t : ℕ) (L R : MetaBPlusTree α β) :
    TimeM ℕ (MetaBPlusTree α β) :=
  match L.leftmost, R.leftmost with
  | [], _ => pure R
  | _, [] => pure L
  | _, (sep, _) :: _ => do
    TimeM.tick 2
    let boundary := (mergeOrShareLeaf t L.rightmost R.leftmost).toTree
    if R.cachedHeight ≤ L.cachedHeight then
      let res ← joinRightAux t sep (L.cachedHeight - R.cachedHeight) L.tree R.tree
      let newLeft :=
        if L.cachedHeight = 1 ∧ R.cachedHeight = 1 then leftmostLeaf boundary else L.leftmost
      let newRight := if R.cachedHeight = 1 then rightmostLeaf boundary else R.rightmost
      finishJoinMeta L.cachedHeight newLeft newRight res
    else
      let res ← joinLeftAux t sep (R.cachedHeight - L.cachedHeight) L.tree R.tree
      let newLeft := if L.cachedHeight = 1 then leftmostLeaf boundary else L.leftmost
      finishJoinMeta R.cachedHeight newLeft R.rightmost res

private theorem leftmostLeaf_ne_nil_of_isWF_ne_nil {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : BPlusTree α β} (h : IsWF t tr) (hne : tr ≠ .leaf []) :
    leftmostLeaf tr ≠ [] := by
  cases tr with
  | leaf entries => exact fun heq ↦ hne (congrArg BPlusTree.leaf heq)
  | node first rest =>
    have hocc := h.occupied_of_mem_children first List.mem_cons_self
    have h2 : 2 ≤ t := h.two_le
    clear h hne
    induction first with
    | leaf entries =>
      cases hocc with
      | leaf hlo _ =>
        simp only [leftmostLeaf]
        intro hnil
        simp [hnil] at hlo
        omega
    | node f r ih _ => exact ih hocc.first

private theorem valid_finishJoinMeta {α β : Type} (baseH : ℕ)
    (newLeft newRight : List (α × β)) (res : InsertResult α β)
    (hleft : newLeft = leftmostLeaf res.toTree)
    (hright : newRight = rightmostLeaf res.toTree)
    (hHt : ∀ tr, res = .tree tr → tr.height = baseH)
    (hHs : ∀ a s b, res = .split a s b →
      a.height = baseH ∧ b.height = baseH ∧ Balanced a ∧ Balanced b) :
    (finishJoinMeta baseH newLeft newRight res).ret.Valid := by
  cases hres : res with
  | tree tr =>
    rw [hres] at hleft hright
    dsimp only [InsertResult.toTree] at hleft hright
    exact ⟨(hHt tr hres).symm, hleft, hright⟩
  | split a s b =>
    rcases hHs a s b hres with ⟨ha, hb, _, _⟩
    rw [hres] at hleft hright
    dsimp only [InsertResult.toTree] at hleft hright
    simp only [finishJoinMeta, TimeM.ret_bind, TimeM.ret_pure, MetaBPlusTree.Valid]
    refine ⟨?_, hleft, hright⟩
    simp only [height_node, heightRest_cons, heightRest_nil, ha, hb]
    omega

/-- On valid well-formed `MetaBPlusTree`s, `bPlusJoinMetaM` returns the exact same underlying
`BPlusTree` and exact same disk-page cost as `bPlusJoinM` while preserving `MetaBPlusTree.Valid`
and `IsWF`. -/
theorem bPlusJoinMetaM_eq_bPlusJoinM {α β : Type} [LinearOrder α] {t : ℕ}
    {L R : MetaBPlusTree α β} (hLv : L.Valid) (hRv : R.Valid)
    (hl : IsWF t L.tree) (hr : IsWF t R.tree)
    (hord : ∀ p ∈ L.tree.toList, ∀ q ∈ R.tree.toList, p.1 < q.1) :
    let outM := bPlusJoinMetaM t L R
    let out := bPlusJoinM t L.tree R.tree
    outM.ret.tree = out.ret ∧ outM.time = out.time ∧ outM.ret.Valid ∧ IsWF t outM.ret.tree := by
  dsimp only
  rcases hLv with ⟨hLh, hLl, hLr⟩
  rcases hRv with ⟨hRh, hRl, hRr⟩
  by_cases hLnil : L.tree = .leaf []
  · have hLl_nil : L.leftmost = [] := by rw [hLl, hLnil]; rfl
    have hret : (bPlusJoinMetaM t L R).ret = R := by simp [bPlusJoinMetaM, hLl_nil]
    have htime : (bPlusJoinMetaM t L R).time = 0 := by simp [bPlusJoinMetaM, hLl_nil]
    rw [hret, htime, hLnil]
    exact ⟨by simp, by simp, ⟨hRh, hRl, hRr⟩, hr⟩
  · have hLl_ne : L.leftmost ≠ [] := hLl ▸ leftmostLeaf_ne_nil_of_isWF_ne_nil hl hLnil
    by_cases hRnil : R.tree = .leaf []
    · have hRl_nil : R.leftmost = [] := by rw [hRl, hRnil]; rfl
      cases hLl_eq : L.leftmost with
      | nil => exact absurd hLl_eq hLl_ne
      | cons hdL tlL =>
        have hret : (bPlusJoinMetaM t L R).ret = L := by simp [bPlusJoinMetaM, hLl_eq, hRl_nil]
        have htime : (bPlusJoinMetaM t L R).time = 0 := by simp [bPlusJoinMetaM, hLl_eq, hRl_nil]
        rw [hret, htime, hRnil]
        exact ⟨by simp, by simp, ⟨hLh, hLl, hLr⟩, hl⟩
    · have hRl_ne : R.leftmost ≠ [] := hRl ▸ leftmostLeaf_ne_nil_of_isWF_ne_nil hr hRnil
      cases hLl_eq : L.leftmost with
      | nil => exact absurd hLl_eq hLl_ne
      | cons hdL tlL =>
        cases hRl_eq : R.leftmost with
        | nil => exact absurd hRl_eq hRl_ne
        | cons hdR tlR =>
          have hminR : min? R.tree = some hdR := by
            rw [← leftmostLeaf_head?_eq_min? hr, ← hRl, hRl_eq]; rfl
          have hJoin_eq : bPlusJoinM t L.tree R.tree = bPlusJoinCoreM t hdR.1 L.tree R.tree :=
            bPlusJoinM_eq_core hLnil hRnil hminR
          have hcorr := bPlusJoinM_correct hl hr hord
          have hnel : L.tree.toList ≠ [] := by
            cases hLtr : L.tree with
            | leaf ls =>
              cases ls with
              | nil => exact absurd hLtr hLnil
              | cons _ _ => simp
            | node _ _ => exact toList_ne_nil_of_isWF_ne_leaf_nil (hLtr ▸ hl) (by simp)
          have hner : R.tree.toList ≠ [] := by
            cases hRtr : R.tree with
            | leaf rs =>
              cases rs with
              | nil => exact absurd hRtr hRnil
              | cons _ _ => simp
            | node _ _ => exact toList_ne_nil_of_isWF_ne_leaf_nil (hRtr ▸ hr) (by simp)
          obtain ⟨p, hp_min, hp_mem, hp_le⟩ := exists_min?_of_isWF_ne_nil' hr hner
          rw [hminR, Option.some.injEq] at hp_min
          subst p
          have hlt_sep : ∀ q ∈ L.tree.toList, q.1 < hdR.1 := fun q hq ↦ hord q hq hdR hp_mem
          have hmeta_step :
              (bPlusJoinMetaM t L R).ret.tree = (bPlusJoinCoreM t hdR.1 L.tree R.tree).ret ∧
              (bPlusJoinMetaM t L R).time = (bPlusJoinCoreM t hdR.1 L.tree R.tree).time := by
            unfold bPlusJoinMetaM
            rw [bPlusJoinCoreM_eq]
            simp only [hLl_eq, hRl_eq, hLh, hRh]
            by_cases hht : R.tree.height ≤ L.tree.height
            · simp only [hht, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
              cases (joinRightAux t hdR.1 (L.tree.height - R.tree.height) L.tree R.tree).ret with
              | tree tr => simp [finishJoinMeta]
              | split a s b => simp [finishJoinMeta]
            · simp only [hht, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
              cases (joinLeftAux t hdR.1 (R.tree.height - L.tree.height) L.tree R.tree).ret with
              | tree tr => simp [finishJoinMeta]
              | split a s b => simp [finishJoinMeta]
          rw [hJoin_eq]
          refine ⟨hmeta_step.1, hmeta_step.2, ?_, hmeta_step.1 ▸ hJoin_eq ▸ hcorr.1⟩
          unfold bPlusJoinMetaM
          simp only [hLl_eq, hRl_eq, hLh, hRh]
          by_cases hht : R.tree.height ≤ L.tree.height
          · simp only [hht, ↓reduceIte, TimeM.ret_bind]
            have hH := joinRightAux_height_of_isWF hl hr hord hht hdR.1 hlt_sep hp_le hner
            refine valid_finishJoinMeta _ _ _ _ ?_ ?_
              (fun tr h ↦ by rwa [h] at hH) (fun a s b h ↦ by rwa [h] at hH)
            · split_ifs with h11
              · cases hLtr : L.tree with
                | node first rest =>
                  have := height_pos (tr := first)
                  simp only [hLtr, height_node] at h11
                  omega
                | leaf ls =>
                  cases hRtr : R.tree with
                  | node first rest =>
                    have := height_pos (tr := first)
                    simp only [hRtr, height_node] at h11
                    omega
                  | leaf rs =>
                    simp only [height_leaf, Nat.sub_self]
                    rw [joinRightAux_zero_leaf, TimeM.ret_bind, TimeM.ret_pure]
                    have hlr_ls : L.rightmost = ls := by simp only [hLr, hLtr, rightmostLeaf]
                    have hrl_rs : hdR :: tlR = rs := by rw [← hRl_eq, hRl, hRtr]; rfl
                    rw [hlr_ls, hrl_rs]
              · have := height_pos (tr := L.tree)
                have := height_pos (tr := R.tree)
                have hdpos : 1 ≤ L.tree.height - R.tree.height ∨ R.tree.height ≥ 2 := by omega
                rcases hdpos with hd | hr2
                · rw [← hLl_eq, hLl]
                  exact (leftmostLeaf_joinRightAux_of_pos t hdR.1 hd (by omega) hl.width_pos).symm
                · have hleav := leaves_joinRightAux_of_two_le t hdR.1
                    (L.tree.height - R.tree.height) L.tree R.tree hl.balanced hr2 (by omega)
                  have h1 := head?_leaves
                    (joinRightAux t hdR.1 (L.tree.height - R.tree.height) L.tree R.tree).ret.toTree
                  rw [hleav, List.head?_append_of_ne_nil _ (leaves_ne_nil L.tree),
                    head?_leaves] at h1
                  rw [← hLl_eq, hLl]
                  exact Option.some.inj h1
            · split_ifs with hr1
              · cases hRtr : R.tree with
                | node first rest =>
                  have hbh := hr.balanced
                  rw [hRtr] at hbh
                  rw [hRtr, hbh.height_node] at hr1
                  have := height_pos (tr := first)
                  omega
                | leaf rs =>
                  have heq := rightmostLeaf_joinRightAux_leaf t hdR.1 (L.tree.height - 1)
                    L.tree rs hl.balanced (by omega)
                  have hrl_rs : hdR :: tlR = rs := by rw [← hRl_eq, hRl, hRtr]; rfl
                  have hhl : L.tree.height - R.tree.height = L.tree.height - 1 := by rw [hr1]
                  rw [hRtr] at hhl
                  rw [hrl_rs, hLr, hhl]
                  exact heq.symm
              · have hr2 : 2 ≤ R.tree.height := by have := height_pos (tr := R.tree); omega
                have hleav := leaves_joinRightAux_of_two_le t hdR.1
                  (L.tree.height - R.tree.height) L.tree R.tree hl.balanced hr2 (by omega)
                have h1 := getLast?_leaves
                  (joinRightAux t hdR.1 (L.tree.height - R.tree.height) L.tree R.tree).ret.toTree
                rw [hleav, List.getLast?_append_of_ne_nil _ (leaves_ne_nil R.tree),
                  getLast?_leaves] at h1
                rw [hRr]
                exact Option.some.inj h1
          · simp only [hht, ↓reduceIte, TimeM.ret_bind]
            have hH := joinLeftAux_height_of_isWF hl hr hord (by omega) hdR.1 hlt_sep hp_le hnel
            refine valid_finishJoinMeta _ _ _ _ ?_ ?_
              (fun tr h ↦ by rwa [h] at hH) (fun a s b h ↦ by rwa [h] at hH)
            · split_ifs with hl1
              · cases hLtr : L.tree with
                | node first rest =>
                  have hbh := hl.balanced
                  rw [hLtr] at hbh
                  rw [hLtr, hbh.height_node] at hl1
                  have := height_pos (tr := first)
                  omega
                | leaf ls =>
                  have heq := leftmostLeaf_joinLeftAux_leaf t hdR.1 (R.tree.height - 1)
                    ls R.tree hr.balanced (by omega)
                  have hlr_ls : L.rightmost = ls := by simp only [hLr, hLtr, rightmostLeaf]
                  have hhr : R.tree.height - L.tree.height = R.tree.height - 1 := by rw [hl1]
                  rw [hLtr] at hhr
                  rw [hlr_ls, ← hRl_eq, hRl, hhr]
                  exact heq.symm
              · have hl2 : 2 ≤ L.tree.height := by have := height_pos (tr := L.tree); omega
                have hleav := leaves_joinLeftAux_of_two_le t hdR.1
                  (R.tree.height - L.tree.height) L.tree R.tree hr.balanced hl2 (by omega)
                have h1 := head?_leaves
                  (joinLeftAux t hdR.1 (R.tree.height - L.tree.height) L.tree R.tree).ret.toTree
                rw [hleav, List.head?_append_of_ne_nil _ (leaves_ne_nil L.tree),
                  head?_leaves] at h1
                rw [← hLl_eq, hLl]
                exact Option.some.inj h1
            · rw [hRr]
              exact (rightmostLeaf_joinLeftAux_of_pos t hdR.1 (by omega) (by omega)
                hr.width_pos).symm

/-- Right-branch metadata helper for `bPlusSplitMetaAux`. -/
@[expose] def splitRightMeta {α β : Type} (h : ℕ) (rm : List (α × β)) :
    List (Branch α β) → MetaBPlusTree α β
  | [] => ⟨.leaf [], 1, [], []⟩
  | [(_, c)] => ⟨c, h - 1, leftmostLeaf c, rm⟩
  | (_, c) :: e :: es => ⟨.node c (e :: es), h, leftmostLeaf c, rm⟩

/-- Left-branch metadata helper for `bPlusSplitMetaAux`. -/
@[expose] def splitLeftMeta {α β : Type} (h : ℕ) (lm : List (α × β))
    (first : BPlusTree α β) : List (Branch α β) → MetaBPlusTree α β
  | [] => ⟨first, h - 1, lm, rightmostLeaf first⟩
  | e :: es => ⟨.node first (e :: es), h, lm, rightmostLeaf (.node first (e :: es))⟩

/-- Recursive step of Algorithm 4 maintaining `MetaBPlusTree` root metadata (`cachedHeight`,
`leftmost`, `rightmost`) and joining split subtrees via `bPlusJoinMetaM`, without calling
`bPlusSplitM`, `bPlusJoinM`, `MetaBPlusTree.ofBPlusTree`, `.height`, or `min?`. -/
@[expose] def bPlusSplitMetaAux {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    (h : ℕ) (lm rm : List (α × β)) :
    BPlusTree α β → TimeM ℕ (MetaBPlusTree α β × MetaBPlusTree α β)
  | .leaf entries => do
    TimeM.tick 3
    let ls := entries.takeWhile fun p ↦ decide (p.1 < k)
    let rs := entries.dropWhile fun p ↦ decide (p.1 < k)
    pure (⟨.leaf ls, 1, ls, ls⟩, ⟨.leaf rs, 1, rs, rs⟩)
  | .node first rest => do
    TimeM.tick 3
    let leftBr := rest.takeWhile fun e ↦ decide (e.1 < k)
    let rightBr := rest.dropWhile fun e ↦ decide (e.1 < k)
    let tRightMeta := splitRightMeta h rm rightBr
    if hnil : leftBr = [] then
      let tLeftMeta : MetaBPlusTree α β := ⟨.leaf [], 1, [], []⟩
      let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf first
      let (l', r') ← bPlusSplitMetaAux t k (h - 1) lm childRm first
      let resL ← bPlusJoinMetaM t tLeftMeta l'
      let resR ← bPlusJoinMetaM t r' tRightMeta
      pure (resL, resR)
    else
      let init := leftBr.dropLast
      let cLast := (leftBr.getLast hnil).2
      let tLeftMeta := splitLeftMeta h lm first init
      let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf cLast
      let (l', r') ← bPlusSplitMetaAux t k (h - 1) (leftmostLeaf cLast) childRm cLast
      let resL ← bPlusJoinMetaM t tLeftMeta l'
      let resR ← bPlusJoinMetaM t r' tRightMeta
      pure (resL, resR)
termination_by tr => tr.height
decreasing_by
  · have h := height_succ_le_of_mem_children (tr := BPlusTree.node first rest) List.mem_cons_self
    omega
  · have hmem_take := List.getLast_mem hnil
    have hmem_rest := (List.takeWhile_prefix _).sublist.mem hmem_take
    have h := height_succ_le_of_mem_children (tr := BPlusTree.node first rest)
      (c := (leftBr.getLast hnil).2)
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Branch.child) hmem_rest))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h

/-- **Algorithm 4 with incremental `MetaBPlusTree` root metadata (`main.tex:737-740, 816-833`)**:
reads `M.leftmost` to fast-path empty trees, propagates `M.cachedHeight`, `M.leftmost`, and
`M.rightmost` along the split path via `bPlusSplitMetaAux`, and joins the partial trees using
`bPlusJoinMetaM` (with zero calls to `bPlusSplitM`, `bPlusJoinM`, or `ofBPlusTree`). -/
@[expose] def bPlusSplitMetaM {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    (M : MetaBPlusTree α β) : TimeM ℕ (MetaBPlusTree α β × MetaBPlusTree α β) :=
  match M.leftmost with
  | [] => do
    TimeM.tick 3
    pure (⟨.leaf [], M.cachedHeight, [], []⟩, ⟨.leaf [], M.cachedHeight, [], []⟩)
  | _ :: _ =>
    bPlusSplitMetaAux t k M.cachedHeight M.leftmost M.rightmost M.tree

/-- Equation lemma for `bPlusSplitMetaM` on a non-empty tree (`M.leftmost = hd :: tl`). -/
theorem bPlusSplitMetaM_cons {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    {M : MetaBPlusTree α β} {hd : α × β} {tl : List (α × β)} (hlm : M.leftmost = hd :: tl) :
    bPlusSplitMetaM t k M =
      bPlusSplitMetaAux t k M.cachedHeight M.leftmost M.rightmost M.tree := by
  rw [bPlusSplitMetaM, hlm]

/-- Equation lemma for `bPlusSplitMetaAux` on a leaf node. -/
theorem bPlusSplitMetaAux_leaf {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    (h : ℕ) (lm rm entries : List (α × β)) :
    bPlusSplitMetaAux t k h lm rm (.leaf entries) = (do
      TimeM.tick 3
      let ls := entries.takeWhile fun p ↦ decide (p.1 < k)
      let rs := entries.dropWhile fun p ↦ decide (p.1 < k)
      pure (⟨.leaf ls, 1, ls, ls⟩, ⟨.leaf rs, 1, rs, rs⟩)) := by
  rw [bPlusSplitMetaAux]

/-- Equation lemma for `splitLeftMeta` on an empty left-branch prefix. -/
theorem splitLeftMeta_nil {α β : Type} (h : ℕ) (lm : List (α × β)) (first : BPlusTree α β) :
    splitLeftMeta h lm first [] = ⟨first, h - 1, lm, rightmostLeaf first⟩ := rfl

/-- When `R.cachedHeight ≤ L.cachedHeight`, `bPlusJoinMetaM` returns cached height at least
`L.cachedHeight`. -/
theorem le_cachedHeight_bPlusJoinMetaM {α β : Type} (t : ℕ)
    {L R : MetaBPlusTree α β} (hL : L.leftmost ≠ []) (hR : R.leftmost ≠ [])
    (hle : R.cachedHeight ≤ L.cachedHeight) :
    L.cachedHeight ≤ (bPlusJoinMetaM t L R).ret.cachedHeight := by
  cases hLl : L.leftmost with
  | nil => exact absurd hLl hL
  | cons hdL tlL =>
    cases hRl : R.leftmost with
    | nil => exact absurd hRl hR
    | cons hdR tlR =>
      rw [bPlusJoinMetaM, hLl, hRl]
      dsimp only
      rw [TimeM.ret_bind, ite_eq_left hle, TimeM.ret_bind]
      cases (joinRightAux t hdR.1 (L.cachedHeight - R.cachedHeight) L.tree R.tree).ret with
      | tree tr => simp [finishJoinMeta]
      | split a s b =>
        simp only [finishJoinMeta, TimeM.ret_bind, TimeM.ret_pure]
        exact Nat.le_succ _

private theorem height_node_eq_succ_of_forall {α β : Type} (first : BPlusTree α β)
    (br : List (Branch α β)) (h : ℕ) (hf : first.height = h)
    (hbr : ∀ e ∈ br, e.2.height ≤ h) :
    (BPlusTree.node first br).height = h + 1 := by
  have hrest : heightRest br ≤ h + 1 := by
    induction br with
    | nil => rw [heightRest_nil]; exact Nat.zero_le _
    | cons e es ih =>
      rcases e with ⟨s, c⟩
      rw [heightRest_cons]
      have hmem := hbr (s, c) List.mem_cons_self
      exact max_le (by dsimp only at hmem; omega)
        (ih fun x hx ↦ hbr x (List.mem_cons_of_mem _ hx))
  rw [height_node, hf]
  omega

private theorem rightmostLeaf_node_append {α β : Type} (first : BPlusTree α β)
    (xs : List (Branch α β)) {s : α} {c : BPlusTree α β} (ys : List (Branch α β)) :
    rightmostLeaf (.node first (xs ++ (s, c) :: ys)) = rightmostLeaf (.node c ys) := by
  induction xs generalizing first with
  | nil =>
    rw [List.nil_append]
    exact rightmostLeaf_toTree_node_cons first c s ys
  | cons e es ih =>
    rcases e with ⟨s', c'⟩
    simp only [List.cons_append, rightmostLeaf]
    exact ih c'

private theorem bPlusSplitMetaAux_node_nil {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    (h : ℕ) (lm rm : List (α × β)) (first : BPlusTree α β) (rest : List (Branch α β))
    (hnil : (rest.takeWhile fun e ↦ decide (e.1 < k)) = []) :
    bPlusSplitMetaAux t k h lm rm (.node first rest) = (do
      TimeM.tick 3
      let rightBr := rest.dropWhile fun e ↦ decide (e.1 < k)
      let tRightMeta := splitRightMeta h rm rightBr
      let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf first
      let (l', r') ← bPlusSplitMetaAux t k (h - 1) lm childRm first
      let resL ← bPlusJoinMetaM t ⟨.leaf [], 1, [], []⟩ l'
      let resR ← bPlusJoinMetaM t r' tRightMeta
      pure (resL, resR)) := by
  rw [bPlusSplitMetaAux]
  dsimp only
  split_ifs with h_eq
  · rfl
  · exact absurd hnil h_eq

/-- Equation lemma for `bPlusSplitMetaAux` on an interior node with non-empty left branches. -/
theorem bPlusSplitMetaAux_node_cons {α β : Type} [LinearOrder α] (t : ℕ) (k : α)
    (h : ℕ) (lm rm : List (α × β)) (first : BPlusTree α β) (rest : List (Branch α β))
    (hne : (rest.takeWhile fun e ↦ decide (e.1 < k)) ≠ []) :
    bPlusSplitMetaAux t k h lm rm (.node first rest) = (do
      TimeM.tick 3
      let leftBr := rest.takeWhile fun e ↦ decide (e.1 < k)
      let rightBr := rest.dropWhile fun e ↦ decide (e.1 < k)
      let tRightMeta := splitRightMeta h rm rightBr
      let init := leftBr.dropLast
      let cLast := (leftBr.getLast hne).2
      let tLeftMeta := splitLeftMeta h lm first init
      let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf cLast
      let (l', r') ← bPlusSplitMetaAux t k (h - 1) (leftmostLeaf cLast) childRm cLast
      let resL ← bPlusJoinMetaM t tLeftMeta l'
      let resR ← bPlusJoinMetaM t r' tRightMeta
      pure (resL, resR)) := by
  rw [bPlusSplitMetaAux]
  dsimp only
  split_ifs with h_eq
  · exact absurd h_eq hne
  · rfl

private theorem splitRightMeta_tree {α β : Type} (h : ℕ) (rm : List (α × β))
    (br : List (Branch α β)) : (splitRightMeta h rm br).tree = mkCollapsedNode br := by
  cases br with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

private theorem bPlusSplitMetaAux_eq {α β : Type} [LinearOrder α] {t : ℕ} (k : α) :
    ∀ (H : ℕ) (tr : BPlusTree α β), tr.height = H → IsWF t tr →
      ∀ (h : ℕ) (lm rm : List (α × β)),
        h = tr.height → lm = leftmostLeaf tr → rm = rightmostLeaf tr →
        let outM := bPlusSplitMetaAux t k h lm rm tr
        let out := bPlusSplitM t k tr
        outM.ret.1.tree = out.ret.1 ∧ outM.ret.2.tree = out.ret.2 ∧
        outM.time = out.time ∧
        outM.ret.1.Valid ∧ outM.ret.2.Valid ∧
        IsWF t outM.ret.1.tree ∧ IsWF t outM.ret.2.tree := by
  intro H
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro tr hH hwf h lm rm hh hlm hrm
    cases tr with
    | leaf entries =>
      have hcorr := bPlusSplitM_correct k hwf
      rw [bPlusSplitMetaAux, bPlusSplitM_leaf, splitLeaf_eq]
      rw [bPlusSplitM_leaf, splitLeaf_eq] at hcorr
      dsimp only at hcorr ⊢
      rw [TimeM.ret_bind, TimeM.ret_pure] at hcorr
      rw [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, (rightmostLeaf_leaf _).symm⟩,
        ⟨rfl, rfl, (rightmostLeaf_leaf _).symm⟩, hcorr.1, hcorr.2.1⟩
    | node first rest =>
      set leftBr := rest.takeWhile fun e ↦ decide (e.1 < k) with hleftDef
      set rightBr := rest.dropWhile fun e ↦ decide (e.1 < k) with hrightDef
      have hsplit_br : leftBr ++ rightBr = rest := List.takeWhile_append_dropWhile
      have hleft_sub : leftBr.Sublist rest := hsplit_br ▸ List.sublist_append_left leftBr rightBr
      have hright_sub : rightBr.Sublist rest := hsplit_br ▸ List.sublist_append_right leftBr rightBr
      have hH_node : (BPlusTree.node first rest).height = first.height + 1 :=
        hwf.balanced.height_node
      have hhChild : h - 1 = first.height := by rw [hh, hH_node]; omega
      have hsp := splitNonLeaf_spec k hwf
      dsimp only at hsp
      obtain ⟨htL_wf, htC_wf, htR_wf, htoList_sp, _, _, _, _⟩ := hsp
      let tRightMeta := splitRightMeta h rm rightBr
      have htRv : tRightMeta.Valid := by
        cases hrb : rightBr with
        | nil =>
          dsimp only [tRightMeta]
          rw [hrb]
          exact ⟨rfl, rfl, (rightmostLeaf_leaf []).symm⟩
        | cons e₀ es₀ =>
          rcases e₀ with ⟨s₀, c₀⟩
          have hc₀_mem : (s₀, c₀) ∈ rest := hright_sub.mem (hrb ▸ List.mem_cons_self)
          have hc₀_h : c₀.height = first.height := hwf.balanced.height_of_mem_rest hc₀_mem
          have hrm_eq : rm = rightmostLeaf (.node c₀ es₀) := by
            rw [hrm, ← hsplit_br, hrb]
            exact rightmostLeaf_node_append first leftBr es₀
          cases es₀ with
          | nil =>
            dsimp only [tRightMeta]
            rw [hrb]
            exact ⟨by dsimp [splitRightMeta]; omega, rfl, by
              dsimp [splitRightMeta]; rw [hrm_eq, rightmostLeaf_node_nil]⟩
          | cons e₁ es₁ =>
            have hnode_h : (BPlusTree.node c₀ (e₁ :: es₁)).height = h := by
              have hb : ∀ e ∈ e₁ :: es₁, e.2.height ≤ c₀.height := fun e he ↦ by
                have hmem : e ∈ rest :=
                  hright_sub.mem (hrb ▸ List.mem_cons_of_mem _ he)
                exact (hwf.balanced.height_of_mem_rest hmem).trans hc₀_h.symm |>.le
              rw [height_node_eq_succ_of_forall c₀ (e₁ :: es₁) c₀.height rfl hb, hc₀_h,
                hh, hH_node]
            dsimp only [tRightMeta]
            rw [hrb]
            exact ⟨hnode_h.symm, rfl, hrm_eq⟩
      have htR_eq : tRightMeta.tree = mkCollapsedNode rightBr := splitRightMeta_tree h rm rightBr
      by_cases hnil : leftBr = []
      · have hrev : leftBr.reverse = [] := by rw [hnil]; rfl
        have hsp_eq : splitNonLeaf k first rest = (.leaf [], first, tRightMeta.tree) := by
          rw [htR_eq, splitNonLeaf_eq]
          dsimp only
          rw [← hleftDef, ← hrightDef, hrev]
        have hch_lt : first.height < H := by rw [← hH, hH_node]; omega
        let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf first
        have hcrm : childRm = rightmostLeaf first := by
          dsimp only [childRm]
          cases hrb : rightBr with
          | nil =>
            have hrnil : rest = [] := by rw [← hsplit_br, hnil, hrb]; rfl
            rw [hrm, hrnil, rightmostLeaf_node_nil]
          | cons _ _ => rfl
        let recOut := bPlusSplitMetaAux t k (h - 1) lm childRm first
        have hrec := ih first.height hch_lt first rfl (by rw [hsp_eq] at htC_wf; exact htC_wf)
          (h - 1) lm childRm hhChild (by rw [hlm]; rfl) hcrm
        dsimp only at hrec
        obtain ⟨hl'_eq, hr'_eq, htrec, hl'v, hr'v, hl'_wf, hr'_wf⟩ := hrec
        let tLeftMeta : MetaBPlusTree α β := ⟨.leaf [], 1, [], []⟩
        have hord_rec := bPlusSplitM_correct k (by rw [hsp_eq] at htC_wf; exact htC_wf)
        rw [hsp_eq] at htoList_sp htL_wf htR_wf
        have hcat_rec : recOut.ret.1.tree.toList ++ recOut.ret.2.tree.toList = first.toList := by
          rw [hl'_eq, hr'_eq]; exact hord_rec.2.2.1
        have hsort_all :
            (tLeftMeta.tree.toList ++ (recOut.ret.1.tree.toList ++ recOut.ret.2.tree.toList) ++
              tRightMeta.tree.toList).IsSortedAssoc := by
          rw [hcat_rec, htoList_sp]
          exact hwf.sorted
        have hordL : ∀ p ∈ tLeftMeta.tree.toList, ∀ q ∈ recOut.ret.1.tree.toList, p.1 < q.1 :=
          fun _ hp ↦ by simp [tLeftMeta] at hp
        have hordR : ∀ p ∈ recOut.ret.2.tree.toList, ∀ q ∈ tRightMeta.tree.toList, p.1 < q.1 := by
          have h2 := (List.isSortedAssoc_append_iff.1 hsort_all).2.2
          exact fun p hp q hq ↦ h2 p (List.mem_append_right _ (List.mem_append_right _ hp)) q hq
        have hjL := bPlusJoinMetaM_eq_bPlusJoinM
          ⟨rfl, rfl, (rightmostLeaf_leaf []).symm⟩ hl'v htL_wf hl'_wf hordL
        have hjR := bPlusJoinMetaM_eq_bPlusJoinM hr'v htRv hr'_wf htR_wf hordR
        have hmeta_rw := bPlusSplitMetaAux_node_nil t k h lm rm first rest (hleftDef ▸ hnil)
        have hsp_rw : bPlusSplitM t k (.node first rest) = (do
            TimeM.tick 3
            let (l', r') ← bPlusSplitM t k first
            let resL ← bPlusJoinM t (.leaf []) l'
            let resR ← bPlusJoinM t r' tRightMeta.tree
            pure (resL, resR)) := by
          rw [bPlusSplitM_node, hsp_eq]
        rw [hmeta_rw, hsp_rw]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
        refine ⟨?_, ?_, ?_, hjL.2.2.1, hjR.2.2.1, hjL.2.2.2, hjR.2.2.2⟩
        · exact hjL.1.trans (by rw [hl'_eq])
        · exact hjR.1.trans (by rw [hr'_eq])
        · change (TimeM.tick 3).time +
              (recOut.time + ((bPlusJoinMetaM t tLeftMeta recOut.ret.1).time +
                (bPlusJoinMetaM t recOut.ret.2 tRightMeta).time)) = _
          rw [hjL.2.1, hjR.2.1, hl'_eq, hr'_eq, htrec]
      · cases hrev : leftBr.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.1 hrev) hnil
        | cons eLast revInit =>
          rcases eLast with ⟨sLast, cLast⟩
          have hleft_eq : leftBr = revInit.reverse ++ [(sLast, cLast)] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hdrop : leftBr.dropLast = revInit.reverse := by
            rw [hleft_eq]; simp
          have hlast_eq : leftBr.getLast hnil = (sLast, cLast) := by
            rw [List.getLast_eq_iff_getLast?_eq_some, hleft_eq]
            simp
          have hcLast_mem : (sLast, cLast) ∈ rest :=
            hleft_sub.mem (by rw [hleft_eq]; simp)
          have hcLast_h : cLast.height = first.height :=
            hwf.balanced.height_of_mem_rest hcLast_mem
          let tLeftMeta := splitLeftMeta h lm first revInit.reverse
          have htL_eq : tLeftMeta.tree = match revInit.reverse with
              | [] => first | _ :: _ => .node first revInit.reverse := by
            dsimp only [tLeftMeta]
            cases revInit.reverse <;> rfl
          have hsp_eq : splitNonLeaf k first rest = (tLeftMeta.tree, cLast, tRightMeta.tree) := by
            rw [htR_eq, htL_eq, splitNonLeaf_eq]
            dsimp only
            rw [← hleftDef, ← hrightDef, hrev]
            dsimp only
            rfl
          have htLv : tLeftMeta.Valid := by
            cases hinit : revInit.reverse with
            | nil =>
              dsimp only [tLeftMeta]
              rw [hinit]
              exact ⟨hhChild, by rw [hlm]; rfl, rfl⟩
            | cons e₀ es₀ =>
              have hb : ∀ e ∈ e₀ :: es₀, e.2.height ≤ first.height := fun e he ↦ by
                have hmem_l : e ∈ leftBr := by
                  rw [hleft_eq, hinit]; exact List.mem_append_left _ he
                exact (hwf.balanced.height_of_mem_rest (hleft_sub.mem hmem_l)).le
              have hnh : (BPlusTree.node first (e₀ :: es₀)).height = h := by
                rw [height_node_eq_succ_of_forall first (e₀ :: es₀) first.height rfl hb,
                  hh, hH_node]
              dsimp only [tLeftMeta]
              rw [hinit]
              exact ⟨hnh.symm, by rw [hlm]; rfl, rfl⟩
          have hch_lt : cLast.height < H := by rw [← hH, hH_node, hcLast_h]; omega
          let childRm := match rightBr with | [] => rm | _ :: _ => rightmostLeaf cLast
          have hcrm : childRm = rightmostLeaf cLast := by
            dsimp only [childRm]
            cases hrb : rightBr with
            | nil =>
              have hr_eq : rest = revInit.reverse ++ [(sLast, cLast)] := by
                rw [← hsplit_br, hleft_eq, hrb, List.append_nil]
              rw [hrm, hr_eq, rightmostLeaf_node_append, rightmostLeaf_node_nil]
            | cons _ _ => rfl
          let recOut := bPlusSplitMetaAux t k (h - 1) (leftmostLeaf cLast) childRm cLast
          have hrec := ih cLast.height hch_lt cLast rfl
            (by rw [hsp_eq] at htC_wf; exact htC_wf)
            (h - 1) (leftmostLeaf cLast) childRm (by omega) rfl hcrm
          dsimp only at hrec
          obtain ⟨hl'_eq, hr'_eq, htrec, hl'v, hr'v, hl'_wf, hr'_wf⟩ := hrec
          have hord_rec := bPlusSplitM_correct k (by rw [hsp_eq] at htC_wf; exact htC_wf)
          rw [hsp_eq] at htoList_sp htL_wf htR_wf
          have hcat_rec : recOut.ret.1.tree.toList ++ recOut.ret.2.tree.toList = cLast.toList := by
            rw [hl'_eq, hr'_eq]; exact hord_rec.2.2.1
          have hsort_all :
              (tLeftMeta.tree.toList ++ (recOut.ret.1.tree.toList ++ recOut.ret.2.tree.toList) ++
                tRightMeta.tree.toList).IsSortedAssoc := by
            rw [hcat_rec, htoList_sp]
            exact hwf.sorted
          have hordL : ∀ p ∈ tLeftMeta.tree.toList, ∀ q ∈ recOut.ret.1.tree.toList, p.1 < q.1 := by
            have h1 := (List.isSortedAssoc_append_iff.1 hsort_all).1
            have h2 := (List.isSortedAssoc_append_iff.1 h1).2.2
            exact fun p hp q hq ↦ h2 p hp q (List.mem_append_left _ hq)
          have hordR : ∀ p ∈ recOut.ret.2.tree.toList, ∀ q ∈ tRightMeta.tree.toList, p.1 < q.1 := by
            have h2 := (List.isSortedAssoc_append_iff.1 hsort_all).2.2
            exact fun p hp q hq ↦ h2 p (List.mem_append_right _ (List.mem_append_right _ hp)) q hq
          have hjL := bPlusJoinMetaM_eq_bPlusJoinM htLv hl'v htL_wf hl'_wf hordL
          have hjR := bPlusJoinMetaM_eq_bPlusJoinM hr'v htRv hr'_wf htR_wf hordR
          have hdrop' : (rest.takeWhile fun e ↦ decide (e.1 < k)).dropLast = revInit.reverse := by
            rw [← hleftDef, hdrop]
          have hlast' : ((rest.takeWhile fun e ↦ decide (e.1 < k)).getLast
              (hleftDef ▸ hnil)).2 = cLast := by
            simp only [← hleftDef, hlast_eq]
          have hmeta_rw := bPlusSplitMetaAux_node_cons t k h lm rm first rest (hleftDef ▸ hnil)
          dsimp only at hmeta_rw
          rw [hdrop', hlast', ← hrightDef] at hmeta_rw
          have hsp_rw : bPlusSplitM t k (.node first rest) = (do
              TimeM.tick 3
              let (l', r') ← bPlusSplitM t k cLast
              let resL ← bPlusJoinM t tLeftMeta.tree l'
              let resR ← bPlusJoinM t r' tRightMeta.tree
              pure (resL, resR)) := by
            rw [bPlusSplitM_node, hsp_eq]
          rw [hmeta_rw, hsp_rw]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
          refine ⟨?_, ?_, ?_, hjL.2.2.1, hjR.2.2.1, hjL.2.2.2, hjR.2.2.2⟩
          · exact hjL.1.trans (by rw [hl'_eq])
          · exact hjR.1.trans (by rw [hr'_eq])
          · change (TimeM.tick 3).time +
                (recOut.time + ((bPlusJoinMetaM t tLeftMeta recOut.ret.1).time +
                  (bPlusJoinMetaM t recOut.ret.2 tRightMeta).time)) = _
            rw [hjL.2.1, hjR.2.1, hl'_eq, hr'_eq, htrec]

/-- Underlying-tree equivalence, `TimeM` cost equality with `bPlusSplitM`, and `Valid`/`IsWF`
output preservation for `bPlusSplitMetaM`. -/
theorem bPlusSplitMetaM_eq_bPlusSplitM {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {M : MetaBPlusTree α β} (hMv : M.Valid) (hwf : IsWF t M.tree) :
    let outM := bPlusSplitMetaM t k M
    let out := bPlusSplitM t k M.tree
    outM.ret.1.tree = out.ret.1 ∧ outM.ret.2.tree = out.ret.2 ∧
    outM.time = out.time ∧
    outM.ret.1.Valid ∧ outM.ret.2.Valid ∧
    IsWF t outM.ret.1.tree ∧ IsWF t outM.ret.2.tree := by
  rcases hMv with ⟨hMh, hMl, hMr⟩
  by_cases hnil : M.tree = .leaf []
  · have hlm : M.leftmost = [] := by rw [hMl, hnil]; rfl
    have hh : M.cachedHeight = 1 := by rw [hMh, hnil]; rfl
    have hsp_eq : bPlusSplitM t k M.tree =
        (TimeM.tick 3 >>= fun _ ↦ pure (.leaf [], .leaf [])) := by
      rw [hnil, bPlusSplitM_leaf, splitLeaf_nil]
    have hmeta_eq : bPlusSplitMetaM t k M =
        (TimeM.tick 3 >>= fun _ ↦
          pure (⟨.leaf [], M.cachedHeight, [], []⟩, ⟨.leaf [], M.cachedHeight, [], []⟩)) := by
      simp [bPlusSplitMetaM, hlm]
    have hcorr := bPlusSplitM_correct k hwf
    rw [hsp_eq] at hcorr
    rw [TimeM.ret_bind, TimeM.ret_pure] at hcorr
    rw [hmeta_eq, hsp_eq]
    dsimp only
    rw [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    refine ⟨rfl, rfl, rfl, ⟨hh, rfl, (rightmostLeaf_leaf []).symm⟩,
      ⟨hh, rfl, (rightmostLeaf_leaf []).symm⟩, hcorr.1, hcorr.2.1⟩
  · have hlm_ne : M.leftmost ≠ [] := hMl ▸ leftmostLeaf_ne_nil_of_isWF_ne_nil hwf hnil
    cases hlm_eq : M.leftmost with
    | nil => exact absurd hlm_eq hlm_ne
    | cons hd tl =>
      have hmeta_eq : bPlusSplitMetaM t k M =
          bPlusSplitMetaAux t k M.cachedHeight M.leftmost M.rightmost M.tree := by
        simp [bPlusSplitMetaM, hlm_eq]
      rw [hmeta_eq]
      exact bPlusSplitMetaAux_eq k M.tree.height M.tree rfl hwf
        M.cachedHeight M.leftmost M.rightmost hMh (hMl ▸ hlm_eq ▸ rfl) hMr

/-- **Leaf-chain partition and link preservation for `bPlusSplitMetaM` (`main.tex:808-810,
824-827`)**: splitting `M` around key `k` partitions `M.tree.leaves.flatten` into `< k` and
`≥ k` entries, preserves all leaf nodes and internal `nextLeafAt` sibling links outside at most
`5` boundary leaves (`pref ++ midTr ++ suf`), and sets `next_leaf(rightmost_leaf(T_left)) = nil`
(`nextLeafAt A (A.leaves.length - 1) = none`). -/
theorem leaves_bPlusSplitMetaM {α β : Type} [LinearOrder α] {t : ℕ} (k : α)
    {M : MetaBPlusTree α β} (hMv : M.Valid) (hwf : IsWF t M.tree) :
    let A := (bPlusSplitMetaM t k M).ret.1.tree
    let B := (bPlusSplitMetaM t k M).ret.2.tree
    A.leaves.flatten ++ B.leaves.flatten = M.tree.leaves.flatten ∧
    (∀ p ∈ A.leaves.flatten, p.1 < k) ∧
    (∀ p ∈ B.leaves.flatten, k ≤ p.1) ∧
    ∃ (pref midTr suf midA midB : List (List (α × β))),
      M.tree.leaves = pref ++ midTr ++ suf ∧
      A.leaves = pref ++ midA ∧
      B.leaves = midB ++ suf ∧
      midTr.length ≤ 5 ∧
      midA.length ≤ 2 ∧
      midB.length ≤ 2 ∧
      (∀ i, i + 1 < pref.length → nextLeafAt A i = nextLeafAt M.tree i) ∧
      (∀ j, j + 1 < suf.length →
        nextLeafAt B (midB.length + j) =
          nextLeafAt M.tree (pref.length + midTr.length + j)) ∧
      nextLeafAt A (A.leaves.length - 1) = none := by
  have heq := bPlusSplitMetaM_eq_bPlusSplitM k hMv hwf
  obtain ⟨hflat, hlt, hge, pref, midTr, suf, midA, midB, htr, hA, hB, hmT, hmA, hmB⟩ :=
    leaves_bPlusSplitM k hwf
  rw [← heq.1] at hflat hlt hA
  rw [← heq.2.1] at hflat hge hB
  refine ⟨hflat, hlt, hge, pref, midTr, suf, midA, midB, htr, hA, hB, hmT, hmA, hmB, ?_, ?_, ?_⟩
  · intro i hi
    unfold nextLeafAt
    rw [hA, htr, List.append_assoc]
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · intro j hj
    unfold nextLeafAt
    rw [hB, htr]
    have hL1 : midB.length ≤ midB.length + j + 1 := by omega
    have hL2 : pref.length ≤ pref.length + midTr.length + j + 1 := by omega
    rw [List.getElem?_append_right hL1]
    rw [List.append_assoc, List.getElem?_append_right hL2]
    have hidx1 : midB.length + j + 1 - midB.length = j + 1 := by omega
    have hidx2 : pref.length + midTr.length + j + 1 - pref.length = midTr.length + (j + 1) := by
      omega
    rw [hidx1, hidx2, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · unfold nextLeafAt
    have hlen_pos : 0 < (bPlusSplitMetaM t k M).ret.1.tree.leaves.length :=
      List.length_pos_of_ne_nil (leaves_ne_nil _)
    have hge_len : (bPlusSplitMetaM t k M).ret.1.tree.leaves.length ≤
        ((bPlusSplitMetaM t k M).ret.1.tree.leaves.length - 1) + 1 := by omega
    exact List.getElem?_eq_none hge_len

/-! ### Explicit Disk-Page `next_leaf` Pointer Store Layer (`main.tex:735, 776, 824-826`) -/

/-- Disk-resident B+-tree leaf page storing an entry array and an explicit `next_leaf` pointer
(`main.tex:735, 776, 824-826`). -/
@[ext]
structure LeafNode (α β : Type) where
  /-- Sorted key-value entries stored in this leaf page. -/
  entries : List (α × β)
  /-- Optional disk-page ID of the next sibling leaf (`none` = `nil`). -/
  nextLeaf : Option ℕ
  deriving DecidableEq

/-- Disk array of leaf pages addressed by `ℕ` page IDs. -/
abbrev LeafStore (α β : Type) := Array (LeafNode α β)

/-- Read one leaf page in `1` disk-page access (`TimeM.tick 1`). -/
@[expose] def readLeafM {α β : Type} (store : LeafStore α β) (pid : ℕ) :
    TimeM ℕ (Option (LeafNode α β)) :=
  TimeM.tick 1 >>= fun _ ↦ pure store[pid]?

/-- Write one leaf page in `1` disk-page access (`TimeM.tick 1`). -/
@[expose] def writeLeafM {α β : Type} (store : LeafStore α β) (pid : ℕ)
    (node : LeafNode α β) : TimeM ℕ (LeafStore α β) :=
  TimeM.tick 1 >>= fun _ ↦ pure (store.setIfInBounds pid node)

/-- Follow explicit `nextLeaf` sibling pointers through `store` for at most `fuel` steps. -/
@[expose] def followLeafChain {α β : Type} (store : LeafStore α β) :
    Option ℕ → ℕ → List (List (α × β))
  | _, 0 => []
  | none, _ + 1 => []
  | some pid, fuel + 1 =>
    match store[pid]? with
    | none => []
    | some nd => nd.entries :: followLeafChain store nd.nextLeaf fuel

/-- Invariant asserting that distinct disk-page IDs `pids` realize the leaf sequence `lvs` in
`store` with consecutive `nextLeaf` pointers `pids[i + 1]?`. -/
@[expose] def LeafChainRep {α β : Type} (store : LeafStore α β) (pids : List ℕ)
    (lvs : List (List (α × β))) : Prop :=
  pids.Nodup ∧
  pids.length = lvs.length ∧
  ∀ (i : ℕ) (h1 : i < pids.length) (h2 : i < lvs.length),
    store[pids[i]]? = some ⟨lvs[i], pids[i + 1]?⟩

/-- Following `nextLeaf` pointers from `pids.head?` recovers the full leaf sequence `lvs`. -/
theorem followLeafChain_eq_of_rep {α β : Type} (store : LeafStore α β) :
    ∀ {pids : List ℕ} {lvs : List (List (α × β))}, LeafChainRep store pids lvs →
      followLeafChain store pids.head? pids.length = lvs := by
  intro pids
  induction pids with
  | nil =>
    rintro lvs ⟨_, hlen, _⟩
    cases lvs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons pid rest ih =>
    rintro lvs ⟨hnodup, hlen, hget⟩
    cases lvs with
    | nil => simp at hlen
    | cons hd tl =>
      have h0 : store[pid]? = some ⟨hd, rest.head?⟩ := by
        have hg := hget 0 (by simp) (by simp)
        simpa [List.head?_eq_getElem?] using hg
      have ih_rep : LeafChainRep store rest tl := by
        refine ⟨(List.nodup_cons.1 hnodup).2, by simpa using hlen, fun i h1 h2 ↦ ?_⟩
        exact hget (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [List.head?_cons, List.length_cons, followLeafChain, h0]
      exact congrArg (hd :: ·) (ih ih_rep)

/-- **Algorithm 3 line 11 (`main.tex:776`)**: update the `nextLeaf` pointer of
`rightmost_leaf(T_left)` to point to `leftmost_leaf(T_right)` in `2` page accesses (read +
write), leaving all other leaf pages untouched. -/
@[expose] def linkJoinLeafStoreM {α β : Type} (store : LeafStore α β)
    (rightmostLeftPid leftmostRightPid : ℕ) : TimeM ℕ (LeafStore α β) := do
  match ← readLeafM store rightmostLeftPid with
  | none => pure store
  | some nd => writeLeafM store rightmostLeftPid { nd with nextLeaf := some leftmostRightPid }

/-- Equation lemma for `(linkJoinLeafStoreM store pid nextPid).ret` when `store[pid]? = some nd`. -/
theorem linkJoinLeafStoreM_ret_of_some {α β : Type} (store : LeafStore α β)
    {pid nextPid : ℕ} {nd : LeafNode α β} (h : store[pid]? = some nd) :
    (linkJoinLeafStoreM store pid nextPid).ret =
      store.setIfInBounds pid { nd with nextLeaf := some nextPid } := by
  simp [linkJoinLeafStoreM, readLeafM, writeLeafM, h]

/-- **Explicit `next_leaf` pointer correctness for Algorithm 3 (`main.tex:776`)**:
`linkJoinLeafStoreM` updates only the rightmost leaf page of `l` (preserving every earlier leaf
page of `l` and every leaf page of `r` unchanged) in `2` page accesses, producing an explicit
`LeafChainRep` for `(bPlusJoinM t l r).ret.leaves` whose `followLeafChain` yields the exact
concatenated leaf sequence. -/
theorem linkJoinLeafStoreM_correct {α β : Type} [LinearOrder α] {t : ℕ}
    {store : LeafStore α β} {l r : BPlusTree α β} {lPids rPids : List ℕ}
    (hl : IsWF t l) (hr : IsWF t r) (hl2 : 2 ≤ l.height) (hr2 : 2 ≤ r.height)
    (hrepL : LeafChainRep store lPids l.leaves) (hrepR : LeafChainRep store rPids r.leaves)
    (hdisj : ∀ p ∈ lPids, ∀ q ∈ rPids, p ≠ q) :
    have hneL : lPids ≠ [] := fun h ↦ leaves_ne_nil l
      (by have := hrepL.2.1; rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm)
    have hneR : rPids ≠ [] := fun h ↦ leaves_ne_nil r
      (by have := hrepR.2.1; rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm)
    let out := linkJoinLeafStoreM store (lPids.getLast hneL) (rPids.head hneR)
    out.time = 2 ∧
    (∀ pid ≠ lPids.getLast hneL, out.ret[pid]? = store[pid]?) ∧
    LeafChainRep out.ret (lPids ++ rPids) (bPlusJoinM t l r).ret.leaves ∧
    followLeafChain out.ret lPids.head? (lPids.length + rPids.length) =
      (bPlusJoinM t l r).ret.leaves := by
  have hneL : lPids ≠ [] := fun h ↦ leaves_ne_nil l
    (by have := hrepL.2.1; rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm)
  have hneR : rPids ≠ [] := fun h ↦ leaves_ne_nil r
    (by have := hrepR.2.1; rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm)
  have hlenL_eq : lPids.length = l.leaves.length := hrepL.2.1
  have hlenR_eq : rPids.length = r.leaves.length := hrepR.2.1
  have hlenL_pos : 0 < lPids.length := List.length_pos_of_ne_nil hneL
  have hlenR_pos : 0 < rPids.length := List.length_pos_of_ne_nil hneR
  set lastPid := lPids.getLast hneL
  set headPid := rPids.head hneR
  have hlast_idx : lastPid = lPids[lPids.length - 1]'(by omega) := List.getLast_eq_getElem hneL
  have hhead_idx : headPid = rPids[0]'hlenR_pos := List.head_eq_getElem hneR
  have hlast_mem : store[lastPid]? =
      some ⟨l.leaves[lPids.length - 1]'(by omega), none⟩ := by
    have h := hrepL.2.2 (lPids.length - 1) (by omega) (by omega)
    have hnone : lPids[lPids.length - 1 + 1]? = none := List.getElem?_eq_none (by omega)
    simpa [hlast_idx, hnone] using h
  have hlast_lt : lastPid < store.size := by
    by_contra hge
    simp [Array.getElem?_eq_none (by omega : store.size ≤ lastPid)] at hlast_mem
  have hret : (linkJoinLeafStoreM store lastPid headPid).ret =
      store.setIfInBounds lastPid ⟨l.leaves[lPids.length - 1]'(by omega), some headPid⟩ := by
    simp [linkJoinLeafStoreM, readLeafM, writeLeafM, hlast_mem]
  have htime : (linkJoinLeafStoreM store lastPid headPid).time = 2 := by
    simp [linkJoinLeafStoreM, readLeafM, writeLeafM, hlast_mem]
  have hj := (leaves_bPlusJoinM_of_two_le hl hr hl2 hr2).1
  have hrep_out : LeafChainRep
      (store.setIfInBounds lastPid ⟨l.leaves[lPids.length - 1]'(by omega), some headPid⟩)
      (lPids ++ rPids) (l.leaves ++ r.leaves) := by
    refine ⟨List.nodup_append.2 ⟨hrepL.1, hrepR.1, hdisj⟩, by simp [hlenL_eq, hlenR_eq], ?_⟩
    intro i h1 h2
    simp only [List.length_append] at h1 h2
    by_cases hiL : i < lPids.length
    · rw [List.getElem_append_left hiL]
      by_cases hilast : i = lPids.length - 1
      · subst hilast
        have hidx : lPids.length - 1 + 1 = lPids.length := Nat.sub_add_cancel hlenL_pos
        rw [List.getElem?_append_right (by omega), hidx, Nat.sub_self,
          List.getElem?_eq_getElem hlenR_pos, ← hhead_idx, ← hlast_idx,
          Array.getElem?_setIfInBounds_self, List.getElem_append_left (by omega)]
        simp [hlast_lt]
      · have hne : lastPid ≠ lPids[i] := by
          rw [hlast_idx]
          intro heq
          have hinj : (⟨lPids.length - 1, by omega⟩ : Fin lPids.length) = ⟨i, hiL⟩ :=
            (List.nodup_iff_injective_getElem.1 hrepL.1) heq
          exact hilast (congrArg Fin.val hinj).symm
        rw [Array.getElem?_setIfInBounds_ne hne,
          List.getElem?_append_left (by omega), List.getElem_append_left (by omega)]
        exact hrepL.2.2 i hiL (by omega)
    · have hiL' : lPids.length ≤ i := Nat.le_of_not_lt hiL
      have hiR_lt : i - lPids.length < rPids.length := by omega
      rw [List.getElem_append_right hiL']
      have hne : lastPid ≠ rPids[i - lPids.length]'hiR_lt := fun heq ↦
        hdisj lastPid (List.getLast_mem hneL) rPids[i - lPids.length]
          (List.getElem_mem hiR_lt) heq
      rw [Array.getElem?_setIfInBounds_ne hne, List.getElem?_append_right (by omega),
        List.getElem_append_right (by omega)]
      have hR := hrepR.2.2 (i - lPids.length) hiR_lt (by omega)
      have hidx1 : i - l.leaves.length = i - lPids.length := by omega
      have hidx2 : i + 1 - lPids.length = i - lPids.length + 1 := by omega
      rw [hidx2]
      simp only [hidx1]
      exact hR
  have hfollow := followLeafChain_eq_of_rep _ hrep_out
  rw [List.head?_append_of_ne_nil _ hneL, List.length_append] at hfollow
  refine ⟨htime, ?_, ?_, ?_⟩
  · intro pid hne
    rw [hret, Array.getElem?_setIfInBounds_ne hne.symm]
  · rw [hret, hj]
    exact hrep_out
  · rw [hret, hj]
    exact hfollow

/-- **Algorithm 4 lines 3–5 (`main.tex:824-826`)**: read leaf page `splitPid`, partition its
entries around `k`, and write `(T_left, T_right)` boundary leaves with `nextLeaf = none` and
`nextLeaf = oldNext` to `(leftPid, rightPid)` in `3` page accesses, leaving all other leaf pages
and their `nextLeaf` pointers untouched. -/
@[expose] def splitLeafNodeM {α β : Type} [LinearOrder α] (k : α) (store : LeafStore α β)
    (splitPid leftPid rightPid : ℕ) : TimeM ℕ (LeafStore α β) := do
  match ← readLeafM store splitPid with
  | none => pure store
  | some nd =>
    let ls := nd.entries.takeWhile fun p ↦ decide (p.1 < k)
    let rs := nd.entries.dropWhile fun p ↦ decide (p.1 < k)
    let s₁ ← writeLeafM store leftPid ⟨ls, none⟩
    writeLeafM s₁ rightPid ⟨rs, nd.nextLeaf⟩

/-- **Explicit `next_leaf` pointer reuse for Algorithm 4 (`main.tex:808-810, 824-826`)**:
when `splitLeafNodeM` splits leaf page `splitPid` (`entries`, `oldNext`) into distinct valid page
slots `(leftPid, rightPid)` disjoint from unsplit prefix/suffix page IDs, it completes in `3`
page accesses, sets `nextLeaf = none` on `leftPid`, preserves `nextLeaf = oldNext` on `rightPid`,
and leaves every unsplit suffix page and its `followLeafChain` link sequence completely intact. -/
theorem splitLeafNodeM_correct {α β : Type} [LinearOrder α] (k : α)
    {store : LeafStore α β} {splitPid leftPid rightPid : ℕ}
    {entries : List (α × β)} {oldNext : Option ℕ}
    (hget : store[splitPid]? = some ⟨entries, oldNext⟩)
    (hl_lt : leftPid < store.size) (hr_lt : rightPid < store.size) (hne_lr : leftPid ≠ rightPid)
    {sufPids : List ℕ} {suf : List (List (α × β))}
    (hrepSuf : LeafChainRep store sufPids suf)
    (hsuf_head : sufPids.head? = oldNext)
    (hsuf_disj : ∀ p ∈ sufPids, p ≠ leftPid ∧ p ≠ rightPid) :
    let out := splitLeafNodeM k store splitPid leftPid rightPid
    let ls := entries.takeWhile fun p ↦ decide (p.1 < k)
    let rs := entries.dropWhile fun p ↦ decide (p.1 < k)
    out.time = 3 ∧
    out.ret[leftPid]? = some ⟨ls, none⟩ ∧
    out.ret[rightPid]? = some ⟨rs, oldNext⟩ ∧
    (∀ pid, pid ≠ leftPid → pid ≠ rightPid → out.ret[pid]? = store[pid]?) ∧
    followLeafChain out.ret oldNext sufPids.length = suf := by
  have hret : (splitLeafNodeM k store splitPid leftPid rightPid).ret =
      (store.setIfInBounds leftPid ⟨entries.takeWhile fun p ↦ decide (p.1 < k), none⟩).setIfInBounds
        rightPid ⟨entries.dropWhile fun p ↦ decide (p.1 < k), oldNext⟩ := by
    simp [splitLeafNodeM, readLeafM, writeLeafM, hget]
  have htime : (splitLeafNodeM k store splitPid leftPid rightPid).time = 3 := by
    simp [splitLeafNodeM, readLeafM, writeLeafM, hget]
  have hs₁_sz : (store.setIfInBounds leftPid
      ⟨entries.takeWhile fun p ↦ decide (p.1 < k), none⟩).size = store.size := by simp
  have hrepSuf' : LeafChainRep
      ((store.setIfInBounds leftPid
          ⟨entries.takeWhile fun p ↦ decide (p.1 < k), none⟩).setIfInBounds
        rightPid ⟨entries.dropWhile fun p ↦ decide (p.1 < k), oldNext⟩)
      sufPids suf := by
    refine ⟨hrepSuf.1, hrepSuf.2.1, fun i h1 h2 ↦ ?_⟩
    have hd := hsuf_disj sufPids[i] (List.getElem_mem h1)
    rw [Array.getElem?_setIfInBounds_ne hd.2.symm, Array.getElem?_setIfInBounds_ne hd.1.symm]
    exact hrepSuf.2.2 i h1 h2
  have hfollow := followLeafChain_eq_of_rep _ hrepSuf'
  rw [hsuf_head] at hfollow
  refine ⟨htime, ?_, ?_, ?_, ?_⟩
  · rw [hret, Array.getElem?_setIfInBounds_ne hne_lr.symm, Array.getElem?_setIfInBounds_self]
    simp [hl_lt]
  · rw [hret, Array.getElem?_setIfInBounds_self]
    simp [hs₁_sz, hr_lt]
  · intro pid hpL hpR
    rw [hret, Array.getElem?_setIfInBounds_ne hpR.symm, Array.getElem?_setIfInBounds_ne hpL.symm]
  · rw [hret]; exact hfollow

end Papers.arxiv_2306_13937


