module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy E. Ehimwenma, Junfeng Wang, Ze
   Zheng, Hongyu Zhou, "A symbolic-arithmetic for teaching double-black node removal in
   red-black trees", arXiv:2312.07566, https://arxiv.org/abs/2312.07566. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07566.Defs
public import Papers.arxiv_2312_07566.ColorAlgebra

/-!
# Symbolic-Arithmetic Double-Black Removal Algorithm (Sections 3, 4.1–4.2)

This module formalizes the BST predecessor-splicing deletion with initial double-black creation
(Section 4.1, Algorithm lines 251–263), the local symbolic transfer step
`-B(leftChild), -B(rightChild), +B(parent)` (Section 3 Fig. 2, Section 4.1, Algorithm lines
266–274), the bottom-up upward recursion and root double-black clearance (Transmission rules
(a)–(d), Algorithm lines 247–279), and proves unconditional correctness of BST deletion,
intermediate `ValidDBState` preservation, and the `height` termination bound.

## Main definitions

* `RBTree.clearRootDB`: removes `DB` at the root via `DB(root) - B = B(root)` (Eq. (2)).
* `RBTree.symbolicTransferLocal`: local symbolic step `-B` on both children and `+B` on parent.
* `RBTree.removeDBUpward`, `RBTree.removeDBSteps`: bottom-up traversal along the path to the root.
* `RBTree.doubleBlackRemoval`: full symbolic-arithmetic double-black removal (`clearRootDB ∘
  removeDBUpward`).
* `RBTree.bstDeleteRaw`, `RBTree.symbolicDelete`: BST deletion with predecessor splicing followed
  by `doubleBlackRemoval`.

## Main results

* `RBTree.bstDeleteRaw_spec`: for every valid red-black tree `t` and key `x`, `bstDeleteRaw x t`
  satisfies `ValidDBState` with the same black-height and exact key set `t.elements.erase x`.
* `RBTree.removeDBSteps_le_height`: upward symbolic transfer terminates in at most
  `t.toBinaryTree.height` steps.
* `RBTree.elements_symbolicDelete`, `RBTree.isBST_symbolicDelete`: `symbolicDelete` always
  preserves strict BST ordering and removes exactly the key `x`.
-/

public section

namespace Papers.arxiv_2312_07566

namespace RBTree

universe u

variable {α : Type u}

/-- Algorithm lines 248–250 & Transmission rule (d) (`paper.md:102, 248-250`):
if the root is `DB`, apply `DB(root) - B = B(root)` (Eq. (2)); otherwise leave unchanged. -/
@[expose] def clearRootDB (t : RBTree α) : RBTree α :=
  if t.rootColor = .doubleBlack then t.mapRootColor Color.subBlack else t

@[simp] theorem toBinaryTree_clearRootDB (t : RBTree α) :
    (clearRootDB t).toBinaryTree = t.toBinaryTree := by
  unfold clearRootDB
  split <;> simp

theorem sameShape_clearRootDB (t : RBTree α) : (clearRootDB t).sameShape t :=
  toBinaryTree_clearRootDB t

@[simp] theorem elements_clearRootDB [LinearOrder α] (t : RBTree α) :
    (clearRootDB t).elements = t.elements :=
  elements_eq_of_sameShape (sameShape_clearRootDB t)

theorem isBST_clearRootDB [LinearOrder α] {t : RBTree α} (hb : IsBST t) :
    IsBST (clearRootDB t) :=
  isBST_of_sameShape (sameShape_symm (sameShape_clearRootDB t)) hb

theorem clearRootDB_of_ne_doubleBlack {t : RBTree α} (h : t.rootColor ≠ .doubleBlack) :
    clearRootDB t = t := by
  simp [clearRootDB, h]

theorem clearRootDB_of_eq_doubleBlack {t : RBTree α} (h : t.rootColor = .doubleBlack) :
    clearRootDB t = t.mapRootColor Color.subBlack := by
  simp [clearRootDB, h]

theorem rootColor_clearRootDB_of_eq_doubleBlack {t : RBTree α} (h : t.rootColor = .doubleBlack) :
    (clearRootDB t).rootColor = .black := by
  simp [clearRootDB, h]

/-- Section 3 Fig. 2 (`paper.md:67`), Section 4.1 (`paper.md:115`), and Algorithm lines 266–274
(`paper.md:266-274`): if either child is `DB` and the parent is standard (`R` or `B`), subtract
one black (`-B`, via Eq. (2), (3), (6)) from both children and add one black (`+B`, via Eq. (1),
(4)) to the parent. -/
@[expose] def symbolicTransferLocal : RBTree α → RBTree α
  | .nil c => .nil c
  | .node p k l r =>
      if (l.rootColor = .doubleBlack ∨ r.rootColor = .doubleBlack) ∧ p ≠ .doubleBlack then
        .node p.addBlackOrKeep k (l.mapRootColor Color.subBlack) (r.mapRootColor Color.subBlack)
      else
        .node p k l r

@[simp] theorem symbolicTransferLocal_nil (c : Color) :
    symbolicTransferLocal (RBTree.nil c : RBTree α) = .nil c := rfl

theorem symbolicTransferLocal_node (p : Color) (k : α) (l r : RBTree α) :
    symbolicTransferLocal (.node p k l r) =
      if (l.rootColor = .doubleBlack ∨ r.rootColor = .doubleBlack) ∧ p ≠ .doubleBlack then
        .node p.addBlackOrKeep k (l.mapRootColor Color.subBlack) (r.mapRootColor Color.subBlack)
      else
        .node p k l r := rfl

@[simp] theorem toBinaryTree_symbolicTransferLocal (t : RBTree α) :
    (symbolicTransferLocal t).toBinaryTree = t.toBinaryTree := by
  cases t with
  | nil c => rfl
  | node p k l r =>
    simp only [symbolicTransferLocal]
    split <;> simp

theorem sameShape_symbolicTransferLocal (t : RBTree α) :
    (symbolicTransferLocal t).sameShape t :=
  toBinaryTree_symbolicTransferLocal t

/-- Bottom-up upward recursion of the symbolic-arithmetic transfer rule (Transmission rules
(a)–(d), `paper.md:99-103`, Section 4.1 `paper.md:115`, Algorithm lines 265–276). -/
@[expose] def removeDBUpward : RBTree α → RBTree α
  | .nil c => .nil c
  | .node p k l r =>
      symbolicTransferLocal (.node p k (removeDBUpward l) (removeDBUpward r))

@[simp] theorem removeDBUpward_nil (c : Color) :
    removeDBUpward (RBTree.nil c : RBTree α) = .nil c := rfl

@[simp] theorem removeDBUpward_node (p : Color) (k : α) (l r : RBTree α) :
    removeDBUpward (.node p k l r) =
      symbolicTransferLocal (.node p k (removeDBUpward l) (removeDBUpward r)) := rfl

@[simp] theorem toBinaryTree_removeDBUpward (t : RBTree α) :
    (removeDBUpward t).toBinaryTree = t.toBinaryTree := by
  induction t with
  | nil c => rfl
  | node p k l r il ir =>
    simp only [removeDBUpward_node, toBinaryTree_symbolicTransferLocal, toBinaryTree_node, il, ir]

theorem sameShape_removeDBUpward (t : RBTree α) : (removeDBUpward t).sameShape t :=
  toBinaryTree_removeDBUpward t

/-- Number of local symbolic transfer steps executed during `removeDBUpward t`. -/
@[expose] def removeDBSteps : RBTree α → ℕ
  | .nil _ => 0
  | .node p _ l r =>
      let l₁ := removeDBUpward l
      let r₁ := removeDBUpward r
      let here :=
        if (l₁.rootColor = .doubleBlack ∨ r₁.rootColor = .doubleBlack) ∧ p ≠ .doubleBlack then 1
        else 0
      removeDBSteps l + removeDBSteps r + here

/-- Full symbolic-arithmetic double-black removal algorithm (Algorithm `DoubleBlack Removal`,
`paper.md:247-279`): bottom-up upward symbolic transfer followed by root `DB` clearance. -/
@[expose] def doubleBlackRemoval (t : RBTree α) : RBTree α :=
  clearRootDB (removeDBUpward t)

theorem doubleBlackRemoval_eq_clearRootDB (t : RBTree α) :
    doubleBlackRemoval t = clearRootDB (removeDBUpward t) := rfl

@[simp] theorem toBinaryTree_doubleBlackRemoval (t : RBTree α) :
    (doubleBlackRemoval t).toBinaryTree = t.toBinaryTree := by
  simp [doubleBlackRemoval]

theorem sameShape_doubleBlackRemoval (t : RBTree α) : (doubleBlackRemoval t).sameShape t :=
  toBinaryTree_doubleBlackRemoval t

@[simp] theorem elements_doubleBlackRemoval [LinearOrder α] (t : RBTree α) :
    (doubleBlackRemoval t).elements = t.elements :=
  elements_eq_of_sameShape (sameShape_doubleBlackRemoval t)

theorem isBST_doubleBlackRemoval [LinearOrder α] {t : RBTree α} (hb : IsBST t) :
    IsBST (doubleBlackRemoval t) :=
  isBST_of_sameShape (sameShape_symm (sameShape_doubleBlackRemoval t)) hb

/-- A subtree with zero double-black nodes is fixed pointwise by `removeDBUpward` and incurs
zero transfer steps. -/
theorem removeDBUpward_of_dbCount_eq_zero {t : RBTree α} (h : t.dbCount = 0) :
    removeDBUpward t = t := by
  induction t with
  | nil c => rfl
  | node p k l r il ir =>
    simp only [dbCount_node] at h
    have hl0 : l.dbCount = 0 := by omega
    have hr0 : r.dbCount = 0 := by omega
    have hln : l.rootColor ≠ .doubleBlack :=
      Color.isStandard_iff_ne_doubleBlack.mp
        (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hl0))
    have hrn : r.rootColor ≠ .doubleBlack :=
      Color.isStandard_iff_ne_doubleBlack.mp
        (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hr0))
    simp only [removeDBUpward_node, il hl0, ir hr0, symbolicTransferLocal, hln, hrn, or_self,
      false_and, ↓reduceIte]

theorem removeDBSteps_of_dbCount_eq_zero {t : RBTree α} (h : t.dbCount = 0) :
    removeDBSteps t = 0 := by
  induction t with
  | nil c => rfl
  | node p k l r il ir =>
    simp only [dbCount_node] at h
    have hl0 : l.dbCount = 0 := by omega
    have hr0 : r.dbCount = 0 := by omega
    have hln : l.rootColor ≠ .doubleBlack :=
      Color.isStandard_iff_ne_doubleBlack.mp
        (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hl0))
    have hrn : r.rootColor ≠ .doubleBlack :=
      Color.isStandard_iff_ne_doubleBlack.mp
        (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hr0))
    simp only [removeDBSteps, removeDBUpward_of_dbCount_eq_zero hl0,
      removeDBUpward_of_dbCount_eq_zero hr0, hln, hrn, or_self, false_and, ↓reduceIte,
      il hl0, ir hr0]

/-- Termination bound (Transmission rules (c)–(d), `paper.md:102`): on any tree with at most one
`DB` node, `removeDBUpward` performs at most `t.toBinaryTree.height` local transfer steps. -/
theorem removeDBSteps_le_height {t : RBTree α} (hdb : t.dbCount ≤ 1) :
    removeDBSteps t ≤ t.toBinaryTree.height := by
  induction t with
  | nil c =>
    simp [removeDBSteps]
  | node p k l r il ir =>
    simp only [dbCount_node] at hdb
    simp only [removeDBSteps, toBinaryTree_node, BinaryTree.height]
    by_cases hl0 : l.dbCount = 0
    · have hsl : removeDBSteps l = 0 := removeDBSteps_of_dbCount_eq_zero hl0
      have ihr : removeDBSteps r ≤ r.toBinaryTree.height := ir (by omega)
      split <;> omega
    · have hr0 : r.dbCount = 0 := by omega
      have hsr : removeDBSteps r = 0 := removeDBSteps_of_dbCount_eq_zero hr0
      have ihl : removeDBSteps l ≤ l.toBinaryTree.height := il (by omega)
      split <;> omega

/-- Replacing a deleted node of color `deletedColor` by its sole remaining child `child`:
applies `B + child` (Eq. (1) or Eq. (4)) if `deletedColor = .black`, and leaves `child`
unchanged if `deletedColor = .red` (`R + B = B` when `child = blackNil`). -/
@[expose] def spliceChild (deletedColor : Color) (child : RBTree α) : RBTree α :=
  if deletedColor = .black then child.mapRootColor Color.addBlackOrKeep else child

/-- Predecessor splicing (Section 4.1, `paper.md:170, 197, 201, 209`): detach the rightmost
(largest) key of `.node c k l r`, returning `(maxKey, updatedSubtree)` with initial symbolic
color update applied at the vacated position. -/
@[expose] def deleteMaxRaw (c : Color) (k : α) (l : RBTree α) : RBTree α → α × RBTree α
  | .nil _ => (k, spliceChild c l)
  | .node rc rk rl rr =>
      let res := deleteMaxRaw rc rk rl rr
      (res.1, .node c k l res.2)

/-- BST deletion with predecessor splicing and initial symbolic color assignment
(`R + B = B` for red leaf/child, `B + B = DB` for black leaf; Section 4.1 & Algorithm lines
251–263, `paper.md:251-263`). -/
@[expose] def bstDeleteRaw [LinearOrder α] (x : α) : RBTree α → RBTree α
  | .nil c => .nil c
  | .node c k l r =>
      if x < k then .node c k (bstDeleteRaw x l) r
      else if k < x then .node c k l (bstDeleteRaw x r)
      else
        match l, r with
        | .nil _, _ => spliceChild c r
        | .node lc lk ll lr, .nil _ => spliceChild c (.node lc lk ll lr)
        | .node lc lk ll lr, .node rc rk rl rr =>
            let res := deleteMaxRaw lc lk ll lr
            .node c res.1 res.2 (.node rc rk rl rr)

/-- Complete deletion algorithm of `arXiv:2312.07566`: BST deletion with initial `R+B`/`B+B`
color assignment followed by symbolic-arithmetic `doubleBlackRemoval`. -/
@[expose] def symbolicDelete [LinearOrder α] (x : α) (t : RBTree α) : RBTree α :=
  doubleBlackRemoval (bstDeleteRaw x t)

/-! ### Auxiliary structural lemmas for `IsRBSubtree` and `spliceChild` -/

private theorem hasBlackHeight_one_node_shape [LinearOrder α] {c : Color} {k : α} {l r : RBTree α}
    (ht : IsRBSubtree (.node c k l r) 1) :
    c = .red ∧ l = .nil .black ∧ r = .nil .black := by
  obtain ⟨h', hbl, hbr, hsum⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
  obtain ⟨hlb, hrb⟩ := allLeavesBlack_node.mp ht.allLeavesBlack
  have hlpos : 1 ≤ h' :=
    hasBlackHeight_pos_of_leavesBlackOrDB hbl (leavesBlackOrDB_of_allLeavesBlack hlb)
  have hc0 : c.blackWeight = 0 := by omega
  have hcred : c = .red := by
    cases c with
    | red => rfl
    | black => simp at hc0
    | doubleBlack => simp at hc0
  have hrc := redChildrenBlack_node.mp
    ((redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr ht.noConsecutiveRed)
  obtain ⟨hlblack, hrblack⟩ := hrc.1 hcred
  have hl_nil : l = .nil .black := by
    cases l with
    | nil lc =>
      simp only [rootColor_nil] at hlblack
      rw [hlblack]
    | node lc lk ll lr =>
      simp only [rootColor_node] at hlblack
      obtain ⟨hll, hbll, _, hlsum⟩ := hasBlackHeight_node_iff.mp hbl
      have hllpos : 1 ≤ hll := hasBlackHeight_pos_of_leavesBlackOrDB hbll
        (leavesBlackOrDB_of_allLeavesBlack (allLeavesBlack_node.mp hlb).1)
      rw [hlblack, Color.blackWeight_black] at hlsum
      omega
  have hr_nil : r = .nil .black := by
    cases r with
    | nil rc =>
      simp only [rootColor_nil] at hrblack
      rw [hrblack]
    | node rc rk rl rr =>
      simp only [rootColor_node] at hrblack
      obtain ⟨hrl, hbrl, _, hrsum⟩ := hasBlackHeight_node_iff.mp hbr
      have hrlpos : 1 ≤ hrl := hasBlackHeight_pos_of_leavesBlackOrDB hbrl
        (leavesBlackOrDB_of_allLeavesBlack (allLeavesBlack_node.mp hrb).1)
      rw [hrblack, Color.blackWeight_black] at hrsum
      omega
  exact ⟨hcred, hl_nil, hr_nil⟩

private theorem spliceChild_nil_left_spec [LinearOrder α] {c c₀ : Color} {k : α} {r : RBTree α}
    {h : ℕ} (ht : IsRBSubtree (.node c k (.nil c₀) r) h) :
    (spliceChild c r).elements = r.elements ∧
      IsDBSubtree (spliceChild c r) h ∧
      (c = .black → (spliceChild c r).rootColor ≠ .red) := by
  obtain ⟨hc₀, hrb_leaves⟩ := allLeavesBlack_node.mp ht.allLeavesBlack
  rw [allLeavesBlack_nil] at hc₀
  subst hc₀
  obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
  have hh' : h' = 1 := hasBlackHeight_nil_iff.mp hbl
  subst hh'
  obtain ⟨hstd_c, _, hstd_r⟩ := allStandard_node.mp ht.allStandard
  obtain ⟨hnr_root, _, hnr_r⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
  obtain ⟨_, hbst_r, _, _⟩ := isBST_node.mp ht.isBST
  have hr_sub : IsRBSubtree r 1 := ⟨hstd_r, hrb_leaves, hnr_r, hbr, hbst_r⟩
  cases r with
  | nil rc =>
    rw [allLeavesBlack_nil] at hrb_leaves
    subst hrb_leaves
    cases c with
    | red =>
      refine ⟨rfl, ⟨?_, ?_, HasBlackHeight.nil .black, by simp [spliceChild], ?_⟩,
        fun h => by cases h⟩
      · exact (leavesBlackOrDB_nil .black).mpr (Or.inl rfl)
      · exact noConsecutiveRed_nil .black
      · exact isBST_nil .black
    | black =>
      refine ⟨rfl, ⟨?_, ?_, HasBlackHeight.nil .doubleBlack, by simp [spliceChild], ?_⟩,
        fun _ h => by cases h⟩
      · exact (leavesBlackOrDB_nil .doubleBlack).mpr (Or.inr rfl)
      · exact noConsecutiveRed_nil .doubleBlack
      · exact isBST_nil .doubleBlack
    | doubleBlack => exact hstd_c.elim
  | node rc rk rl rr =>
    obtain ⟨rfl, rfl, rfl⟩ := hasBlackHeight_one_node_shape hr_sub
    have hc_black : c = .black := by
      cases c with
      | red => exact ((hnr_root rfl).2 rfl).elim
      | black => rfl
      | doubleBlack => exact hstd_c.elim
    subst hc_black
    refine ⟨rfl, ?_, fun _ h => by cases h⟩
    refine ⟨(leavesBlackOrDB_node).mpr ⟨(leavesBlackOrDB_nil .black).mpr (Or.inl rfl),
      (leavesBlackOrDB_nil .black).mpr (Or.inl rfl)⟩,
      (noConsecutiveRed_node).mpr ⟨(fun h => by cases h), noConsecutiveRed_nil .black,
        noConsecutiveRed_nil .black⟩, ?_, by simp [spliceChild],
      isBST_of_sameShape (sameShape_iff.mpr (by simp [spliceChild])) hbst_r⟩
    exact HasBlackHeight.node (HasBlackHeight.nil .black) (HasBlackHeight.nil .black)

private theorem spliceChild_nil_right_spec [LinearOrder α] {c c₀ : Color} {k : α} {l : RBTree α}
    {h : ℕ} (ht : IsRBSubtree (.node c k l (.nil c₀)) h) :
    (spliceChild c l).elements = l.elements ∧
      IsDBSubtree (spliceChild c l) h ∧
      (c = .black → (spliceChild c l).rootColor ≠ .red) := by
  obtain ⟨hlb_leaves, hc₀⟩ := allLeavesBlack_node.mp ht.allLeavesBlack
  rw [allLeavesBlack_nil] at hc₀
  subst hc₀
  obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
  have hh' : h' = 1 := hasBlackHeight_nil_iff.mp hbr
  subst hh'
  obtain ⟨hstd_c, hstd_l, _⟩ := allStandard_node.mp ht.allStandard
  obtain ⟨hnr_root, hnr_l, _⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
  obtain ⟨hbst_l, _, _, _⟩ := isBST_node.mp ht.isBST
  have hl_sub : IsRBSubtree l 1 := ⟨hstd_l, hlb_leaves, hnr_l, hbl, hbst_l⟩
  cases l with
  | nil lc =>
    rw [allLeavesBlack_nil] at hlb_leaves
    subst hlb_leaves
    cases c with
    | red =>
      refine ⟨rfl, ⟨?_, ?_, HasBlackHeight.nil .black, by simp [spliceChild], ?_⟩,
        fun h => by cases h⟩
      · exact (leavesBlackOrDB_nil .black).mpr (Or.inl rfl)
      · exact noConsecutiveRed_nil .black
      · exact isBST_nil .black
    | black =>
      refine ⟨rfl, ⟨?_, ?_, HasBlackHeight.nil .doubleBlack, by simp [spliceChild], ?_⟩,
        fun _ h => by cases h⟩
      · exact (leavesBlackOrDB_nil .doubleBlack).mpr (Or.inr rfl)
      · exact noConsecutiveRed_nil .doubleBlack
      · exact isBST_nil .doubleBlack
    | doubleBlack => exact hstd_c.elim
  | node lc lk ll lr =>
    obtain ⟨rfl, rfl, rfl⟩ := hasBlackHeight_one_node_shape hl_sub
    have hc_black : c = .black := by
      cases c with
      | red => exact ((hnr_root rfl).1 rfl).elim
      | black => rfl
      | doubleBlack => exact hstd_c.elim
    subst hc_black
    refine ⟨rfl, ?_, fun _ h => by cases h⟩
    refine ⟨(leavesBlackOrDB_node).mpr ⟨(leavesBlackOrDB_nil .black).mpr (Or.inl rfl),
      (leavesBlackOrDB_nil .black).mpr (Or.inl rfl)⟩,
      (noConsecutiveRed_node).mpr ⟨(fun h => by cases h), noConsecutiveRed_nil .black,
        noConsecutiveRed_nil .black⟩, ?_, by simp [spliceChild],
      isBST_of_sameShape (sameShape_iff.mpr (by simp [spliceChild])) hbst_l⟩
    exact HasBlackHeight.node (HasBlackHeight.nil .black) (HasBlackHeight.nil .black)

/-! ### Correctness of predecessor splicing (`deleteMaxRaw`) and raw deletion (`bstDeleteRaw`) -/

private theorem deleteMaxRaw_spec [LinearOrder α] {c : Color} {k : α} {l r : RBTree α} {h : ℕ}
    (ht : IsRBSubtree (.node c k l r) h) :
    let res := deleteMaxRaw c k l r
    res.1 ∈ (RBTree.node c k l r).elements ∧
      (∀ y ∈ res.2.elements, y < res.1) ∧
      (RBTree.node c k l r).elements = insert res.1 res.2.elements ∧
      IsDBSubtree res.2 h ∧
      (c = .black → res.2.rootColor ≠ .red) := by
  induction r generalizing c k l h with
  | nil rc =>
    obtain ⟨helem, hdb, hroot⟩ := spliceChild_nil_right_spec ht
    obtain ⟨_, _, hlt_l, _⟩ := isBST_node.mp ht.isBST
    refine ⟨by simp [deleteMaxRaw], ?_, ?_, hdb, hroot⟩
    · intro y hy
      simp only [deleteMaxRaw] at hy ⊢
      rw [helem] at hy
      exact hlt_l y hy
    · simp only [deleteMaxRaw, elements_node, helem, elements_nil, Finset.union_empty]
  | node rc rk rl rr _ ir =>
    obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
    obtain ⟨hstd_c, hstd_l, hstd_r⟩ := allStandard_node.mp ht.allStandard
    obtain ⟨hlb_l, hlb_r⟩ := allLeavesBlack_node.mp ht.allLeavesBlack
    obtain ⟨_, hnr_l, hnr_r⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
    obtain ⟨hbst_l, hbst_r, hlt_l, hgt_r⟩ := isBST_node.mp ht.isBST
    have hr_sub : IsRBSubtree (.node rc rk rl rr) h' := ⟨hstd_r, hlb_r, hnr_r, hbr, hbst_r⟩
    have hl_sub : IsRBSubtree l h' := ⟨hstd_l, hlb_l, hnr_l, hbl, hbst_l⟩
    obtain ⟨hmem, hlt, heq, hdb_r, hroot_r⟩ := ir hr_sub
    set res := deleteMaxRaw rc rk rl rr
    have hk_lt_m : k < res.1 := hgt_r res.1 hmem
    have hl_db0 : l.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp hstd_l
    have hc_ne_db : c ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hstd_c
    have hres2_sub : ∀ y ∈ res.2.elements, y ∈ (RBTree.node rc rk rl rr).elements := by
      intro y hy
      rw [heq]
      exact Finset.mem_insert_of_mem hy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [deleteMaxRaw]
      rw [elements_node, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr hmem)
    · intro y hy
      dsimp only [deleteMaxRaw] at hy ⊢
      rw [elements_node, Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hyl | hyr
      · exact hk_lt_m
      · exact lt_trans (hlt_l y hyl) hk_lt_m
      · exact hlt y hyr
    · dsimp only [deleteMaxRaw]
      conv_lhs => rw [elements_node]
      conv_rhs => rw [elements_node]
      rw [heq, Finset.union_insert]
      exact Finset.insert_comm k res.1 (l.elements ∪ res.2.elements)
    · refine ⟨leavesBlackOrDB_node.mpr ⟨leavesBlackOrDB_of_allLeavesBlack hlb_l,
          hdb_r.leavesBlackOrDB⟩,
        noConsecutiveRed_node.mpr ⟨fun hc => ?_, hnr_l, hdb_r.noConsecutiveRed⟩,
        HasBlackHeight.node hbl hdb_r.hasBlackHeight, ?_,
        isBST_node.mpr ⟨hbst_l, hdb_r.isBST, hlt_l, fun y hy => hgt_r y (hres2_sub y hy)⟩⟩
      · have hrc := redChildrenBlack_node.mp
          ((redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr ht.noConsecutiveRed)
        obtain ⟨hlb, hrb⟩ := hrc.1 hc
        exact ⟨by simp [hlb], hroot_r hrb⟩
      · simp only [deleteMaxRaw, dbCount_node, hc_ne_db, ↓reduceIte, hl_db0, Nat.zero_add]
        exact hdb_r.dbCount_le_one
    · intro hc
      simp [deleteMaxRaw, hc]

private theorem bstDeleteRaw_isRBSubtree [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : IsRBSubtree t h) (x : α) :
    (bstDeleteRaw x t).elements = t.elements.erase x ∧
      IsDBSubtree (bstDeleteRaw x t) h ∧
      (t.rootColor = .black → (bstDeleteRaw x t).rootColor ≠ .red) := by
  induction t generalizing h with
  | nil c =>
    have hc : c = .black := (allLeavesBlack_nil c).mp ht.allLeavesBlack
    subst hc
    refine ⟨by simp [bstDeleteRaw], ?_, fun _ h => by cases h⟩
    exact (ht.toIsDBSubtree).1
  | node c k l r il ir =>
    obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
    obtain ⟨hstd_c, hstd_l, hstd_r⟩ := allStandard_node.mp ht.allStandard
    obtain ⟨hlb_l, hlb_r⟩ := allLeavesBlack_node.mp ht.allLeavesBlack
    obtain ⟨_, hnr_l, hnr_r⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
    obtain ⟨hbst_l, hbst_r, hlt_l, hgt_r⟩ := isBST_node.mp ht.isBST
    have hl_sub : IsRBSubtree l h' := ⟨hstd_l, hlb_l, hnr_l, hbl, hbst_l⟩
    have hr_sub : IsRBSubtree r h' := ⟨hstd_r, hlb_r, hnr_r, hbr, hbst_r⟩
    have hc_ne_db : c ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hstd_c
    have hl_db0 : l.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp hstd_l
    have hr_db0 : r.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp hstd_r
    simp only [bstDeleteRaw]
    split_ifs with hxk hkx
    · -- Case x < k: delete in left subtree
      obtain ⟨helem, hdb_l, hroot_l⟩ := il hl_sub
      refine ⟨?_, ?_, fun hc => by simp only [rootColor_node] at hc ⊢; simp [hc]⟩
      · have hx_ne_k : x ≠ k := ne_of_lt hxk
        have hx_not_r : x ∉ r.elements := fun hx => lt_asymm hxk (hgt_r x hx)
        rw [elements_node, helem, elements_node, Finset.erase_insert_of_ne hx_ne_k.symm,
          Finset.erase_union_distrib, Finset.erase_eq_of_notMem hx_not_r]
      · refine ⟨leavesBlackOrDB_node.mpr ⟨hdb_l.leavesBlackOrDB,
            leavesBlackOrDB_of_allLeavesBlack hlb_r⟩,
          noConsecutiveRed_node.mpr ⟨fun hc => ?_, hdb_l.noConsecutiveRed, hnr_r⟩,
          HasBlackHeight.node hdb_l.hasBlackHeight hbr, ?_,
          isBST_node.mpr ⟨hdb_l.isBST, hbst_r,
            fun y hy => hlt_l y (Finset.mem_of_mem_erase (helem ▸ hy)), hgt_r⟩⟩
        · have hrc := redChildrenBlack_node.mp
            ((redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr ht.noConsecutiveRed)
          obtain ⟨hlb, hrb⟩ := hrc.1 hc
          exact ⟨hroot_l hlb, by simp [hrb]⟩
        · simp only [dbCount_node, hc_ne_db, ↓reduceIte, hr_db0, Nat.zero_add, Nat.add_zero]
          exact hdb_l.dbCount_le_one
    · -- Case k < x: delete in right subtree
      obtain ⟨helem, hdb_r, hroot_r⟩ := ir hr_sub
      refine ⟨?_, ?_, fun hc => by simp only [rootColor_node] at hc ⊢; simp [hc]⟩
      · have hx_ne_k : x ≠ k := ne_of_gt hkx
        have hx_not_l : x ∉ l.elements := fun hx => lt_asymm hkx (hlt_l x hx)
        rw [elements_node, helem, elements_node, Finset.erase_insert_of_ne hx_ne_k.symm,
          Finset.erase_union_distrib, Finset.erase_eq_of_notMem hx_not_l]
      · refine ⟨leavesBlackOrDB_node.mpr ⟨leavesBlackOrDB_of_allLeavesBlack hlb_l,
            hdb_r.leavesBlackOrDB⟩,
          noConsecutiveRed_node.mpr ⟨fun hc => ?_, hnr_l, hdb_r.noConsecutiveRed⟩,
          HasBlackHeight.node hbl hdb_r.hasBlackHeight, ?_,
          isBST_node.mpr ⟨hbst_l, hdb_r.isBST, hlt_l,
            fun y hy => hgt_r y (Finset.mem_of_mem_erase (helem ▸ hy))⟩⟩
        · have hrc := redChildrenBlack_node.mp
            ((redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr ht.noConsecutiveRed)
          obtain ⟨hlb, hrb⟩ := hrc.1 hc
          exact ⟨by simp [hlb], hroot_r hrb⟩
        · simp only [dbCount_node, hc_ne_db, ↓reduceIte, hl_db0, Nat.zero_add]
          exact hdb_r.dbCount_le_one
    · -- Case x = k
      have hxk_eq : x = k := le_antisymm (le_of_not_gt hkx) (le_of_not_gt hxk)
      subst hxk_eq
      have hk_not_lr : x ∉ l.elements ∪ r.elements := isBST_notMem_union ht.isBST
      cases l with
      | nil lc =>
        obtain ⟨helem, hdb, hroot⟩ := spliceChild_nil_left_spec ht
        refine ⟨?_, hdb, fun hc => hroot (by simpa using hc)⟩
        conv_rhs => rw [elements_node]
        rw [helem, Finset.erase_insert hk_not_lr, elements_nil, Finset.empty_union]
      | node lc lk ll lr =>
        cases r with
        | nil rc =>
          obtain ⟨helem, hdb, hroot⟩ := spliceChild_nil_right_spec ht
          refine ⟨?_, hdb, fun hc => hroot (by simpa using hc)⟩
          conv_rhs => rw [elements_node]
          rw [helem, Finset.erase_insert hk_not_lr, elements_nil, Finset.union_empty]
        | node rc rk rl rr =>
          obtain ⟨hmem, hlt, heq, hdb_l, hroot_l⟩ := deleteMaxRaw_spec hl_sub
          set res := deleteMaxRaw lc lk ll lr
          have hm_lt_x : res.1 < x := hlt_l res.1 hmem
          refine ⟨?_, ?_, fun hc => by simp only [rootColor_node] at hc ⊢; simp [hc]⟩
          · dsimp only
            conv_lhs => rw [elements_node]
            conv_rhs => rw [elements_node]
            rw [Finset.erase_insert hk_not_lr, heq, Finset.insert_union]
          · dsimp only
            refine ⟨leavesBlackOrDB_node.mpr ⟨hdb_l.leavesBlackOrDB,
                leavesBlackOrDB_of_allLeavesBlack hlb_r⟩,
              noConsecutiveRed_node.mpr ⟨fun hc => ?_, hdb_l.noConsecutiveRed, hnr_r⟩,
              HasBlackHeight.node hdb_l.hasBlackHeight hbr, ?_,
              isBST_node.mpr ⟨hdb_l.isBST, hbst_r, hlt,
                fun y hy => lt_trans hm_lt_x (hgt_r y hy)⟩⟩
            · have hrc := redChildrenBlack_node.mp
                ((redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr ht.noConsecutiveRed)
              obtain ⟨hlb, hrb⟩ := hrc.1 hc
              exact ⟨hroot_l hlb, by simp [hrb]⟩
            · simp only [dbCount_node, hc_ne_db, ↓reduceIte, hr_db0, Nat.zero_add, Nat.add_zero]
              exact hdb_l.dbCount_le_one

/-- Unconditional specification of `bstDeleteRaw`: deleting any key `x` from any valid
red-black tree `t` produces a `ValidDBState` of the exact same black-height `h` whose element set
is `t.elements.erase x`. -/
theorem bstDeleteRaw_spec [LinearOrder α] {t : RBTree α} (ht : IsRedBlackTree t) (x : α) :
    ∃ h, HasBlackHeight t h ∧
      ValidDBState (bstDeleteRaw x t) h ∧
      (bstDeleteRaw x t).elements = t.elements.erase x := by
  obtain ⟨h, hsub, hroot⟩ := ht.toIsRBSubtree
  obtain ⟨helem, hdb, hnr⟩ := bstDeleteRaw_isRBSubtree hsub x
  exact ⟨h, hsub.hasBlackHeight,
    ⟨hdb.leavesBlackOrDB, hdb.noConsecutiveRed, hdb.hasBlackHeight, hdb.dbCount_le_one,
      hnr (rootBlack_iff.mp hroot), hdb.isBST⟩, helem⟩

/-- Exact key-set semantics of `symbolicDelete`: for every valid red-black tree `t` and key `x`,
`symbolicDelete x t` contains exactly `t.elements.erase x`. -/
theorem elements_symbolicDelete [LinearOrder α] {t : RBTree α} (ht : IsRedBlackTree t) (x : α) :
    (symbolicDelete x t).elements = t.elements.erase x := by
  obtain ⟨_, _, _, helem⟩ := bstDeleteRaw_spec ht x
  simp [symbolicDelete, helem]

/-- `symbolicDelete` unconditionally preserves the strict binary search tree invariant (Property
2.1(g)). -/
theorem isBST_symbolicDelete [LinearOrder α] {t : RBTree α} (ht : IsRedBlackTree t) (x : α) :
    IsBST (symbolicDelete x t) := by
  obtain ⟨_, _, hdb, _⟩ := bstDeleteRaw_spec ht x
  exact isBST_doubleBlackRemoval hdb.isBST

/-- Deleting an absent key leaves a valid binary search tree completely unchanged under
`bstDeleteRaw`. -/
theorem bstDeleteRaw_eq_of_notMem [LinearOrder α] {t : RBTree α} (ht : IsBST t) {x : α}
    (hx : x ∉ t.elements) : bstDeleteRaw x t = t := by
  induction t with
  | nil c => rfl
  | node c k l r il ir =>
    obtain ⟨hbst_l, hbst_r, _, _⟩ := isBST_node.mp ht
    simp only [elements_node, Finset.mem_insert, Finset.mem_union, not_or] at hx
    obtain ⟨hxk, hxl, hxr⟩ := hx
    simp only [bstDeleteRaw]
    split_ifs with hlt hgt
    · rw [il hbst_l hxl]
    · rw [ir hbst_r hxr]
    · exact (hxk (le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt))).elim

/-- Deleting an absent key from a valid red-black tree leaves it unchanged under
`symbolicDelete`. -/
theorem symbolicDelete_eq_of_notMem [LinearOrder α] {t : RBTree α} (ht : IsRedBlackTree t)
    {x : α} (hx : x ∉ t.elements) : symbolicDelete x t = t := by
  have hraw : bstDeleteRaw x t = t := bstDeleteRaw_eq_of_notMem ht.isBST hx
  have hdb0 : t.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp ht.allStandard
  have hne : t.rootColor ≠ .doubleBlack := by
    rw [rootBlack_iff.mp ht.rootBlack]
    decide
  simp [symbolicDelete, hraw, doubleBlackRemoval, removeDBUpward_of_dbCount_eq_zero hdb0,
    clearRootDB_of_ne_doubleBlack hne]

end RBTree

end Papers.arxiv_2312_07566
