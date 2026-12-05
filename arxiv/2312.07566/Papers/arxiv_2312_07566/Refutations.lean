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
public import Papers.arxiv_2312_07566.Algorithm
public import Papers.arxiv_2312_07566.Soundness

/-!
# Counterexamples, Structural Impossibility & Worked Paper Illustrations

This module formalizes:
1. A general **structural impossibility theorem** proving that any binary tree containing a node
   with a `nil` child and an opposite subtree of height `≥ 2` admits no valid red-black coloring
   without tree rotations.
2. Two concrete **counterexample refutations** of the unrestricted balancing claims in Section 4
   (`paper.md:111`) and Algorithm `DoubleBlack Removal` (`paper.md:247-279`) of `arXiv:2312.07566`,
   each starting from a verified valid red-black tree satisfying all seven properties (a)–(g):
   * `cexRedNephewTree` (black sibling with a red child): `symbolicDelete` produces two
     consecutive red nodes, violating Properties 2.1(d) and 2.1(f).
   * `cexRedSiblingTree` (red sibling via Eq. (6) `red - black = black`): `symbolicDelete`
     produces unequal root-to-leaf black weights `[2, 4, 4, 4, 4]`, violating Property 2.1(e).
   In both cases, no rotation-free recoloring of the post-deletion shape can satisfy
   `IsRedBlackTree`.
3. Formal verification of every worked deletion illustration in Section 4.1 (`paper.md:117-243`:
   Figs. 4–10 and Tables 1–5) plus non-degenerate multi-level non-vacuity witnesses for the
   soundness theorems.

## Main results

* `RBTree.no_redBlackColoring_of_nil_left_deep_right`,
  `RBTree.no_redBlackColoring_of_deep_left_nil_right`: structural impossibility of rotation-free
  recoloring when one child is `nil` and the sibling subtree has height `≥ 2`.
* `RBTree.refuted_symbolicDelete_preserves_isRedBlackTree`: disproof that `symbolicDelete`
  preserves `IsRedBlackTree` on all valid red-black trees.
* `RBTree.refuted_symbolicDelete_preserves_blackBalanced`: disproof that `symbolicDelete`
  preserves `BlackBalanced` on all valid red-black trees.
* `RBTree.no_rotationFree_recoloring_cexRedNephew`,
  `RBTree.no_rotationFree_recoloring_cexRedSibling`: irreparability of both counterexamples
  without tree rotations.
* `RBTree.fig4_sound` .. `RBTree.fig10_table5_sound`: verification of Section 4.1 illustrations.
* `RBTree.nonvacuity_multiStep_rotationFree`: non-degenerate 2-step upward propagation witness.
-/

public section

namespace Papers.arxiv_2312_07566

namespace RBTree

universe u

/-! ### General structural impossibility without rotations -/

private theorem hasBlackHeight_ge_two_of_black_node {α : Type u} {k : α} {l r : RBTree α} {h : ℕ}
    (hb : HasBlackHeight (.node .black k l r) h) (hl : AllLeavesBlack (.node .black k l r)) :
    2 ≤ h := by
  obtain ⟨h', hbl, _, rfl⟩ := hasBlackHeight_node_iff.mp hb
  have h1 : 1 ≤ h' := hasBlackHeight_pos_of_leavesBlackOrDB hbl
    (leavesBlackOrDB_of_allLeavesBlack (allLeavesBlack_node.mp hl).1)
  simp only [Color.blackWeight_black]
  omega

/-- General structural impossibility (left `nil`, right height `≥ 2`): no red-black coloring of a
binary tree whose root has empty left subtree and a right subtree with at least one grandchild
can satisfy `IsRedBlackTree`. -/
theorem no_redBlackColoring_of_nil_left_deep_right {α : Type u} [LinearOrder α]
    {t : RBTree α} {k k₂ : α} {l₂ r₂ : BinaryTree α}
    (hshape : t.toBinaryTree = .node k .nil (.node k₂ l₂ r₂))
    (hdeep : l₂ ≠ .nil ∨ r₂ ≠ .nil) :
    ¬ IsRedBlackTree t := by
  intro hrb
  cases t with
  | nil _ => simp at hshape
  | node c₁ k₁ l₁ r₁ =>
    cases l₁ with
    | node _ _ _ _ => simp at hshape
    | nil c₀ =>
      cases r₁ with
      | nil _ => simp at hshape
      | node c₂ k₂' tl tr =>
        simp only [toBinaryTree_node, toBinaryTree_nil, BinaryTree.node.injEq] at hshape
        obtain ⟨_, _, _, hl2, hr2⟩ := hshape
        obtain ⟨hc₀, hlb_r⟩ := allLeavesBlack_node.mp hrb.allLeavesBlack
        rw [allLeavesBlack_nil] at hc₀
        subst hc₀
        obtain ⟨h, hbh⟩ := blackBalanced_iff.mp hrb.blackBalanced
        obtain ⟨h', hbl, hbr, _⟩ := hasBlackHeight_node_iff.mp hbh
        have hh' : h' = 1 := hasBlackHeight_nil_iff.mp hbl
        subst hh'
        obtain ⟨hr', htl, htr, hsum⟩ := hasBlackHeight_node_iff.mp hbr
        obtain ⟨hlb_tl, hlb_tr⟩ := allLeavesBlack_node.mp hlb_r
        have hr'pos : 1 ≤ hr' := hasBlackHeight_pos_of_leavesBlackOrDB htl
          (leavesBlackOrDB_of_allLeavesBlack hlb_tl)
        have hc2_w : c₂.blackWeight = 0 := by omega
        have hc2_red : c₂ = .red := by
          cases c₂ with
          | red => rfl
          | black => simp at hc2_w
          | doubleBlack => simp at hc2_w
        subst hc2_red
        obtain ⟨_, _, hrc_r⟩ := redChildrenBlack_node.mp hrb.redChildrenBlack
        obtain ⟨htl_b, htr_b⟩ := (redChildrenBlack_node.mp hrc_r).1 rfl
        rcases hdeep with hl2_ne | hr2_ne
        · cases tl with
          | nil _ => exact hl2_ne hl2.symm
          | node ctl ktl tll tlr =>
            simp only [rootColor_node] at htl_b
            subst htl_b
            have hge := hasBlackHeight_ge_two_of_black_node htl hlb_tl
            omega
        · cases tr with
          | nil _ => exact hr2_ne hr2.symm
          | node ctr ktr trl trr =>
            simp only [rootColor_node] at htr_b
            subst htr_b
            have hge := hasBlackHeight_ge_two_of_black_node htr hlb_tr
            omega

/-- Symmetric structural impossibility (left height `≥ 2`, right `nil`). -/
theorem no_redBlackColoring_of_deep_left_nil_right {α : Type u} [LinearOrder α]
    {t : RBTree α} {k k₁ : α} {l₁ r₁ : BinaryTree α}
    (hshape : t.toBinaryTree = .node k (.node k₁ l₁ r₁) .nil)
    (hdeep : l₁ ≠ .nil ∨ r₁ ≠ .nil) :
    ¬ IsRedBlackTree t := by
  intro hrb
  cases t with
  | nil _ => simp at hshape
  | node c₁ k₁' tl₀ tr₀ =>
    cases tr₀ with
    | node _ _ _ _ => simp at hshape
    | nil c₀ =>
      cases tl₀ with
      | nil _ => simp at hshape
      | node c₂ k₂' tl tr =>
        simp only [toBinaryTree_node, toBinaryTree_nil, BinaryTree.node.injEq] at hshape
        obtain ⟨_, ⟨_, hl1, hr1⟩, _⟩ := hshape
        obtain ⟨hlb_l, hc₀⟩ := allLeavesBlack_node.mp hrb.allLeavesBlack
        rw [allLeavesBlack_nil] at hc₀
        subst hc₀
        obtain ⟨h, hbh⟩ := blackBalanced_iff.mp hrb.blackBalanced
        obtain ⟨h', hbl, hbr, _⟩ := hasBlackHeight_node_iff.mp hbh
        have hh' : h' = 1 := hasBlackHeight_nil_iff.mp hbr
        subst hh'
        obtain ⟨hl', htl, htr, hsum⟩ := hasBlackHeight_node_iff.mp hbl
        obtain ⟨hlb_tl, hlb_tr⟩ := allLeavesBlack_node.mp hlb_l
        have hl'pos : 1 ≤ hl' := hasBlackHeight_pos_of_leavesBlackOrDB htl
          (leavesBlackOrDB_of_allLeavesBlack hlb_tl)
        have hc2_w : c₂.blackWeight = 0 := by omega
        have hc2_red : c₂ = .red := by
          cases c₂ with
          | red => rfl
          | black => simp at hc2_w
          | doubleBlack => simp at hc2_w
        subst hc2_red
        obtain ⟨_, hrc_l, _⟩ := redChildrenBlack_node.mp hrb.redChildrenBlack
        obtain ⟨htl_b, htr_b⟩ := (redChildrenBlack_node.mp hrc_l).1 rfl
        rcases hdeep with hl1_ne | hr1_ne
        · cases tl with
          | nil _ => exact hl1_ne hl1.symm
          | node ctl ktl tll tlr =>
            simp only [rootColor_node] at htl_b
            subst htl_b
            have hge := hasBlackHeight_ge_two_of_black_node htl hlb_tl
            omega
        · cases tr with
          | nil _ => exact hr1_ne hr1.symm
          | node ctr ktr trl trr =>
            simp only [rootColor_node] at htr_b
            subst htr_b
            have hge := hasBlackHeight_ge_two_of_black_node htr hlb_tr
            omega

/-! ### Helper constructors for concrete red-black tree verification -/

/-- Helper constructor for a standard red leaf node `R(k, blackNil, blackNil)`. -/
abbrev redLeaf {α : Type u} (k : α) : RBTree α :=
  .node .red k blackNil blackNil

/-- Helper constructor for a standard black leaf node `B(k, blackNil, blackNil)`. -/
abbrev blackLeaf {α : Type u} (k : α) : RBTree α :=
  .node .black k blackNil blackNil

private theorem isRBSubtree_redLeaf {α : Type u} [LinearOrder α] (k : α) :
    IsRBSubtree (redLeaf k) 1 := by
  refine ⟨allStandard_node.mpr ⟨trivial, (allStandard_nil .black).mpr trivial,
      (allStandard_nil .black).mpr trivial⟩,
    allLeavesBlack_node.mpr ⟨(allLeavesBlack_nil .black).mpr rfl,
      (allLeavesBlack_nil .black).mpr rfl⟩,
    noConsecutiveRed_node.mpr ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      noConsecutiveRed_nil .black, noConsecutiveRed_nil .black⟩,
    HasBlackHeight.node (HasBlackHeight.nil .black) (HasBlackHeight.nil .black),
    isBST_node.mpr ⟨isBST_nil .black, isBST_nil .black, by simp, by simp⟩⟩

private theorem isRBSubtree_blackLeaf {α : Type u} [LinearOrder α] (k : α) :
    IsRBSubtree (blackLeaf k) 2 := by
  refine ⟨allStandard_node.mpr ⟨trivial, (allStandard_nil .black).mpr trivial,
      (allStandard_nil .black).mpr trivial⟩,
    allLeavesBlack_node.mpr ⟨(allLeavesBlack_nil .black).mpr rfl,
      (allLeavesBlack_nil .black).mpr rfl⟩,
    noConsecutiveRed_node.mpr ⟨(fun h => by cases h),
      noConsecutiveRed_nil .black, noConsecutiveRed_nil .black⟩,
    HasBlackHeight.node (HasBlackHeight.nil .black) (HasBlackHeight.nil .black),
    isBST_node.mpr ⟨isBST_nil .black, isBST_nil .black, by simp, by simp⟩⟩

private theorem isRBSubtree_blackNil {α : Type u} [LinearOrder α] :
    IsRBSubtree (blackNil : RBTree α) 1 :=
  ⟨(allStandard_nil .black).mpr trivial, (allLeavesBlack_nil .black).mpr rfl,
    noConsecutiveRed_nil .black, HasBlackHeight.nil .black, isBST_nil .black⟩

private theorem isRBSubtree_node_mk {α : Type u} [LinearOrder α] {c : Color} {k : α}
    {l r : RBTree α} {h : ℕ} (hc : c.isStandard) (hl : IsRBSubtree l h) (hr : IsRBSubtree r h)
    (hred : c = .red → l.rootColor ≠ .red ∧ r.rootColor ≠ .red)
    (hlt : ∀ x ∈ l.elements, x < k) (hgt : ∀ x ∈ r.elements, k < x) :
    IsRBSubtree (.node c k l r) (h + c.blackWeight) :=
  ⟨allStandard_node.mpr ⟨hc, hl.allStandard, hr.allStandard⟩,
    allLeavesBlack_node.mpr ⟨hl.allLeavesBlack, hr.allLeavesBlack⟩,
    noConsecutiveRed_node.mpr ⟨hred, hl.noConsecutiveRed, hr.noConsecutiveRed⟩,
    HasBlackHeight.node hl.hasBlackHeight hr.hasBlackHeight,
    isBST_node.mpr ⟨hl.isBST, hr.isBST, hlt, hgt⟩⟩

private theorem isRedBlackTree_of_isRBSubtree {α : Type u} [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : IsRBSubtree t h) (hroot : t.rootColor = .black) : IsRedBlackTree t :=
  { allStandard := ht.allStandard
    rootBlack := rootBlack_iff.mpr hroot
    allLeavesBlack := ht.allLeavesBlack
    redChildrenBlack := (redChildrenBlack_iff_noConsecutiveRed ht.allStandard).mpr
      ht.noConsecutiveRed
    blackBalanced := blackBalanced_iff.mpr ⟨h, ht.hasBlackHeight⟩
    noConsecutiveRed := ht.noConsecutiveRed
    isBST := ht.isBST }

/-! ### Refutation 1: Black sibling with a red child (violates Properties 2.1(d) & (f)) -/

/-- Counterexample 1: valid 4-node red-black tree `B(10, B(5), B(20, R(15), nil))`. Deleting black
leaf `5` leaves a `DB` child whose black sibling `20` has a red left child `15`. -/
@[expose] def cexRedNephewTree : RBTree ℕ :=
  .node .black 10 (blackLeaf 5) (.node .black 20 (redLeaf 15) blackNil)

/-- `cexRedNephewTree` satisfies all seven red-black tree properties (a)–(g) of Section 2.1. -/
theorem cexRedNephewTree_isRedBlackTree : IsRedBlackTree cexRedNephewTree := by
  have hr : IsRBSubtree (.node .black 20 (redLeaf 15) blackNil) 2 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_redLeaf 15) isRBSubtree_blackNil
      (fun h => by cases h) (by decide) (by decide)
  have hroot : IsRBSubtree cexRedNephewTree 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 5) hr
      (fun h => by cases h) (by decide) (by decide)
  exact isRedBlackTree_of_isRBSubtree hroot rfl

/-- Key `5` belongs to `cexRedNephewTree`. -/
theorem cexRedNephewTree_mem : (5 : ℕ) ∈ cexRedNephewTree.elements := by
  decide

/-- Exact output of `symbolicDelete 5 cexRedNephewTree`: `B(10, nil, R(20, R(15), nil))`, which
contains adjacent red nodes `20` and `15`. -/
theorem symbolicDelete_cexRedNephew_eq :
    symbolicDelete 5 cexRedNephewTree =
      .node .black 10 blackNil (.node .red 20 (redLeaf 15) blackNil) := rfl

/-- `symbolicDelete 5 cexRedNephewTree` violates Property 2.1(f) (`NoConsecutiveRed`). -/
theorem not_noConsecutiveRed_symbolicDelete_cexRedNephew :
    ¬ NoConsecutiveRed (symbolicDelete 5 cexRedNephewTree) := by
  rw [symbolicDelete_cexRedNephew_eq]
  intro hnr
  obtain ⟨_, _, hnr_r⟩ := noConsecutiveRed_node.mp hnr
  obtain ⟨hred, _, _⟩ := noConsecutiveRed_node.mp hnr_r
  exact (hred rfl).1 rfl

/-- `symbolicDelete 5 cexRedNephewTree` is not a valid red-black tree. -/
theorem not_isRedBlackTree_symbolicDelete_cexRedNephew :
    ¬ IsRedBlackTree (symbolicDelete 5 cexRedNephewTree) :=
  fun hrb => not_noConsecutiveRed_symbolicDelete_cexRedNephew hrb.noConsecutiveRed

/-- Irreparability without rotations on Counterexample 1: no recoloring of
`bstDeleteRaw 5 cexRedNephewTree` preserving its binary tree shape satisfies `IsRedBlackTree`. -/
theorem no_rotationFree_recoloring_cexRedNephew :
    ∀ t' : RBTree ℕ, t'.sameShape (bstDeleteRaw 5 cexRedNephewTree) → ¬ IsRedBlackTree t' := by
  intro t' hshape
  exact no_redBlackColoring_of_nil_left_deep_right hshape (Or.inl (by decide))

/-- Refutation of the unrestricted correctness claim in Section 4 (`paper.md:111`) and
Algorithm `DoubleBlack Removal` (`paper.md:247-279`): `symbolicDelete` does not preserve
`IsRedBlackTree` on all valid red-black trees. -/
theorem refuted_symbolicDelete_preserves_isRedBlackTree :
    ¬ (∀ (t : RBTree ℕ) (x : ℕ),
        IsRedBlackTree t → x ∈ t.elements → IsRedBlackTree (symbolicDelete x t)) := by
  intro hall
  exact not_isRedBlackTree_symbolicDelete_cexRedNephew
    (hall cexRedNephewTree 5 cexRedNephewTree_isRedBlackTree cexRedNephewTree_mem)

/-! ### Refutation 2: Red sibling via Eq. (6) (violates Property 2.1(e) `BlackBalanced`) -/

/-- Counterexample 2: valid 5-node red-black tree `B(10, B(5), R(20, B(15), B(25)))`. Deleting
black leaf `5` leaves a `DB` child whose sibling `20` is red, triggering Eq. (6)
`R(20) - B = B(20)` in Algorithm line 267 (`paper.md:267`). -/
@[expose] def cexRedSiblingTree : RBTree ℕ :=
  .node .black 10 (blackLeaf 5) (.node .red 20 (blackLeaf 15) (blackLeaf 25))

/-- `cexRedSiblingTree` satisfies all seven red-black tree properties (a)–(g) of Section 2.1. -/
theorem cexRedSiblingTree_isRedBlackTree : IsRedBlackTree cexRedSiblingTree := by
  have hr : IsRBSubtree (.node .red 20 (blackLeaf 15) (blackLeaf 25)) 2 :=
    isRBSubtree_node_mk Color.isStandard_red (isRBSubtree_blackLeaf 15) (isRBSubtree_blackLeaf 25)
      (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
  have hroot : IsRBSubtree cexRedSiblingTree 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 5) hr
      (fun h => by cases h) (by decide) (by decide)
  exact isRedBlackTree_of_isRBSubtree hroot rfl

/-- Key `5` belongs to `cexRedSiblingTree`. -/
theorem cexRedSiblingTree_mem : (5 : ℕ) ∈ cexRedSiblingTree.elements := by
  decide

/-- Exact output of `symbolicDelete 5 cexRedSiblingTree`: `B(10, nil, B(20, B(15), B(25)))`. -/
theorem symbolicDelete_cexRedSibling_eq :
    symbolicDelete 5 cexRedSiblingTree =
      .node .black 10 blackNil (.node .black 20 (blackLeaf 15) (blackLeaf 25)) := rfl

/-- Exact root-to-leaf path black-weights after `symbolicDelete 5 cexRedSiblingTree`: left path
has black-weight `2`, while all four right paths have black-weight `4` (a black-height gap of `2`
caused by Eq. (6) `red - black = black`). -/
theorem pathBlackWeights_symbolicDelete_cexRedSibling :
    (symbolicDelete 5 cexRedSiblingTree).pathBlackWeights = [2, 4, 4, 4, 4] := rfl

/-- `symbolicDelete 5 cexRedSiblingTree` violates Property 2.1(e) (`BlackBalanced`). -/
theorem not_blackBalanced_symbolicDelete_cexRedSibling :
    ¬ BlackBalanced (symbolicDelete 5 cexRedSiblingTree) := by
  intro hbb
  obtain ⟨h, hbh⟩ := blackBalanced_iff.mp hbb
  have hw := hasBlackHeight_iff_mem_pathBlackWeights.mp hbh
  rw [pathBlackWeights_symbolicDelete_cexRedSibling] at hw
  have h2 : 2 = h := hw 2 (by simp)
  have h4 : 4 = h := hw 4 (by simp)
  omega

/-- `symbolicDelete 5 cexRedSiblingTree` is not a valid red-black tree. -/
theorem not_isRedBlackTree_symbolicDelete_cexRedSibling :
    ¬ IsRedBlackTree (symbolicDelete 5 cexRedSiblingTree) :=
  fun hrb => not_blackBalanced_symbolicDelete_cexRedSibling hrb.blackBalanced

/-- Irreparability without rotations on Counterexample 2: no recoloring of
`bstDeleteRaw 5 cexRedSiblingTree` preserving its binary tree shape satisfies `IsRedBlackTree`. -/
theorem no_rotationFree_recoloring_cexRedSibling :
    ∀ t' : RBTree ℕ, t'.sameShape (bstDeleteRaw 5 cexRedSiblingTree) → ¬ IsRedBlackTree t' := by
  intro t' hshape
  exact no_redBlackColoring_of_nil_left_deep_right hshape (Or.inl (by decide))

/-- Refutation of black-height balancing in Section 4 (`paper.md:111`) and Algorithm
`DoubleBlack Removal` (`paper.md:247-279`): `symbolicDelete` does not even preserve
`BlackBalanced` on all valid red-black trees. -/
theorem refuted_symbolicDelete_preserves_blackBalanced :
    ¬ (∀ (t : RBTree ℕ) (x : ℕ),
        IsRedBlackTree t → x ∈ t.elements → BlackBalanced (symbolicDelete x t)) := by
  intro hall
  exact not_blackBalanced_symbolicDelete_cexRedSibling
    (hall cexRedSiblingTree 5 cexRedSiblingTree_isRedBlackTree cexRedSiblingTree_mem)

/-! ### Formal verification of Section 4.1 illustrations (Figs. 4–10 & Tables 1–5) -/

/-- Fig. 4 (`paper.md:117-127`): valid RB tree containing red leaf nodes `15` and `33`. -/
@[expose] def fig4Tree : RBTree ℕ :=
  .node .black 25
    (.node .black 20 (redLeaf 15) blackNil)
    (.node .black 30 blackNil (redLeaf 33))

/-- Fig. 4 verification: deleting red leaves `15` and `33` sequentially requires `0` `DB` transfer
steps and preserves `IsRedBlackTree` and black-height `3`. -/
theorem fig4_sound :
    IsRedBlackTree fig4Tree ∧
      let t₁ := symbolicDelete 15 fig4Tree
      let t₂ := symbolicDelete 33 t₁
      IsRedBlackTree t₁ ∧ HasBlackHeight t₁ 3 ∧
      IsRedBlackTree t₂ ∧ HasBlackHeight t₂ 3 ∧
      removeDBSteps (bstDeleteRaw 15 fig4Tree) = 0 ∧
      removeDBSteps (bstDeleteRaw 33 t₁) = 0 := by
  have hl : IsRBSubtree (.node .black 20 (redLeaf 15) blackNil) 2 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_redLeaf 15) isRBSubtree_blackNil
      (fun h => by cases h) (by decide) (by decide)
  have hr : IsRBSubtree (.node .black 30 blackNil (redLeaf 33)) 2 :=
    isRBSubtree_node_mk Color.isStandard_black isRBSubtree_blackNil (isRBSubtree_redLeaf 33)
      (fun h => by cases h) (by decide) (by decide)
  have hsub : IsRBSubtree fig4Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black hl hr (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig4Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  obtain ⟨hrb1, hbh1⟩ :=
    isRedBlackTree_symbolicDelete_of_dbCount_zero hrb0 hsub.hasBlackHeight 15 rfl
  obtain ⟨hrb2, hbh2⟩ :=
    isRedBlackTree_symbolicDelete_of_dbCount_zero hrb1 hbh1 33 rfl
  exact ⟨hrb0, hrb1, hbh1, hrb2, hbh2, rfl, rfl⟩

/-- Fig. 5 & Table 1 (`paper.md:130-148`): black leaf deletion Illustration 1 — root `B(30)` with
children `B(20)` and `B(35)`. -/
@[expose] def fig5Tree : RBTree ℕ :=
  .node .black 30 (blackLeaf 20) (blackLeaf 35)

/-- Fig. 5 & Table 1 verification: deleting black leaf `35` produces `B(30, R(20), nil)` in `1`
transfer step plus root clearance, preserving `IsRedBlackTree` and reducing black-height from `3`
to `2`. -/
theorem fig5_table1_sound :
    IsRedBlackTree fig5Tree ∧
      symbolicDelete 35 fig5Tree = .node .black 30 (redLeaf 20) blackNil ∧
      IsRedBlackTree (symbolicDelete 35 fig5Tree) ∧
      HasBlackHeight (symbolicDelete 35 fig5Tree) 2 ∧
      removeDBSteps (bstDeleteRaw 35 fig5Tree) = 1 := by
  have hsub : IsRBSubtree fig5Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 20)
      (isRBSubtree_blackLeaf 35) (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig5Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  have hrf : RotationFreeDB (bstDeleteRaw 35 fig5Tree) := by
    refine rotationFreeDB_node.mpr ⟨rotationFreeDB_of_dbCount_eq_zero rfl,
      rotationFreeDB_nil .doubleBlack, (fun h => by cases h), fun _ => ?_⟩
    exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨h, hh, hv, _⟩ := bstDeleteRaw_spec hrb0 35
  have hh3 : h = 3 := hasBlackHeight_unique hh hsub.hasBlackHeight
  subst hh3
  obtain ⟨hrb1, hbh1⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-- Fig. 6 & Table 2 (`paper.md:150-168`): black leaf deletion Illustration 2 — subtree
`R(5, B(2), B(20))` embedded inside a valid RB tree rooted at `B(30)`. -/
@[expose] def fig6Tree : RBTree ℕ :=
  .node .black 30 (.node .red 5 (blackLeaf 2) (blackLeaf 20)) (blackLeaf 40)

/-- Fig. 6 & Table 2 verification: deleting black leaf `20` recolors `R(5) ↦ B(5)` and
`B(2) ↦ R(2)` in `1` transfer step without propagating to root `30`, preserving `IsRedBlackTree`
and black-height `3`. -/
theorem fig6_table2_sound :
    IsRedBlackTree fig6Tree ∧
      symbolicDelete 20 fig6Tree =
        .node .black 30 (.node .black 5 (redLeaf 2) blackNil) (blackLeaf 40) ∧
      IsRedBlackTree (symbolicDelete 20 fig6Tree) ∧
      HasBlackHeight (symbolicDelete 20 fig6Tree) 3 ∧
      removeDBSteps (bstDeleteRaw 20 fig6Tree) = 1 := by
  have hl : IsRBSubtree (.node .red 5 (blackLeaf 2) (blackLeaf 20)) 2 :=
    isRBSubtree_node_mk Color.isStandard_red (isRBSubtree_blackLeaf 2) (isRBSubtree_blackLeaf 20)
      (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
  have hsub : IsRBSubtree fig6Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black hl (isRBSubtree_blackLeaf 40)
      (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig6Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  have hrf : RotationFreeDB (bstDeleteRaw 20 fig6Tree) := by
    refine rotationFreeDB_node.mpr ⟨?_, rotationFreeDB_of_dbCount_eq_zero rfl,
      (fun h => by cases h), (fun h => by cases h)⟩
    refine rotationFreeDB_node.mpr ⟨rotationFreeDB_of_dbCount_eq_zero rfl,
      rotationFreeDB_nil .doubleBlack, (fun h => by cases h), fun _ => ?_⟩
    exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨h, hh, hv, _⟩ := bstDeleteRaw_spec hrb0 20
  have hh3 : h = 3 := hasBlackHeight_unique hh hsub.hasBlackHeight
  subst hh3
  obtain ⟨hrb1, hbh1⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-- Fig. 7 & Table 3 (`paper.md:170-189`): deletion of internal red node `25` with left black leaf
`15` and right black leaf `28`, embedded inside a valid RB tree rooted at `B(10)`. -/
@[expose] def fig7Tree : RBTree ℕ :=
  .node .black 10 (blackLeaf 5) (.node .red 25 (blackLeaf 15) (blackLeaf 28))

/-- Fig. 7 & Table 3 verification: deleting internal red node `25` replaces it with predecessor
`15`, leaves `dbNil` at `15`'s position, and rebalances to `B(10, B(5), B(15, nil, R(28)))`,
preserving `IsRedBlackTree` and black-height `3`. -/
theorem fig7_table3_sound :
    IsRedBlackTree fig7Tree ∧
      symbolicDelete 25 fig7Tree =
        .node .black 10 (blackLeaf 5) (.node .black 15 blackNil (redLeaf 28)) ∧
      IsRedBlackTree (symbolicDelete 25 fig7Tree) ∧
      HasBlackHeight (symbolicDelete 25 fig7Tree) 3 ∧
      removeDBSteps (bstDeleteRaw 25 fig7Tree) = 1 := by
  have hr : IsRBSubtree (.node .red 25 (blackLeaf 15) (blackLeaf 28)) 2 :=
    isRBSubtree_node_mk Color.isStandard_red (isRBSubtree_blackLeaf 15) (isRBSubtree_blackLeaf 28)
      (fun _ => ⟨by decide, by decide⟩) (by decide) (by decide)
  have hsub : IsRBSubtree fig7Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 5) hr
      (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig7Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  have hrf : RotationFreeDB (bstDeleteRaw 25 fig7Tree) := by
    refine rotationFreeDB_node.mpr ⟨rotationFreeDB_of_dbCount_eq_zero rfl, ?_,
      (fun h => by cases h), (fun h => by cases h)⟩
    refine rotationFreeDB_node.mpr ⟨rotationFreeDB_nil .doubleBlack,
      rotationFreeDB_of_dbCount_eq_zero rfl, fun _ => ?_, (fun h => by cases h)⟩
    exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨h, hh, hv, _⟩ := bstDeleteRaw_spec hrb0 25
  have hh3 : h = 3 := hasBlackHeight_unique hh hsub.hasBlackHeight
  subst hh3
  obtain ⟨hrb1, hbh1⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-- Fig. 8 (`paper.md:191-199`): deletion of internal black node `10` replaced by its red left
child `5` via `B + R = B`. -/
@[expose] def fig8Tree : RBTree ℕ :=
  .node .black 20 (.node .black 10 (redLeaf 5) blackNil) (blackLeaf 30)

/-- Fig. 8 verification: deleting internal black node `10` produces `B(20, B(5), B(30))` with
`0` `DB` steps, preserving `IsRedBlackTree` and black-height `3`. -/
theorem fig8_sound :
    IsRedBlackTree fig8Tree ∧
      symbolicDelete 10 fig8Tree = .node .black 20 (blackLeaf 5) (blackLeaf 30) ∧
      IsRedBlackTree (symbolicDelete 10 fig8Tree) ∧
      HasBlackHeight (symbolicDelete 10 fig8Tree) 3 ∧
      removeDBSteps (bstDeleteRaw 10 fig8Tree) = 0 := by
  have hl : IsRBSubtree (.node .black 10 (redLeaf 5) blackNil) 2 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_redLeaf 5) isRBSubtree_blackNil
      (fun h => by cases h) (by decide) (by decide)
  have hsub : IsRBSubtree fig8Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black hl (isRBSubtree_blackLeaf 30)
      (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig8Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  obtain ⟨hrb1, hbh1⟩ :=
    isRedBlackTree_symbolicDelete_of_dbCount_zero hrb0 hsub.hasBlackHeight 10 rfl
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-- Fig. 9 (`paper.md:201-207`): deletion of root black node `20` replaced by its red left child
`15` via `B + R = B`. -/
@[expose] def fig9Tree : RBTree ℕ :=
  .node .black 20 (redLeaf 15) blackNil

/-- Fig. 9 verification: deleting root `20` produces `B(15)` with `0` `DB` steps, preserving
`IsRedBlackTree` and black-height `2`. -/
theorem fig9_sound :
    IsRedBlackTree fig9Tree ∧
      symbolicDelete 20 fig9Tree = blackLeaf 15 ∧
      IsRedBlackTree (symbolicDelete 20 fig9Tree) ∧
      HasBlackHeight (symbolicDelete 20 fig9Tree) 2 ∧
      removeDBSteps (bstDeleteRaw 20 fig9Tree) = 0 := by
  have hsub : IsRBSubtree fig9Tree 2 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_redLeaf 15) isRBSubtree_blackNil
      (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig9Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  obtain ⟨hrb1, hbh1⟩ :=
    isRedBlackTree_symbolicDelete_of_dbCount_zero hrb0 hsub.hasBlackHeight 20 rfl
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-- Fig. 10 & Tables 4–5 (`paper.md:209-243`): deletion of root black node `15` with left black
leaf `10` and right black leaf `30`. -/
@[expose] def fig10Tree : RBTree ℕ :=
  .node .black 15 (blackLeaf 10) (blackLeaf 30)

/-- Fig. 10 & Table 5 verification: deleting root `15` replaces it with predecessor `10`, produces
`dbNil`, and rebalances to `B(10, nil, R(30))` in `1` transfer step plus root clearance,
preserving `IsRedBlackTree` and reducing black-height from `3` to `2`. -/
theorem fig10_table5_sound :
    IsRedBlackTree fig10Tree ∧
      symbolicDelete 15 fig10Tree = .node .black 10 blackNil (redLeaf 30) ∧
      IsRedBlackTree (symbolicDelete 15 fig10Tree) ∧
      HasBlackHeight (symbolicDelete 15 fig10Tree) 2 ∧
      removeDBSteps (bstDeleteRaw 15 fig10Tree) = 1 := by
  have hsub : IsRBSubtree fig10Tree 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 10)
      (isRBSubtree_blackLeaf 30) (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree fig10Tree := isRedBlackTree_of_isRBSubtree hsub rfl
  have hrf : RotationFreeDB (bstDeleteRaw 15 fig10Tree) := by
    refine rotationFreeDB_node.mpr ⟨rotationFreeDB_nil .doubleBlack,
      rotationFreeDB_of_dbCount_eq_zero rfl, fun _ => ?_, (fun h => by cases h)⟩
    exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨h, hh, hv, _⟩ := bstDeleteRaw_spec hrb0 15
  have hh3 : h = 3 := hasBlackHeight_unique hh hsub.hasBlackHeight
  subst hh3
  obtain ⟨hrb1, hbh1⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  exact ⟨hrb0, rfl, hrb1, hbh1, rfl⟩

/-! ### Non-degenerate multi-step upward propagation witness -/

/-- A 7-node height-3 valid red-black tree in which deleting black leaf `1` propagates `DB` across
two consecutive black levels (`removeDBSteps = 2`) before reaching the root. -/
@[expose] def multiStepTree : RBTree ℕ :=
  .node .black 4
    (.node .black 2 (blackLeaf 1) (blackLeaf 3))
    (.node .black 6 (blackLeaf 5) (blackLeaf 7))

/-- Joint non-vacuity witness for `isRedBlackTree_symbolicDelete_iff` and
`isRedBlackTree_doubleBlackRemoval_of_rotationFree` with genuine multi-level upward `DB`
propagation (`removeDBSteps = 2`). -/
theorem nonvacuity_multiStep_rotationFree :
    IsRedBlackTree multiStepTree ∧
      RotationFreeDB (bstDeleteRaw 1 multiStepTree) ∧
      IsRedBlackTree (symbolicDelete 1 multiStepTree) ∧
      HasBlackHeight (symbolicDelete 1 multiStepTree) 3 ∧
      removeDBSteps (bstDeleteRaw 1 multiStepTree) = 2 := by
  have hl : IsRBSubtree (.node .black 2 (blackLeaf 1) (blackLeaf 3)) 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 1) (isRBSubtree_blackLeaf 3)
      (fun h => by cases h) (by decide) (by decide)
  have hr : IsRBSubtree (.node .black 6 (blackLeaf 5) (blackLeaf 7)) 3 :=
    isRBSubtree_node_mk Color.isStandard_black (isRBSubtree_blackLeaf 5) (isRBSubtree_blackLeaf 7)
      (fun h => by cases h) (by decide) (by decide)
  have hsub : IsRBSubtree multiStepTree 4 :=
    isRBSubtree_node_mk Color.isStandard_black hl hr (fun h => by cases h) (by decide) (by decide)
  have hrb0 : IsRedBlackTree multiStepTree := isRedBlackTree_of_isRBSubtree hsub rfl
  have hrf : RotationFreeDB (bstDeleteRaw 1 multiStepTree) := by
    refine rotationFreeDB_node.mpr ⟨?_, rotationFreeDB_of_dbCount_eq_zero rfl, fun _ => ?_,
      (fun h => by cases h)⟩
    · refine rotationFreeDB_node.mpr ⟨rotationFreeDB_nil .doubleBlack,
        rotationFreeDB_of_dbCount_eq_zero rfl, fun _ => ?_, (fun h => by cases h)⟩
      exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
    · exact hasBlackSiblingWithBlackChildren_node.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨h, hh, hv, _⟩ := bstDeleteRaw_spec hrb0 1
  have hh4 : h = 4 := hasBlackHeight_unique hh hsub.hasBlackHeight
  subst hh4
  obtain ⟨hrb1, hbh1⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  exact ⟨hrb0, hrf, hrb1, hbh1, rfl⟩

end RBTree

end Papers.arxiv_2312_07566
