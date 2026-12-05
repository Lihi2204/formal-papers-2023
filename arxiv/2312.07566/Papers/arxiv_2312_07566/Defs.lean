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

public import Mathlib.Data.Tree.Basic
public import CslibFrontier.DataStructure.SearchTree.Basic

/-!
# Core Definitions for Symbolic-Arithmetic Double-Black Removal

This module defines the symbolic color domain (`R`, `B`, `DB`), the six symbolic-arithmetic
operations of Section 3.1 (Eq. (1)–(6)), and extended red-black trees carrying colors on both
internal nodes and external null leaves, reusing `BinaryTree` from Mathlib and
`Cslib.DataStructure.SearchTree.{elements, Ordered}` from `CslibFrontier`.

## Main definitions

* `Color`: node color (`red`, `black`, `doubleBlack`), with `blackWeight`, `add`, `sub`,
  `addBlack`, and `subBlack` matching Section 3.1, Eq. (1)–(6) of `arXiv:2312.07566`.
* `RBTree`: binary tree with colored internal nodes and colored external null leaves, with
  projection `toBinaryTree` into `BinaryTree`.
* `IsRedBlackTree`: the seven red-black tree invariants (a)–(g) of Section 2.1.
* `ValidDBState`: well-formed intermediate tree state during double-black removal.

## Source correspondence

Corresponds to Section 2.1 (`paper.md:38-51`) and Section 3.1 (`paper.md:75-103`) of
`arXiv:2312.07566`.
-/

public section

namespace Papers.arxiv_2312_07566

open Cslib.DataStructure.SearchTree

/-- Symbolic node colors used in Section 1 and Section 3.1 of `arXiv:2312.07566`:
`red` (`R`), `black` (`B`), and `doubleBlack` (`DB`). -/
inductive Color : Type
  | red
  | black
  | doubleBlack
  deriving DecidableEq, Repr

namespace Color

/-- A standard red-black tree color (either `red` or `black`, Section 2.1(a)). -/
@[expose] def isStandard : Color → Prop
  | .red => True
  | .black => True
  | .doubleBlack => False

instance instDecidablePredIsStandard : DecidablePred isStandard
  | .red => isTrue trivial
  | .black => isTrue trivial
  | .doubleBlack => isFalse id

@[simp] theorem isStandard_red : isStandard .red := trivial

@[simp] theorem isStandard_black : isStandard .black := trivial

@[simp] theorem not_isStandard_doubleBlack : ¬ isStandard .doubleBlack := id

/-- Characterization of standard colors as `c = .red ∨ c = .black`. -/
theorem isStandard_iff {c : Color} : c.isStandard ↔ c = .red ∨ c = .black := by
  cases c <;> simp [isStandard]

/-- Characterization of standard colors as `c ≠ .doubleBlack`. -/
theorem isStandard_iff_ne_doubleBlack {c : Color} : c.isStandard ↔ c ≠ .doubleBlack := by
  cases c <;> simp [isStandard]

/-- Black-height contribution of a color: `red ↦ 0`, `black ↦ 1`, `doubleBlack ↦ 2`. -/
@[expose] def blackWeight : Color → ℕ
  | .red => 0
  | .black => 1
  | .doubleBlack => 2

@[simp] theorem blackWeight_red : blackWeight .red = 0 := rfl

@[simp] theorem blackWeight_black : blackWeight .black = 1 := rfl

@[simp] theorem blackWeight_doubleBlack : blackWeight .doubleBlack = 2 := rfl

/-- Binary symbolic color addition from Section 3.1, Eq. (1), (4), (5), including the symmetric
forms `B + R = B` (Section 4.1) and `DB + R = B` (Table 4, Step 3). -/
@[expose] def add : Color → Color → Option Color
  | .black, .black => some .doubleBlack
  | .red, .black => some .black
  | .black, .red => some .black
  | .red, .doubleBlack => some .black
  | .doubleBlack, .red => some .black
  | _, _ => none

/-- Binary symbolic color subtraction from Section 3.1, Eq. (2), (3), (6). -/
@[expose] def sub : Color → Color → Option Color
  | .doubleBlack, .black => some .black
  | .black, .black => some .red
  | .red, .black => some .black
  | _, _ => none

/-- Symbolic addition of one black color (`+ B`): `R + B = B` (Eq. (4)) and `B + B = DB` (Eq. (1)).
Returns `none` on `doubleBlack`, where no rule is specified in Eq. (1)–(6). -/
@[expose] def addBlack (c : Color) : Option Color :=
  add c .black

/-- Symbolic subtraction of one black color (`- B`): `DB - B = B` (Eq. (2)),
`B - B = R` (Eq. (3)), and `R - B = B` (Eq. (6)). -/
@[expose] def subBlack : Color → Color
  | .doubleBlack => .black
  | .black => .red
  | .red => .black

@[simp] theorem addBlack_red : addBlack .red = some .black := rfl

@[simp] theorem addBlack_black : addBlack .black = some .doubleBlack := rfl

@[simp] theorem addBlack_doubleBlack : addBlack .doubleBlack = none := rfl

@[simp] theorem subBlack_doubleBlack : subBlack .doubleBlack = .black := rfl

@[simp] theorem subBlack_black : subBlack .black = .red := rfl

@[simp] theorem subBlack_red : subBlack .red = .black := rfl

theorem sub_black_eq_some_subBlack (c : Color) : sub c .black = some (subBlack c) := by
  cases c <;> rfl

/-- Apply `+ B` to a color, leaving `doubleBlack` unchanged as an internal totalized helper. -/
@[expose] def addBlackOrKeep : Color → Color
  | .red => .black
  | .black => .doubleBlack
  | .doubleBlack => .doubleBlack

@[simp] theorem addBlackOrKeep_red : addBlackOrKeep .red = .black := rfl

@[simp] theorem addBlackOrKeep_black : addBlackOrKeep .black = .doubleBlack := rfl

@[simp] theorem addBlackOrKeep_doubleBlack : addBlackOrKeep .doubleBlack = .doubleBlack := rfl

theorem addBlack_eq_some_addBlackOrKeep {c : Color} (hc : c.isStandard) :
    c.addBlack = some c.addBlackOrKeep := by
  cases c with
  | red => rfl
  | black => rfl
  | doubleBlack => exact hc.elim

end Color

universe u

/-- An extended red-black tree with keys of type `α` at internal nodes and symbolic colors
(`red`, `black`, `doubleBlack`) on both internal nodes and external null leaves. -/
inductive RBTree (α : Type u) : Type u
  | nil (color : Color) : RBTree α
  | node (color : Color) (key : α) (left right : RBTree α) : RBTree α
  deriving DecidableEq, Repr

namespace RBTree

variable {α : Type u}

instance instInhabited : Inhabited (RBTree α) :=
  ⟨.nil .black⟩

/-- Standard black external null leaf (`NULL-LEAF`, Section 1 & Section 2.1(c)). -/
abbrev blackNil : RBTree α :=
  .nil .black

/-- Double-black external null leaf (`DB NULL`, Section 1 & Tables 1–5). -/
abbrev dbNil : RBTree α :=
  .nil .doubleBlack

/-- Erase colors to obtain the underlying Mathlib `BinaryTree α`. -/
@[expose] def toBinaryTree : RBTree α → BinaryTree α
  | .nil _ => .nil
  | .node _ k l r => .node k l.toBinaryTree r.toBinaryTree

@[simp] theorem toBinaryTree_nil (c : Color) :
    (RBTree.nil c : RBTree α).toBinaryTree = .nil := rfl

@[simp] theorem toBinaryTree_node (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).toBinaryTree = .node k l.toBinaryTree r.toBinaryTree := rfl

/-- Two extended red-black trees have the same shape and keys (differing at most in colors). -/
@[expose] def sameShape (t₁ t₂ : RBTree α) : Prop :=
  t₁.toBinaryTree = t₂.toBinaryTree

theorem sameShape_iff {t₁ t₂ : RBTree α} :
    t₁.sameShape t₂ ↔ t₁.toBinaryTree = t₂.toBinaryTree := Iff.rfl

theorem sameShape_refl (t : RBTree α) : t.sameShape t := rfl

theorem sameShape_symm {t₁ t₂ : RBTree α} (h : t₁.sameShape t₂) : t₂.sameShape t₁ := h.symm

theorem sameShape_trans {t₁ t₂ t₃ : RBTree α} (h₁ : t₁.sameShape t₂) (h₂ : t₂.sameShape t₃) :
    t₁.sameShape t₃ := h₁.trans h₂

/-- The finite set of keys stored in `t`, delegated to `Cslib.DataStructure.SearchTree.elements`. -/
@[expose] def elements [LinearOrder α] (t : RBTree α) : Finset α :=
  Cslib.DataStructure.SearchTree.elements t.toBinaryTree

@[simp] theorem elements_nil [LinearOrder α] (c : Color) :
    (RBTree.nil c : RBTree α).elements = ∅ := rfl

@[simp] theorem elements_node [LinearOrder α] (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).elements = insert k (l.elements ∪ r.elements) := rfl

theorem elements_eq_of_sameShape [LinearOrder α] {t₁ t₂ : RBTree α} (h : t₁.sameShape t₂) :
    t₁.elements = t₂.elements := by
  simp only [elements, sameShape] at h ⊢
  rw [h]

/-- Color at the root of a tree (whether internal node or external leaf). -/
@[expose] def rootColor : RBTree α → Color
  | .nil c => c
  | .node c _ _ _ => c

@[simp] theorem rootColor_nil (c : Color) : (RBTree.nil c : RBTree α).rootColor = c := rfl

@[simp] theorem rootColor_node (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).rootColor = c := rfl

/-- Replace the color at the root of a tree without modifying its shape, keys, or subtrees. -/
@[expose] def setRootColor (c : Color) : RBTree α → RBTree α
  | .nil _ => .nil c
  | .node _ k l r => .node c k l r

/-- Apply a color transformation to the root of a tree without modifying shape or subtrees. -/
@[expose] def mapRootColor (f : Color → Color) : RBTree α → RBTree α
  | .nil c => .nil (f c)
  | .node c k l r => .node (f c) k l r

@[simp] theorem setRootColor_nil (c c₀ : Color) :
    (RBTree.nil c₀ : RBTree α).setRootColor c = .nil c := rfl

@[simp] theorem setRootColor_node (c c₀ : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c₀ k l r).setRootColor c = .node c k l r := rfl

@[simp] theorem mapRootColor_nil (f : Color → Color) (c : Color) :
    (RBTree.nil c : RBTree α).mapRootColor f = .nil (f c) := rfl

@[simp] theorem mapRootColor_node (f : Color → Color) (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).mapRootColor f = .node (f c) k l r := rfl

@[simp] theorem rootColor_setRootColor (c : Color) (t : RBTree α) :
    (t.setRootColor c).rootColor = c := by
  cases t <;> rfl

@[simp] theorem rootColor_mapRootColor (f : Color → Color) (t : RBTree α) :
    (t.mapRootColor f).rootColor = f t.rootColor := by
  cases t <;> rfl

@[simp] theorem toBinaryTree_setRootColor (c : Color) (t : RBTree α) :
    (t.setRootColor c).toBinaryTree = t.toBinaryTree := by
  cases t <;> rfl

@[simp] theorem toBinaryTree_mapRootColor (f : Color → Color) (t : RBTree α) :
    (t.mapRootColor f).toBinaryTree = t.toBinaryTree := by
  cases t <;> rfl

/-- Count of double-black nodes (both internal nodes and external leaves) in a tree. -/
@[expose] def dbCount : RBTree α → ℕ
  | .nil c => if c = .doubleBlack then 1 else 0
  | .node c _ l r => (if c = .doubleBlack then 1 else 0) + l.dbCount + r.dbCount

@[simp] theorem dbCount_nil (c : Color) :
    (RBTree.nil c : RBTree α).dbCount = if c = .doubleBlack then 1 else 0 := rfl

@[simp] theorem dbCount_node (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).dbCount =
      (if c = .doubleBlack then 1 else 0) + l.dbCount + r.dbCount := rfl

/-- List of black-weight sums along all root-to-leaf paths of `t`. -/
@[expose] def pathBlackWeights : RBTree α → List ℕ
  | .nil c => [c.blackWeight]
  | .node c _ l r =>
      (l.pathBlackWeights ++ r.pathBlackWeights).map (· + c.blackWeight)

@[simp] theorem pathBlackWeights_nil (c : Color) :
    (RBTree.nil c : RBTree α).pathBlackWeights = [c.blackWeight] := rfl

@[simp] theorem pathBlackWeights_node (c : Color) (k : α) (l r : RBTree α) :
    (RBTree.node c k l r).pathBlackWeights =
      (l.pathBlackWeights ++ r.pathBlackWeights).map (· + c.blackWeight) := rfl

theorem pathBlackWeights_ne_nil (t : RBTree α) : t.pathBlackWeights ≠ [] := by
  induction t with
  | nil c => simp
  | node c k l r il ir =>
    simp only [pathBlackWeights_node, ne_eq, List.map_eq_nil_iff, List.append_eq_nil_iff]
    intro h
    exact il h.1

/-- Section 2.1(a): Every node (internal or external leaf) is either red or black (no `DB`). -/
def AllStandard : RBTree α → Prop
  | .nil c => c.isStandard
  | .node c _ l r => c.isStandard ∧ AllStandard l ∧ AllStandard r

@[simp] theorem allStandard_nil (c : Color) :
    AllStandard (RBTree.nil c : RBTree α) ↔ c.isStandard := Iff.rfl

theorem allStandard_node {c : Color} {k : α} {l r : RBTree α} :
    AllStandard (.node c k l r) ↔ c.isStandard ∧ AllStandard l ∧ AllStandard r := Iff.rfl

/-- A tree has no double-black nodes if and only if every node has a standard color. -/
theorem allStandard_iff_dbCount_eq_zero {t : RBTree α} :
    AllStandard t ↔ t.dbCount = 0 := by
  induction t with
  | nil c =>
    cases c <;> simp [AllStandard]
  | node c k l r il ir =>
    simp only [allStandard_node, il, ir, dbCount_node, Color.isStandard_iff_ne_doubleBlack]
    cases c <;> simp [Nat.add_eq_zero_iff]

theorem rootColor_isStandard_of_allStandard {t : RBTree α} (h : AllStandard t) :
    t.rootColor.isStandard := by
  cases t with
  | nil c => exact h
  | node c _ _ _ => exact h.1

/-- Section 2.1(b): The root node is black. -/
def RootBlack (t : RBTree α) : Prop :=
  t.rootColor = .black

theorem rootBlack_iff {t : RBTree α} : RootBlack t ↔ t.rootColor = .black := Iff.rfl

/-- Section 2.1(c): Every external leaf node is black. -/
def AllLeavesBlack : RBTree α → Prop
  | .nil c => c = .black
  | .node _ _ l r => AllLeavesBlack l ∧ AllLeavesBlack r

@[simp] theorem allLeavesBlack_nil (c : Color) :
    AllLeavesBlack (RBTree.nil c : RBTree α) ↔ c = .black := Iff.rfl

theorem allLeavesBlack_node {c : Color} {k : α} {l r : RBTree α} :
    AllLeavesBlack (.node c k l r) ↔ AllLeavesBlack l ∧ AllLeavesBlack r := Iff.rfl

/-- Weakened leaf invariant during deletion: every external leaf is either black or double-black
(never red). -/
def LeavesBlackOrDB : RBTree α → Prop
  | .nil c => c = .black ∨ c = .doubleBlack
  | .node _ _ l r => LeavesBlackOrDB l ∧ LeavesBlackOrDB r

@[simp] theorem leavesBlackOrDB_nil (c : Color) :
    LeavesBlackOrDB (RBTree.nil c : RBTree α) ↔ c = .black ∨ c = .doubleBlack := Iff.rfl

theorem leavesBlackOrDB_node {c : Color} {k : α} {l r : RBTree α} :
    LeavesBlackOrDB (.node c k l r) ↔ LeavesBlackOrDB l ∧ LeavesBlackOrDB r := Iff.rfl

theorem leavesBlackOrDB_of_allLeavesBlack {t : RBTree α} (h : AllLeavesBlack t) :
    LeavesBlackOrDB t := by
  induction t with
  | nil c => exact Or.inl h
  | node _ _ _ _ il ir => exact ⟨il h.1, ir h.2⟩

theorem allLeavesBlack_of_leavesBlackOrDB_of_allStandard {t : RBTree α}
    (hl : LeavesBlackOrDB t) (hs : AllStandard t) : AllLeavesBlack t := by
  induction t with
  | nil c =>
    cases c with
    | red => simp only [leavesBlackOrDB_nil, reduceCtorEq, or_self] at hl
    | black => rfl
    | doubleBlack => exact hs.elim
  | node _ _ _ _ il ir =>
    exact ⟨il hl.1 hs.2.1, ir hl.2 hs.2.2⟩

/-- Section 2.1(d): The children of every red node are black. -/
def RedChildrenBlack : RBTree α → Prop
  | .nil _ => True
  | .node c _ l r =>
      (c = .red → l.rootColor = .black ∧ r.rootColor = .black) ∧
      RedChildrenBlack l ∧ RedChildrenBlack r

@[simp] theorem redChildrenBlack_nil (c : Color) :
    RedChildrenBlack (RBTree.nil c : RBTree α) := trivial

theorem redChildrenBlack_node {c : Color} {k : α} {l r : RBTree α} :
    RedChildrenBlack (.node c k l r) ↔
      (c = .red → l.rootColor = .black ∧ r.rootColor = .black) ∧
      RedChildrenBlack l ∧ RedChildrenBlack r := Iff.rfl

/-- Section 2.1(f): No two adjacent (parent-child) nodes are both red. -/
def NoConsecutiveRed : RBTree α → Prop
  | .nil _ => True
  | .node c _ l r =>
      (c = .red → l.rootColor ≠ .red ∧ r.rootColor ≠ .red) ∧
      NoConsecutiveRed l ∧ NoConsecutiveRed r

@[simp] theorem noConsecutiveRed_nil (c : Color) :
    NoConsecutiveRed (RBTree.nil c : RBTree α) := trivial

theorem noConsecutiveRed_node {c : Color} {k : α} {l r : RBTree α} :
    NoConsecutiveRed (.node c k l r) ↔
      (c = .red → l.rootColor ≠ .red ∧ r.rootColor ≠ .red) ∧
      NoConsecutiveRed l ∧ NoConsecutiveRed r := Iff.rfl

/-- Section 2.1(d) implies Section 2.1(f) unconditionally. -/
theorem noConsecutiveRed_of_redChildrenBlack {t : RBTree α} (h : RedChildrenBlack t) :
    NoConsecutiveRed t := by
  induction t with
  | nil _ => trivial
  | node c k l r il ir =>
    refine ⟨fun hc => ?_, il h.2.1, ir h.2.2⟩
    obtain ⟨hl, hr⟩ := h.1 hc
    exact ⟨by simp [hl], by simp [hr]⟩

/-- On any standard red/black tree (Section 2.1(a)), properties (d) and (f) are equivalent. -/
theorem redChildrenBlack_iff_noConsecutiveRed {t : RBTree α} (hs : AllStandard t) :
    RedChildrenBlack t ↔ NoConsecutiveRed t := by
  refine ⟨noConsecutiveRed_of_redChildrenBlack, fun h => ?_⟩
  induction t with
  | nil _ => trivial
  | node c k l r il ir =>
    obtain ⟨_, hsl, hsr⟩ := hs
    refine ⟨fun hc => ?_, il hsl h.2.1, ir hsr h.2.2⟩
    obtain ⟨hl, hr⟩ := h.1 hc
    have hcl := (Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hsl)).resolve_left hl
    have hcr := (Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hsr)).resolve_left hr
    exact ⟨hcl, hcr⟩

/-- Exact black-height relation (counting black leaves as weight `1`, black internal nodes as `1`,
red nodes as `0`, and double-black nodes/leaves as `2`). -/
inductive HasBlackHeight : RBTree α → ℕ → Prop
  | nil (c : Color) : HasBlackHeight (.nil c) c.blackWeight
  | node {c : Color} {k : α} {l r : RBTree α} {h : ℕ}
      (hl : HasBlackHeight l h) (hr : HasBlackHeight r h) :
      HasBlackHeight (.node c k l r) (h + c.blackWeight)

/-- Section 2.1(e): All simple paths from every node to descendant leaves carry equal black
weight. -/
def BlackBalanced (t : RBTree α) : Prop :=
  ∃ h : ℕ, HasBlackHeight t h

theorem blackBalanced_iff {t : RBTree α} : BlackBalanced t ↔ ∃ h : ℕ, HasBlackHeight t h :=
  Iff.rfl

theorem hasBlackHeight_nil_iff {c : Color} {h : ℕ} :
    HasBlackHeight (RBTree.nil c : RBTree α) h ↔ h = c.blackWeight := by
  constructor
  · intro hb; cases hb; rfl
  · rintro rfl; exact HasBlackHeight.nil c

theorem hasBlackHeight_node_iff {c : Color} {k : α} {l r : RBTree α} {h : ℕ} :
    HasBlackHeight (.node c k l r) h ↔
      ∃ h' : ℕ, HasBlackHeight l h' ∧ HasBlackHeight r h' ∧ h = h' + c.blackWeight := by
  constructor
  · intro hb
    cases hb with
    | node hl hr => exact ⟨_, hl, hr, rfl⟩
  · rintro ⟨h', hl, hr, rfl⟩
    exact HasBlackHeight.node hl hr

theorem hasBlackHeight_unique {t : RBTree α} {h₁ h₂ : ℕ}
    (h₁' : HasBlackHeight t h₁) (h₂' : HasBlackHeight t h₂) : h₁ = h₂ := by
  induction h₁' generalizing h₂ with
  | nil c =>
    cases h₂'
    rfl
  | node hl hr il _ =>
    cases h₂' with
    | node hl₂ _ =>
      rw [il hl₂]

/-- `HasBlackHeight t h` is equivalent to every root-to-leaf path in `t` having total black weight
`h`. -/
theorem hasBlackHeight_iff_mem_pathBlackWeights {t : RBTree α} {h : ℕ} :
    HasBlackHeight t h ↔ ∀ w ∈ t.pathBlackWeights, w = h := by
  induction t generalizing h with
  | nil c =>
    constructor
    · intro hb
      cases hb
      simp
    · intro hw
      have hc : c.blackWeight = h := hw c.blackWeight (by simp)
      subst hc
      exact HasBlackHeight.nil c
  | node c k l r il ir =>
    constructor
    · intro hb
      cases hb with
      | node hl hr =>
        intro w hw
        simp only [pathBlackWeights_node, List.mem_map, List.mem_append] at hw
        obtain ⟨w', hw' | hw', rfl⟩ := hw
        · rw [il.mp hl w' hw']
        · rw [ir.mp hr w' hw']
    · intro hw
      have hne : l.pathBlackWeights ≠ [] := pathBlackWeights_ne_nil l
      obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil l.pathBlackWeights hne
      have hw₀_eq : w₀ + c.blackWeight = h :=
        hw (w₀ + c.blackWeight) (by simp [List.mem_map, hw₀])
      have hl : HasBlackHeight l w₀ := il.mpr fun w hw' => by
        have h1 : w + c.blackWeight = h := hw (w + c.blackWeight) (by simp [List.mem_map, hw'])
        omega
      have hr : HasBlackHeight r w₀ := ir.mpr fun w hw' => by
        have h1 : w + c.blackWeight = h := hw (w + c.blackWeight) (by simp [List.mem_map, hw'])
        omega
      rw [← hw₀_eq]
      exact HasBlackHeight.node hl hr

theorem hasBlackHeight_ge_rootWeight {t : RBTree α} {h : ℕ} (hb : HasBlackHeight t h) :
    t.rootColor.blackWeight ≤ h := by
  cases hb with
  | nil c => exact le_rfl
  | node _ _ => exact Nat.le_add_left _ _

theorem hasBlackHeight_pos_of_leavesBlackOrDB {t : RBTree α} {h : ℕ}
    (hb : HasBlackHeight t h) (hl : LeavesBlackOrDB t) : 1 ≤ h := by
  induction hb with
  | nil c =>
    rcases hl with rfl | rfl <;> decide
  | node hbl _ il _ =>
    have := il hl.1
    omega

theorem hasBlackHeight_ge_two_of_rootColor_doubleBlack {t : RBTree α} {h : ℕ}
    (hb : HasBlackHeight t h) (hdb : t.rootColor = .doubleBlack) : 2 ≤ h := by
  have := hasBlackHeight_ge_rootWeight hb
  rw [hdb] at this
  exact this

/-- Changing only the root color shifts the black-height by the exact difference in root weights. -/
theorem hasBlackHeight_setRootColor {t : RBTree α} {h : ℕ} (c : Color)
    (hb : HasBlackHeight t h) :
    HasBlackHeight (t.setRootColor c) (h - t.rootColor.blackWeight + c.blackWeight) := by
  cases hb with
  | nil c₀ =>
    simp only [setRootColor_nil, rootColor_nil, Nat.sub_self, Nat.zero_add]
    exact HasBlackHeight.nil c
  | node hl hr =>
    simp only [setRootColor_node, rootColor_node, Nat.add_sub_cancel]
    exact HasBlackHeight.node hl hr

/-- Section 2.1(g): The tree satisfies the strict binary search tree invariant, defined directly
via `Cslib.DataStructure.SearchTree.Ordered`. -/
def IsBST [LinearOrder α] (t : RBTree α) : Prop :=
  Cslib.DataStructure.SearchTree.Ordered t.toBinaryTree

theorem isBST_iff [LinearOrder α] {t : RBTree α} :
    IsBST t ↔ Cslib.DataStructure.SearchTree.Ordered t.toBinaryTree := Iff.rfl

@[simp] theorem isBST_nil [LinearOrder α] (c : Color) :
    IsBST (RBTree.nil c : RBTree α) := trivial

theorem isBST_node [LinearOrder α] {c : Color} {k : α} {l r : RBTree α} :
    IsBST (.node c k l r) ↔
      IsBST l ∧ IsBST r ∧ (∀ x ∈ l.elements, x < k) ∧ (∀ x ∈ r.elements, k < x) := Iff.rfl

theorem isBST_of_sameShape [LinearOrder α] {t₁ t₂ : RBTree α} (h : t₁.sameShape t₂)
    (hb : IsBST t₁) : IsBST t₂ := by
  simp only [IsBST, sameShape] at h hb ⊢
  rwa [← h]

theorem isBST_notMem_union [LinearOrder α] {c : Color} {k : α} {l r : RBTree α}
    (hb : IsBST (.node c k l r)) : k ∉ l.elements ∪ r.elements :=
  Cslib.DataStructure.SearchTree.Ordered.notMem_elements_union hb

/-- Full Red-Black Tree specification collecting all seven properties (a)–(g) from Section 2.1
(`paper.md:38-47`) of `arXiv:2312.07566`. -/
structure IsRedBlackTree [LinearOrder α] (t : RBTree α) : Prop where
  /-- Property 2.1(a): every node is either red or black. -/
  allStandard : AllStandard t
  /-- Property 2.1(b): the root node is black. -/
  rootBlack : RootBlack t
  /-- Property 2.1(c): every leaf node is black. -/
  allLeavesBlack : AllLeavesBlack t
  /-- Property 2.1(d): children of every red node are black. -/
  redChildrenBlack : RedChildrenBlack t
  /-- Property 2.1(e): equal black height along every root-to-leaf path. -/
  blackBalanced : BlackBalanced t
  /-- Property 2.1(f): no two consecutive nodes are red. -/
  noConsecutiveRed : NoConsecutiveRed t
  /-- Property 2.1(g): strict binary search tree ordering. -/
  isBST : IsBST t

/-- Intermediate extended tree state during double-black removal: black-balanced of height `h`
(counting `DB` as weight `2`), no consecutive red nodes, leaves black or `DB`, at most one `DB`
node, root non-red, and strict BST ordering. -/
structure ValidDBState [LinearOrder α] (t : RBTree α) (h : ℕ) : Prop where
  /-- External leaves are black or double-black (never red). -/
  leavesBlackOrDB : LeavesBlackOrDB t
  /-- No two adjacent nodes are red. -/
  noConsecutiveRed : NoConsecutiveRed t
  /-- Uniform black-height `h` counting `DB` as weight `2`. -/
  hasBlackHeight : HasBlackHeight t h
  /-- At most one double-black node occurs in the tree. -/
  dbCount_le_one : t.dbCount ≤ 1
  /-- Root is black or double-black (not red). -/
  root_ne_red : t.rootColor ≠ .red
  /-- Strict binary search tree ordering. -/
  isBST : IsBST t

/-- Every valid red-black tree is a `ValidDBState` with `dbCount = 0`. -/
theorem IsRedBlackTree.toValidDBState [LinearOrder α] {t : RBTree α}
    (ht : IsRedBlackTree t) : ∃ h, ValidDBState t h ∧ t.dbCount = 0 := by
  obtain ⟨h, hh⟩ := ht.blackBalanced
  have hdb : t.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp ht.allStandard
  refine ⟨h, ⟨leavesBlackOrDB_of_allLeavesBlack ht.allLeavesBlack, ht.noConsecutiveRed, hh,
    by omega, ?_, ht.isBST⟩, hdb⟩
  rw [ht.rootBlack]
  decide

/-- Any `ValidDBState` with `dbCount = 0` is a valid red-black tree. -/
theorem ValidDBState.toIsRedBlackTree [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : ValidDBState t h) (hdb : t.dbCount = 0) : IsRedBlackTree t := by
  have hstd : AllStandard t := allStandard_iff_dbCount_eq_zero.mpr hdb
  have hroot : RootBlack t := by
    have hr := Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hstd)
    exact hr.resolve_left ht.root_ne_red
  exact
    { allStandard := hstd
      rootBlack := hroot
      allLeavesBlack := allLeavesBlack_of_leavesBlackOrDB_of_allStandard ht.leavesBlackOrDB hstd
      redChildrenBlack := (redChildrenBlack_iff_noConsecutiveRed hstd).mpr ht.noConsecutiveRed
      blackBalanced := ⟨h, ht.hasBlackHeight⟩
      noConsecutiveRed := ht.noConsecutiveRed
      isBST := ht.isBST }

/-- Subtree red-black tree invariants (all properties of Section 2.1 except `RootBlack`). -/
structure IsRBSubtree [LinearOrder α] (t : RBTree α) (h : ℕ) : Prop where
  /-- Every node in the subtree is red or black. -/
  allStandard : AllStandard t
  /-- Every external leaf in the subtree is black. -/
  allLeavesBlack : AllLeavesBlack t
  /-- No two adjacent nodes in the subtree are red. -/
  noConsecutiveRed : NoConsecutiveRed t
  /-- Uniform black-height `h`. -/
  hasBlackHeight : HasBlackHeight t h
  /-- Strict binary search tree ordering. -/
  isBST : IsBST t

/-- Extended subtree invariants during deletion (all properties of `ValidDBState` except
`root_ne_red`). -/
structure IsDBSubtree [LinearOrder α] (t : RBTree α) (h : ℕ) : Prop where
  /-- Every external leaf is black or double-black. -/
  leavesBlackOrDB : LeavesBlackOrDB t
  /-- No two adjacent nodes are red. -/
  noConsecutiveRed : NoConsecutiveRed t
  /-- Uniform black-height `h` counting `DB` as weight `2`. -/
  hasBlackHeight : HasBlackHeight t h
  /-- At most one double-black node in the subtree. -/
  dbCount_le_one : t.dbCount ≤ 1
  /-- Strict binary search tree ordering. -/
  isBST : IsBST t

/-- Every `IsRBSubtree` is an `IsDBSubtree` with `dbCount = 0`. -/
theorem IsRBSubtree.toIsDBSubtree [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : IsRBSubtree t h) : IsDBSubtree t h ∧ t.dbCount = 0 := by
  have hdb : t.dbCount = 0 := allStandard_iff_dbCount_eq_zero.mp ht.allStandard
  exact ⟨⟨leavesBlackOrDB_of_allLeavesBlack ht.allLeavesBlack, ht.noConsecutiveRed,
    ht.hasBlackHeight, by omega, ht.isBST⟩, hdb⟩

/-- `IsRedBlackTree t` yields `IsRBSubtree t h` and `RootBlack t` for some `h`. -/
theorem IsRedBlackTree.toIsRBSubtree [LinearOrder α] {t : RBTree α}
    (ht : IsRedBlackTree t) : ∃ h, IsRBSubtree t h ∧ RootBlack t := by
  obtain ⟨h, hh⟩ := blackBalanced_iff.mp ht.blackBalanced
  exact ⟨h, ⟨ht.allStandard, ht.allLeavesBlack, ht.noConsecutiveRed, hh, ht.isBST⟩, ht.rootBlack⟩

end RBTree

end Papers.arxiv_2312_07566
