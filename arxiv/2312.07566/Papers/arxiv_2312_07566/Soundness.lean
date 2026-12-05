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

/-!
# Exact Soundness Characterization of Symbolic Double-Black Removal

This module proves the exact necessary and sufficient conditions under which the symbolic-arithmetic
double-black removal algorithm of `arXiv:2312.07566` (Sections 3, 4.1–4.2) preserves black-height
balance, the no-consecutive-red invariant, and all seven red-black tree properties (a)–(g).

## Main definitions

* `RBTree.HasBlackSiblingWithBlackChildren`: a sibling subtree is an internal black node whose
  two children are both black (the rotation-free push-up condition).
* `RBTree.RotationFreeDB`: every sibling encountered along the upward propagation of `DB` until
  absorption at a red ancestor or termination at the root satisfies
  `HasBlackSiblingWithBlackChildren`.

## Main results

* `RBTree.blackBalanced_symbolicTransferLocal_left_iff`,
  `RBTree.blackBalanced_symbolicTransferLocal_right_iff`: a single local symbolic transfer step
  preserves black-height balance if and only if the sibling is black (failing whenever Eq. (6)
  `red - black = black` is applied to a red sibling).
* `RBTree.noConsecutiveRed_symbolicTransferLocal_left_iff`,
  `RBTree.noConsecutiveRed_symbolicTransferLocal_right_iff`: on a black sibling, a single local
  symbolic transfer step preserves `NoConsecutiveRed` if and only if both children of the sibling
  are black.
* `RBTree.isRedBlackTree_doubleBlackRemoval_of_rotationFree`: sufficiency with exact black-height
  tracking (`h` if absorbed at a red ancestor, `h - 1` if `DB` reaches the root).
* `RBTree.isRedBlackTree_doubleBlackRemoval_iff`: exact biconditional characterization for every
  `ValidDBState t h`.
* `RBTree.isRedBlackTree_symbolicDelete_iff`: exact biconditional characterization for full
  deletion `symbolicDelete x t` on every valid red-black tree `t`.
-/

public section

namespace Papers.arxiv_2312_07566

namespace RBTree

universe u

variable {α : Type u}

/-- A sibling subtree is an internal black node whose two children both have black roots. -/
def HasBlackSiblingWithBlackChildren : RBTree α → Prop
  | .nil _ => False
  | .node c _ l r => c = .black ∧ l.rootColor = .black ∧ r.rootColor = .black

@[simp] theorem not_hasBlackSiblingWithBlackChildren_nil (c : Color) :
    ¬ HasBlackSiblingWithBlackChildren (RBTree.nil c : RBTree α) := id

theorem hasBlackSiblingWithBlackChildren_node {c : Color} {k : α} {l r : RBTree α} :
    HasBlackSiblingWithBlackChildren (.node c k l r) ↔
      c = .black ∧ l.rootColor = .black ∧ r.rootColor = .black := Iff.rfl

/-- Exact rotation-free regime for `doubleBlackRemoval`: at every internal node where `DB`
propagates upward out of one child, the opposite sibling satisfies
`HasBlackSiblingWithBlackChildren`. -/
def RotationFreeDB : RBTree α → Prop
  | .nil _ => True
  | .node _ _ l r =>
      RotationFreeDB l ∧ RotationFreeDB r ∧
      ((removeDBUpward l).rootColor = .doubleBlack → HasBlackSiblingWithBlackChildren r) ∧
      ((removeDBUpward r).rootColor = .doubleBlack → HasBlackSiblingWithBlackChildren l)

@[simp] theorem rotationFreeDB_nil (c : Color) :
    RotationFreeDB (RBTree.nil c : RBTree α) := trivial

theorem rotationFreeDB_node {p : Color} {k : α} {l r : RBTree α} :
    RotationFreeDB (.node p k l r) ↔
      RotationFreeDB l ∧ RotationFreeDB r ∧
      ((removeDBUpward l).rootColor = .doubleBlack → HasBlackSiblingWithBlackChildren r) ∧
      ((removeDBUpward r).rootColor = .doubleBlack → HasBlackSiblingWithBlackChildren l) :=
  Iff.rfl

/-- Every tree with zero double-black nodes vacuously lies in the rotation-free regime. -/
theorem rotationFreeDB_of_dbCount_eq_zero {t : RBTree α} (h : t.dbCount = 0) :
    RotationFreeDB t := by
  induction t with
  | nil c => exact rotationFreeDB_nil c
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
    refine rotationFreeDB_node.mpr ⟨il hl0, ir hr0, ?_, ?_⟩
    · intro hdb
      rw [removeDBUpward_of_dbCount_eq_zero hl0] at hdb
      exact (hln hdb).elim
    · intro hdb
      rw [removeDBUpward_of_dbCount_eq_zero hr0] at hdb
      exact (hrn hdb).elim

/-! ### Helper lemmas on `mapRootColor`, `HasBlackHeight`, and sibling structure -/

private theorem hasBlackHeight_mapRootColor_subBlack {t : RBTree α} {h : ℕ}
    (hb : HasBlackHeight t h) :
    HasBlackHeight (t.mapRootColor Color.subBlack)
      (h - t.rootColor.blackWeight + t.rootColor.subBlack.blackWeight) := by
  cases hb with
  | nil c =>
    simp only [mapRootColor_nil, rootColor_nil, Nat.sub_self, Nat.zero_add]
    exact HasBlackHeight.nil c.subBlack
  | node hl hr =>
    simp only [mapRootColor_node, rootColor_node, Nat.add_sub_cancel]
    exact HasBlackHeight.node hl hr

private theorem blackBalanced_mapRootColor_iff {t : RBTree α} (f : Color → Color) :
    BlackBalanced (t.mapRootColor f) ↔ BlackBalanced t := by
  cases t with
  | nil c =>
    exact ⟨fun _ => blackBalanced_iff.mpr ⟨c.blackWeight, HasBlackHeight.nil c⟩,
      fun _ => blackBalanced_iff.mpr ⟨(f c).blackWeight, HasBlackHeight.nil (f c)⟩⟩
  | node c k l r =>
    constructor
    · intro hb
      obtain ⟨h, hh⟩ := blackBalanced_iff.mp hb
      obtain ⟨h', hl, hr, _⟩ := hasBlackHeight_node_iff.mp hh
      exact blackBalanced_iff.mpr ⟨h' + c.blackWeight, HasBlackHeight.node hl hr⟩
    · intro hb
      obtain ⟨h, hh⟩ := blackBalanced_iff.mp hb
      obtain ⟨h', hl, hr, _⟩ := hasBlackHeight_node_iff.mp hh
      exact blackBalanced_iff.mpr ⟨h' + (f c).blackWeight, HasBlackHeight.node hl hr⟩

/-- In any black-balanced pair `(u, s)` where `u` has root color `DB` and `s` has no `DB`, the
sibling `s` must be an internal node (never a `nil` leaf). -/
theorem sibling_isNode_of_hasBlackHeight {u s : RBTree α} {h : ℕ}
    (hu : HasBlackHeight u h) (hs : HasBlackHeight s h)
    (hudb : u.rootColor = .doubleBlack) (hs0 : s.dbCount = 0) :
    ∃ sc sk sl sr, s = .node sc sk sl sr := by
  have hh2 : 2 ≤ h := hasBlackHeight_ge_two_of_rootColor_doubleBlack hu hudb
  cases s with
  | nil sc =>
    have hstd : sc.isStandard := (allStandard_nil sc).mp (allStandard_iff_dbCount_eq_zero.mpr hs0)
    have hbh : h = sc.blackWeight := hasBlackHeight_nil_iff.mp hs
    cases sc with
    | red => simp at hbh; omega
    | black => simp at hbh; omega
    | doubleBlack => exact hstd.elim
  | node sc sk sl sr =>
    exact ⟨sc, sk, sl, sr, rfl⟩

/-- `removeDBUpward` never turns a non-red root into a red root. -/
theorem rootColor_removeDBUpward_ne_red {t : RBTree α} (h : t.rootColor ≠ .red) :
    (removeDBUpward t).rootColor ≠ .red := by
  cases t with
  | nil c => exact h
  | node p k l r =>
    simp only [removeDBUpward_node, symbolicTransferLocal_node]
    split_ifs
    · exact Color.addBlackOrKeep_ne_red
    · exact h

/-! ### Exact local characterization of `symbolicTransferLocal` -/

private theorem blackBalanced_symbolicTransferLocal_aux {p : Color} {k : α} {u s : RBTree α}
    {h : ℕ} (hu : HasBlackHeight u h) (hs : HasBlackHeight s h)
    (hudb : u.rootColor = .doubleBlack) (hs0 : s.dbCount = 0) :
    (BlackBalanced (.node p.addBlackOrKeep k (u.mapRootColor Color.subBlack)
      (s.mapRootColor Color.subBlack)) ↔ s.rootColor = .black) ∧
    (BlackBalanced (.node p.addBlackOrKeep k (s.mapRootColor Color.subBlack)
      (u.mapRootColor Color.subBlack)) ↔ s.rootColor = .black) := by
  have hh2 : 2 ≤ h := hasBlackHeight_ge_two_of_rootColor_doubleBlack hu hudb
  have hu' : HasBlackHeight (u.mapRootColor Color.subBlack) (h - 1) := by
    have h0 := hasBlackHeight_mapRootColor_subBlack hu
    rw [hudb, Color.blackWeight_doubleBlack, Color.subBlack_doubleBlack,
      Color.blackWeight_black] at h0
    have heq : h - 2 + 1 = h - 1 := by omega
    rwa [heq] at h0
  have hs_std : s.rootColor.isStandard :=
    rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hs0)
  have hs_cases : s.rootColor = .red ∨ s.rootColor = .black := Color.isStandard_iff.mp hs_std
  have hs_black_hb :
      s.rootColor = .black → HasBlackHeight (s.mapRootColor Color.subBlack) (h - 1) := by
    intro hsb
    have h0 := hasBlackHeight_mapRootColor_subBlack hs
    rw [hsb, Color.blackWeight_black, Color.subBlack_black, Color.blackWeight_red,
      Nat.add_zero] at h0
    exact h0
  have hs_red_hb :
      s.rootColor = .red → HasBlackHeight (s.mapRootColor Color.subBlack) (h + 1) := by
    intro hsr
    have h0 := hasBlackHeight_mapRootColor_subBlack hs
    rw [hsr, Color.blackWeight_red, Nat.sub_zero, Color.subBlack_red,
      Color.blackWeight_black] at h0
    exact h0
  constructor
  · constructor
    · intro hbb
      obtain ⟨htot, hht⟩ := blackBalanced_iff.mp hbb
      obtain ⟨hc, hcl, hcr, _⟩ := hasBlackHeight_node_iff.mp hht
      have h1 : hc = h - 1 := hasBlackHeight_unique hcl hu'
      rcases hs_cases with hsr | hsb
      · have h2 : hc = h + 1 := hasBlackHeight_unique hcr (hs_red_hb hsr)
        omega
      · exact hsb
    · intro hsb
      exact blackBalanced_iff.mpr ⟨(h - 1) + p.addBlackOrKeep.blackWeight,
        HasBlackHeight.node hu' (hs_black_hb hsb)⟩
  · constructor
    · intro hbb
      obtain ⟨htot, hht⟩ := blackBalanced_iff.mp hbb
      obtain ⟨hc, hcl, hcr, _⟩ := hasBlackHeight_node_iff.mp hht
      have h1 : hc = h - 1 := hasBlackHeight_unique hcr hu'
      rcases hs_cases with hsr | hsb
      · have h2 : hc = h + 1 := hasBlackHeight_unique hcl (hs_red_hb hsr)
        omega
      · exact hsb
    · intro hsb
      exact blackBalanced_iff.mpr ⟨(h - 1) + p.addBlackOrKeep.blackWeight,
        HasBlackHeight.node (hs_black_hb hsb) hu'⟩

/-- Exact black-height characterization for a local symbolic transfer step with a left `DB` child:
`symbolicTransferLocal` preserves `BlackBalanced` if and only if the right sibling is black. -/
theorem blackBalanced_symbolicTransferLocal_left_iff {p : Color} {k : α} {l r : RBTree α} {h : ℕ}
    (hp : p.isStandard) (hl : HasBlackHeight l h) (hr : HasBlackHeight r h)
    (hldb : l.rootColor = .doubleBlack) (hr0 : r.dbCount = 0) :
    BlackBalanced (symbolicTransferLocal (.node p k l r)) ↔ r.rootColor = .black := by
  have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp
  simp only [symbolicTransferLocal_node, hldb, true_or, hpne, ne_eq, not_false_eq_true, and_self,
    ↓reduceIte]
  exact (blackBalanced_symbolicTransferLocal_aux hl hr hldb hr0).1

/-- Exact black-height characterization for a local symbolic transfer step with a right `DB` child:
`symbolicTransferLocal` preserves `BlackBalanced` if and only if the left sibling is black. -/
theorem blackBalanced_symbolicTransferLocal_right_iff {p : Color} {k : α} {l r : RBTree α} {h : ℕ}
    (hp : p.isStandard) (hl : HasBlackHeight l h) (hr : HasBlackHeight r h)
    (hrdb : r.rootColor = .doubleBlack) (hl0 : l.dbCount = 0) :
    BlackBalanced (symbolicTransferLocal (.node p k l r)) ↔ l.rootColor = .black := by
  have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp
  simp only [symbolicTransferLocal_node, hrdb, or_true, hpne, ne_eq, not_false_eq_true, and_self,
    ↓reduceIte]
  exact (blackBalanced_symbolicTransferLocal_aux hr hl hrdb hl0).2

private theorem noConsecutiveRed_mapRootColor_doubleBlack {u : RBTree α}
    (hu : NoConsecutiveRed u) (hdb : u.rootColor = .doubleBlack) :
    NoConsecutiveRed (u.mapRootColor Color.subBlack) := by
  cases u with
  | nil c => exact noConsecutiveRed_nil c.subBlack
  | node c k l r =>
    simp only [rootColor_node] at hdb
    subst hdb
    obtain ⟨_, hnl, hnr⟩ := noConsecutiveRed_node.mp hu
    exact noConsecutiveRed_node.mpr ⟨(fun h => by cases h), hnl, hnr⟩

/-- Exact no-consecutive-red characterization for a local symbolic transfer step with a left `DB`
child and black right sibling: `NoConsecutiveRed` is preserved if and only if the right sibling
has both children black. -/
theorem noConsecutiveRed_symbolicTransferLocal_left_iff {p : Color} {k : α} {l r : RBTree α}
    {h : ℕ} (hp : p.isStandard) (hl : HasBlackHeight l h) (hr : HasBlackHeight r h)
    (hldb : l.rootColor = .doubleBlack) (hr0 : r.dbCount = 0) (hrb : r.rootColor = .black)
    (hnrl : NoConsecutiveRed l) (hnrr : NoConsecutiveRed r) :
    NoConsecutiveRed (symbolicTransferLocal (.node p k l r)) ↔
      HasBlackSiblingWithBlackChildren r := by
  have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp
  simp only [symbolicTransferLocal_node, hldb, true_or, hpne, ne_eq, not_false_eq_true, and_self,
    ↓reduceIte]
  obtain ⟨sc, sk, sl, sr, rfl⟩ := sibling_isNode_of_hasBlackHeight hl hr hldb hr0
  simp only [rootColor_node] at hrb
  subst hrb
  have hstd := allStandard_iff_dbCount_eq_zero.mpr hr0
  obtain ⟨_, hstd_sl, hstd_sr⟩ := allStandard_node.mp hstd
  obtain ⟨_, hnr_sl, hnr_sr⟩ := noConsecutiveRed_node.mp hnrr
  simp only [mapRootColor_node, Color.subBlack_black, noConsecutiveRed_node,
    hasBlackSiblingWithBlackChildren_node, true_and]
  have hp_nr : p.addBlackOrKeep ≠ .red := Color.addBlackOrKeep_ne_red
  have hl' : NoConsecutiveRed (l.mapRootColor Color.subBlack) :=
    noConsecutiveRed_mapRootColor_doubleBlack hnrl hldb
  constructor
  · intro ⟨_, _, hred_r, _, _⟩
    obtain ⟨hsl_nr, hsr_nr⟩ := hred_r trivial
    exact ⟨(Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hstd_sl)).resolve_left
        hsl_nr,
      (Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hstd_sr)).resolve_left hsr_nr⟩
  · intro ⟨hsl_b, hsr_b⟩
    exact ⟨fun h => (hp_nr h).elim, hl', fun _ => ⟨by simp [hsl_b], by simp [hsr_b]⟩,
      hnr_sl, hnr_sr⟩

/-- Exact no-consecutive-red characterization for a local symbolic transfer step with a right `DB`
child and black left sibling: `NoConsecutiveRed` is preserved if and only if the left sibling
has both children black. -/
theorem noConsecutiveRed_symbolicTransferLocal_right_iff {p : Color} {k : α} {l r : RBTree α}
    {h : ℕ} (hp : p.isStandard) (hl : HasBlackHeight l h) (hr : HasBlackHeight r h)
    (hrdb : r.rootColor = .doubleBlack) (hl0 : l.dbCount = 0) (hlb : l.rootColor = .black)
    (hnrl : NoConsecutiveRed l) (hnrr : NoConsecutiveRed r) :
    NoConsecutiveRed (symbolicTransferLocal (.node p k l r)) ↔
      HasBlackSiblingWithBlackChildren l := by
  have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp
  simp only [symbolicTransferLocal_node, hrdb, or_true, hpne, ne_eq, not_false_eq_true, and_self,
    ↓reduceIte]
  obtain ⟨sc, sk, sl, sr, rfl⟩ := sibling_isNode_of_hasBlackHeight hr hl hrdb hl0
  simp only [rootColor_node] at hlb
  subst hlb
  have hstd := allStandard_iff_dbCount_eq_zero.mpr hl0
  obtain ⟨_, hstd_sl, hstd_sr⟩ := allStandard_node.mp hstd
  obtain ⟨_, hnr_sl, hnr_sr⟩ := noConsecutiveRed_node.mp hnrl
  simp only [mapRootColor_node, Color.subBlack_black, noConsecutiveRed_node,
    hasBlackSiblingWithBlackChildren_node, true_and]
  have hp_nr : p.addBlackOrKeep ≠ .red := Color.addBlackOrKeep_ne_red
  have hr' : NoConsecutiveRed (r.mapRootColor Color.subBlack) :=
    noConsecutiveRed_mapRootColor_doubleBlack hnrr hrdb
  constructor
  · intro ⟨_, ⟨hred_l, _, _⟩, _⟩
    obtain ⟨hsl_nr, hsr_nr⟩ := hred_l trivial
    exact ⟨(Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hstd_sl)).resolve_left
        hsl_nr,
      (Color.isStandard_iff.mp (rootColor_isStandard_of_allStandard hstd_sr)).resolve_left hsr_nr⟩
  · intro ⟨hsl_b, hsr_b⟩
    exact ⟨fun h => (hp_nr h).elim, ⟨fun _ => ⟨by simp [hsl_b], by simp [hsr_b]⟩,
      hnr_sl, hnr_sr⟩, hr'⟩

/-! ### Sufficiency of `RotationFreeDB` for `removeDBUpward` and `doubleBlackRemoval` -/

private theorem leavesBlackOrDB_mapRootColor_subBlack_of_db {u : RBTree α}
    (hl : LeavesBlackOrDB u) (hdb : u.rootColor = .doubleBlack) :
    LeavesBlackOrDB (u.mapRootColor Color.subBlack) := by
  cases u with
  | nil c =>
    simp only [rootColor_nil] at hdb
    subst hdb
    exact (leavesBlackOrDB_nil .black).mpr (Or.inl rfl)
  | node c k l r =>
    exact leavesBlackOrDB_node.mpr (leavesBlackOrDB_node.mp hl)

private theorem dbCount_mapRootColor_subBlack_of_db_le_one {u : RBTree α}
    (hdb : u.rootColor = .doubleBlack) (hcnt : u.dbCount ≤ 1) :
    (u.mapRootColor Color.subBlack).dbCount = 0 := by
  cases u with
  | nil c =>
    simp only [rootColor_nil] at hdb
    subst hdb
    rfl
  | node c k l r =>
    simp only [rootColor_node] at hdb
    subst hdb
    simp only [dbCount_node, ↓reduceIte] at hcnt
    simp only [mapRootColor_node, Color.subBlack_doubleBlack, dbCount_node, reduceCtorEq,
      ↓reduceIte]
    omega

private theorem removeDBUpward_spec_of_rotationFree [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : IsDBSubtree t h) (hrf : RotationFreeDB t) :
    IsDBSubtree (removeDBUpward t) h ∧
      ((removeDBUpward t).dbCount = 1 → (removeDBUpward t).rootColor = .doubleBlack) := by
  induction t generalizing h with
  | nil c =>
    refine ⟨ht, fun hcnt => ?_⟩
    simp only [removeDBUpward_nil, dbCount_nil] at hcnt
    cases c <;> simp_all
  | node p k l r il ir =>
    obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
    obtain ⟨hlb_l, hlb_r⟩ := leavesBlackOrDB_node.mp ht.leavesBlackOrDB
    obtain ⟨hnr_p, hnr_l, hnr_r⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
    obtain ⟨hbst_l, hbst_r, hlt_l, hgt_r⟩ := isBST_node.mp ht.isBST
    obtain ⟨hrf_l, hrf_r, hrf_lr, hrf_rl⟩ := rotationFreeDB_node.mp hrf
    have hcnt := ht.dbCount_le_one
    simp only [dbCount_node] at hcnt
    have hl_sub : IsDBSubtree l h' := ⟨hlb_l, hnr_l, hbl, by omega, hbst_l⟩
    have hr_sub : IsDBSubtree r h' := ⟨hlb_r, hnr_r, hbr, by omega, hbst_r⟩
    by_cases hl0 : l.dbCount = 0
    · by_cases hr0 : r.dbCount = 0
      · -- Neither child has DB
        have hln : l.rootColor ≠ .doubleBlack :=
          Color.isStandard_iff_ne_doubleBlack.mp
            (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hl0))
        have hrn : r.rootColor ≠ .doubleBlack :=
          Color.isStandard_iff_ne_doubleBlack.mp
            (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hr0))
        have heq : removeDBUpward (.node p k l r) = .node p k l r := by
          simp only [removeDBUpward_node, removeDBUpward_of_dbCount_eq_zero hl0,
            removeDBUpward_of_dbCount_eq_zero hr0, symbolicTransferLocal_node, hln, hrn, or_self,
            false_and, ↓reduceIte]
        rw [heq]
        refine ⟨ht, fun h1 => ?_⟩
        simp only [dbCount_node, hl0, hr0, Nat.add_zero] at h1
        cases p <;> simp_all
      · -- Right child has DB, left child has dbCount = 0
        have hp_ne_db : p ≠ .doubleBlack := by
          intro hpdb; subst hpdb; simp at hcnt; omega
        have hp_std : p.isStandard := Color.isStandard_iff_ne_doubleBlack.mpr hp_ne_db
        obtain ⟨hr1_sub, hr1_root⟩ := ir hr_sub hrf_r
        have hl1_eq : removeDBUpward l = l := removeDBUpward_of_dbCount_eq_zero hl0
        have hln : l.rootColor ≠ .doubleBlack :=
          Color.isStandard_iff_ne_doubleBlack.mp
            (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hl0))
        by_cases hr1_db : (removeDBUpward r).rootColor = .doubleBlack
        · -- DB propagated to root of `removeDBUpward r`: transfer fires at `p`
          have hsib : HasBlackSiblingWithBlackChildren l := hrf_rl hr1_db
          obtain ⟨sc, sk, sl, sr, hl_eq⟩ :=
            sibling_isNode_of_hasBlackHeight hr1_sub.hasBlackHeight hbl hr1_db hl0
          subst hl_eq
          obtain ⟨rfl, hsl_b, hsr_b⟩ := hasBlackSiblingWithBlackChildren_node.mp hsib
          have hh2 : 2 ≤ h' :=
            hasBlackHeight_ge_two_of_rootColor_doubleBlack hr1_sub.hasBlackHeight hr1_db
          have hr1'_bh :
              HasBlackHeight ((removeDBUpward r).mapRootColor Color.subBlack) (h' - 1) := by
            have h0 := hasBlackHeight_mapRootColor_subBlack hr1_sub.hasBlackHeight
            rw [hr1_db, Color.blackWeight_doubleBlack, Color.subBlack_doubleBlack,
              Color.blackWeight_black] at h0
            have : h' - 2 + 1 = h' - 1 := by omega
            rwa [this] at h0
          have hl'_bh :
              HasBlackHeight ((RBTree.node .black sk sl sr).mapRootColor Color.subBlack)
                (h' - 1) := by
            have h0 := hasBlackHeight_mapRootColor_subBlack hbl
            simp only [rootColor_node, Color.blackWeight_black, Color.subBlack_black,
              Color.blackWeight_red, Nat.add_zero] at h0
            exact h0
          have htot_bh : (h' - 1) + p.addBlackOrKeep.blackWeight = h' + p.blackWeight := by
            rw [Color.blackWeight_addBlackOrKeep hp_std]; omega
          have hr1'_db0 : ((removeDBUpward r).mapRootColor Color.subBlack).dbCount = 0 :=
            dbCount_mapRootColor_subBlack_of_db_le_one hr1_db hr1_sub.dbCount_le_one
          have hls_db0 : sl.dbCount + sr.dbCount = 0 := by
            simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hl0
            exact hl0
          have heq : removeDBUpward (.node p k (.node .black sk sl sr) r) =
              .node p.addBlackOrKeep k (.node .red sk sl sr)
                ((removeDBUpward r).mapRootColor Color.subBlack) := by
            simp only [removeDBUpward_node, hl1_eq, symbolicTransferLocal_node, hr1_db, or_true,
              hp_ne_db, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mapRootColor_node,
              Color.subBlack_black]
          rw [heq]
          obtain ⟨_, hnr_sl, hnr_sr⟩ := noConsecutiveRed_node.mp hnr_l
          refine ⟨⟨leavesBlackOrDB_node.mpr
              ⟨leavesBlackOrDB_node.mpr (leavesBlackOrDB_node.mp hlb_l),
              leavesBlackOrDB_mapRootColor_subBlack_of_db hr1_sub.leavesBlackOrDB hr1_db⟩,
            noConsecutiveRed_node.mpr ⟨fun h => (Color.addBlackOrKeep_ne_red h).elim,
              noConsecutiveRed_node.mpr ⟨fun _ => ⟨by simp [hsl_b], by simp [hsr_b]⟩,
                hnr_sl, hnr_sr⟩,
              noConsecutiveRed_mapRootColor_doubleBlack hr1_sub.noConsecutiveRed hr1_db⟩,
            htot_bh ▸ HasBlackHeight.node hl'_bh hr1'_bh, ?_, ?_⟩, ?_⟩
          · simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add, hr1'_db0, Nat.add_zero]
            split_ifs <;> omega
          · exact isBST_of_sameShape (sameShape_iff.mpr (by
              simp only [toBinaryTree_node, toBinaryTree_mapRootColor,
                toBinaryTree_removeDBUpward])) ht.isBST
          · intro h1
            simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add, hr1'_db0,
              Nat.add_zero] at h1
            simp only [rootColor_node]
            split_ifs at h1 with hdb_p
            · exact hdb_p
            · omega
        · -- DB absorbed strictly inside `removeDBUpward r`
          have hr1_db0 : (removeDBUpward r).dbCount = 0 := by
            have hle := hr1_sub.dbCount_le_one
            by_contra hne
            exact hr1_db (hr1_root (by omega))
          have heq : removeDBUpward (.node p k l r) = .node p k l (removeDBUpward r) := by
            simp only [removeDBUpward_node, hl1_eq, symbolicTransferLocal_node, hln, hr1_db,
              or_self, false_and, ↓reduceIte]
          rw [heq]
          refine ⟨⟨leavesBlackOrDB_node.mpr ⟨hlb_l, hr1_sub.leavesBlackOrDB⟩,
            noConsecutiveRed_node.mpr ⟨fun hp_red => ?_, hnr_l, hr1_sub.noConsecutiveRed⟩,
            HasBlackHeight.node hbl hr1_sub.hasBlackHeight, ?_, ?_⟩, ?_⟩
          · obtain ⟨hl_nr, hr_nr⟩ := hnr_p hp_red
            exact ⟨hl_nr, rootColor_removeDBUpward_ne_red hr_nr⟩
          · simp only [dbCount_node, hp_ne_db, ↓reduceIte, hl0, hr1_db0]
            omega
          · exact isBST_of_sameShape (sameShape_iff.mpr (by
              simp only [toBinaryTree_node, toBinaryTree_removeDBUpward])) ht.isBST
          · intro h1
            simp only [dbCount_node, hp_ne_db, ↓reduceIte, hl0, hr1_db0] at h1
            omega
    · -- Left child has DB, right child has dbCount = 0 (symmetric)
      have hr0 : r.dbCount = 0 := by omega
      have hp_ne_db : p ≠ .doubleBlack := by
        intro hpdb; subst hpdb; simp at hcnt; omega
      have hp_std : p.isStandard := Color.isStandard_iff_ne_doubleBlack.mpr hp_ne_db
      obtain ⟨hl1_sub, hl1_root⟩ := il hl_sub hrf_l
      have hr1_eq : removeDBUpward r = r := removeDBUpward_of_dbCount_eq_zero hr0
      have hrn : r.rootColor ≠ .doubleBlack :=
        Color.isStandard_iff_ne_doubleBlack.mp
          (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hr0))
      by_cases hl1_db : (removeDBUpward l).rootColor = .doubleBlack
      · -- DB propagated to root of `removeDBUpward l`: transfer fires at `p`
        have hsib : HasBlackSiblingWithBlackChildren r := hrf_lr hl1_db
        obtain ⟨sc, sk, sl, sr, hr_eq⟩ :=
          sibling_isNode_of_hasBlackHeight hl1_sub.hasBlackHeight hbr hl1_db hr0
        subst hr_eq
        obtain ⟨rfl, hsl_b, hsr_b⟩ := hasBlackSiblingWithBlackChildren_node.mp hsib
        have hh2 : 2 ≤ h' :=
          hasBlackHeight_ge_two_of_rootColor_doubleBlack hl1_sub.hasBlackHeight hl1_db
        have hl1'_bh :
            HasBlackHeight ((removeDBUpward l).mapRootColor Color.subBlack) (h' - 1) := by
          have h0 := hasBlackHeight_mapRootColor_subBlack hl1_sub.hasBlackHeight
          rw [hl1_db, Color.blackWeight_doubleBlack, Color.subBlack_doubleBlack,
            Color.blackWeight_black] at h0
          have : h' - 2 + 1 = h' - 1 := by omega
          rwa [this] at h0
        have hr'_bh :
            HasBlackHeight ((RBTree.node .black sk sl sr).mapRootColor Color.subBlack)
              (h' - 1) := by
          have h0 := hasBlackHeight_mapRootColor_subBlack hbr
          simp only [rootColor_node, Color.blackWeight_black, Color.subBlack_black,
            Color.blackWeight_red, Nat.add_zero] at h0
          exact h0
        have htot_bh : (h' - 1) + p.addBlackOrKeep.blackWeight = h' + p.blackWeight := by
          rw [Color.blackWeight_addBlackOrKeep hp_std]; omega
        have hl1'_db0 : ((removeDBUpward l).mapRootColor Color.subBlack).dbCount = 0 :=
          dbCount_mapRootColor_subBlack_of_db_le_one hl1_db hl1_sub.dbCount_le_one
        have hrs_db0 : sl.dbCount + sr.dbCount = 0 := by
          simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hr0
          exact hr0
        have heq : removeDBUpward (.node p k l (.node .black sk sl sr)) =
            .node p.addBlackOrKeep k ((removeDBUpward l).mapRootColor Color.subBlack)
              (.node .red sk sl sr) := by
          simp only [removeDBUpward_node, hr1_eq, symbolicTransferLocal_node, hl1_db, true_or,
            hp_ne_db, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mapRootColor_node,
            Color.subBlack_black]
        rw [heq]
        obtain ⟨_, hnr_sl, hnr_sr⟩ := noConsecutiveRed_node.mp hnr_r
        refine ⟨⟨leavesBlackOrDB_node.mpr
            ⟨leavesBlackOrDB_mapRootColor_subBlack_of_db hl1_sub.leavesBlackOrDB hl1_db,
              leavesBlackOrDB_node.mpr (leavesBlackOrDB_node.mp hlb_r)⟩,
          noConsecutiveRed_node.mpr ⟨fun h => (Color.addBlackOrKeep_ne_red h).elim,
            noConsecutiveRed_mapRootColor_doubleBlack hl1_sub.noConsecutiveRed hl1_db,
            noConsecutiveRed_node.mpr ⟨fun _ => ⟨by simp [hsl_b], by simp [hsr_b]⟩,
              hnr_sl, hnr_sr⟩⟩,
          htot_bh ▸ HasBlackHeight.node hl1'_bh hr'_bh, ?_, ?_⟩, ?_⟩
        · simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add, hl1'_db0, Nat.add_zero]
          split_ifs <;> omega
        · exact isBST_of_sameShape (sameShape_iff.mpr (by
            simp only [toBinaryTree_node, toBinaryTree_mapRootColor,
              toBinaryTree_removeDBUpward])) ht.isBST
        · intro h1
          simp only [dbCount_node, reduceCtorEq, ↓reduceIte, Nat.zero_add, hl1'_db0,
            Nat.add_zero] at h1
          simp only [rootColor_node]
          split_ifs at h1 with hdb_p
          · exact hdb_p
          · omega
      · -- DB absorbed strictly inside `removeDBUpward l`
        have hl1_db0 : (removeDBUpward l).dbCount = 0 := by
          have hle := hl1_sub.dbCount_le_one
          by_contra hne
          exact hl1_db (hl1_root (by omega))
        have heq : removeDBUpward (.node p k l r) = .node p k (removeDBUpward l) r := by
          simp only [removeDBUpward_node, hr1_eq, symbolicTransferLocal_node, hl1_db, hrn, or_self,
            false_and, ↓reduceIte]
        rw [heq]
        refine ⟨⟨leavesBlackOrDB_node.mpr ⟨hl1_sub.leavesBlackOrDB, hlb_r⟩,
          noConsecutiveRed_node.mpr ⟨fun hp_red => ?_, hl1_sub.noConsecutiveRed, hnr_r⟩,
          HasBlackHeight.node hl1_sub.hasBlackHeight hbr, ?_, ?_⟩, ?_⟩
        · obtain ⟨hl_nr, hr_nr⟩ := hnr_p hp_red
          exact ⟨rootColor_removeDBUpward_ne_red hl_nr, hr_nr⟩
        · simp only [dbCount_node, hp_ne_db, ↓reduceIte, hl1_db0, hr0]
          omega
        · exact isBST_of_sameShape (sameShape_iff.mpr (by
            simp only [toBinaryTree_node, toBinaryTree_removeDBUpward])) ht.isBST
        · intro h1
          simp only [dbCount_node, hp_ne_db, ↓reduceIte, hl1_db0, hr0] at h1
          omega

/-- Sufficiency theorem: on any `ValidDBState t h` satisfying `RotationFreeDB t`,
`doubleBlackRemoval t` produces a valid red-black tree (all 7 properties (a)–(g) of Section 2.1),
preserving `h` when `DB` is absorbed at a red ancestor and reducing `h` uniformly to `h - 1` when
`DB` reaches the root. -/
theorem isRedBlackTree_doubleBlackRemoval_of_rotationFree [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : ValidDBState t h) (hrf : RotationFreeDB t) :
    IsRedBlackTree (doubleBlackRemoval t) ∧
      HasBlackHeight (doubleBlackRemoval t)
        (if (removeDBUpward t).rootColor = .doubleBlack then h - 1 else h) := by
  have hsub : IsDBSubtree t h :=
    ⟨ht.leavesBlackOrDB, ht.noConsecutiveRed, ht.hasBlackHeight, ht.dbCount_le_one, ht.isBST⟩
  obtain ⟨hu_sub, hu_root⟩ := removeDBUpward_spec_of_rotationFree hsub hrf
  by_cases hudb : (removeDBUpward t).rootColor = .doubleBlack
  · -- DB reached the root: clearRootDB removes it via DB - B = B (Eq. (2))
    have hh2 : 2 ≤ h := hasBlackHeight_ge_two_of_rootColor_doubleBlack hu_sub.hasBlackHeight hudb
    have hclear : doubleBlackRemoval t = (removeDBUpward t).mapRootColor Color.subBlack := by
      rw [doubleBlackRemoval_eq_clearRootDB, clearRootDB_of_eq_doubleBlack hudb]
    have hbh' : HasBlackHeight ((removeDBUpward t).mapRootColor Color.subBlack) (h - 1) := by
      have h0 := hasBlackHeight_mapRootColor_subBlack hu_sub.hasBlackHeight
      rw [hudb, Color.blackWeight_doubleBlack, Color.subBlack_doubleBlack,
        Color.blackWeight_black] at h0
      have : h - 2 + 1 = h - 1 := by omega
      rwa [this] at h0
    have hdb0 : ((removeDBUpward t).mapRootColor Color.subBlack).dbCount = 0 :=
      dbCount_mapRootColor_subBlack_of_db_le_one hudb hu_sub.dbCount_le_one
    have hv : ValidDBState ((removeDBUpward t).mapRootColor Color.subBlack) (h - 1) :=
      ⟨leavesBlackOrDB_mapRootColor_subBlack_of_db hu_sub.leavesBlackOrDB hudb,
        noConsecutiveRed_mapRootColor_doubleBlack hu_sub.noConsecutiveRed hudb,
        hbh', by omega, by simp [hudb],
        isBST_of_sameShape (sameShape_iff.mpr (by simp)) hu_sub.isBST⟩
    simp only [hclear, hudb, ↓reduceIte]
    exact ⟨hv.toIsRedBlackTree hdb0, hbh'⟩
  · -- DB was absorbed strictly below the root (or never existed)
    have hdb0 : (removeDBUpward t).dbCount = 0 := by
      have hle := hu_sub.dbCount_le_one
      by_contra hne
      exact hudb (hu_root (by omega))
    have hclear : doubleBlackRemoval t = removeDBUpward t := by
      rw [doubleBlackRemoval_eq_clearRootDB, clearRootDB_of_ne_doubleBlack hudb]
    have hnr : (removeDBUpward t).rootColor ≠ .red := rootColor_removeDBUpward_ne_red ht.root_ne_red
    have hv : ValidDBState (removeDBUpward t) h :=
      ⟨hu_sub.leavesBlackOrDB, hu_sub.noConsecutiveRed, hu_sub.hasBlackHeight,
        hu_sub.dbCount_le_one, hnr, hu_sub.isBST⟩
    simp only [hclear, hudb, ↓reduceIte]
    exact ⟨hv.toIsRedBlackTree hdb0, hu_sub.hasBlackHeight⟩

/-! ### Necessity of `RotationFreeDB` (root-recolor-invariant failure propagation) -/

/-- No consecutive red nodes strictly inside the proper subtrees of `t`. Unlike
`NoConsecutiveRed t`, this property is invariant under arbitrary recoloring of `t`'s root. -/
private def NoConsecutiveRedSubtrees : RBTree α → Prop
  | .nil _ => True
  | .node _ _ l r => NoConsecutiveRed l ∧ NoConsecutiveRed r

private theorem noConsecutiveRedSubtrees_of_noConsecutiveRed {t : RBTree α}
    (h : NoConsecutiveRed t) : NoConsecutiveRedSubtrees t := by
  cases t with
  | nil _ => trivial
  | node _ _ _ _ =>
    obtain ⟨_, hl, hr⟩ := noConsecutiveRed_node.mp h
    exact ⟨hl, hr⟩

private theorem noConsecutiveRedSubtrees_mapRootColor_iff {t : RBTree α} (f : Color → Color) :
    NoConsecutiveRedSubtrees (t.mapRootColor f) ↔ NoConsecutiveRedSubtrees t := by
  cases t <;> rfl

/-- An irreparable output violation (either black-height imbalance or a red-red violation in a
proper subtree) that cannot be repaired by any root or ancestor recoloring. -/
private def HasIrreparableViolation (t : RBTree α) : Prop :=
  ¬ BlackBalanced t ∨ ¬ NoConsecutiveRedSubtrees t

private theorem hasIrreparableViolation_mapRootColor_iff {t : RBTree α} (f : Color → Color) :
    HasIrreparableViolation (t.mapRootColor f) ↔ HasIrreparableViolation t := by
  simp only [HasIrreparableViolation, blackBalanced_mapRootColor_iff,
    noConsecutiveRedSubtrees_mapRootColor_iff]

private theorem hasIrreparableViolation_node_left {c : Color} {k : α} {l r : RBTree α}
    (h : HasIrreparableViolation l) : HasIrreparableViolation (.node c k l r) := by
  rcases h with hbb | hnr
  · left
    intro hb
    obtain ⟨htot, hh⟩ := blackBalanced_iff.mp hb
    obtain ⟨h', hbl, _, _⟩ := hasBlackHeight_node_iff.mp hh
    exact hbb (blackBalanced_iff.mpr ⟨h', hbl⟩)
  · right
    intro hsub
    exact hnr (noConsecutiveRedSubtrees_of_noConsecutiveRed hsub.1)

private theorem hasIrreparableViolation_node_right {c : Color} {k : α} {l r : RBTree α}
    (h : HasIrreparableViolation r) : HasIrreparableViolation (.node c k l r) := by
  rcases h with hbb | hnr
  · left
    intro hb
    obtain ⟨htot, hh⟩ := blackBalanced_iff.mp hb
    obtain ⟨h', _, hbr, _⟩ := hasBlackHeight_node_iff.mp hh
    exact hbb (blackBalanced_iff.mpr ⟨h', hbr⟩)
  · right
    intro hsub
    exact hnr (noConsecutiveRedSubtrees_of_noConsecutiveRed hsub.2)

private theorem hasIrreparableViolation_symbolicTransferLocal_left {p : Color} {k : α}
    {l r : RBTree α} (h : HasIrreparableViolation l) :
    HasIrreparableViolation (symbolicTransferLocal (.node p k l r)) := by
  rw [symbolicTransferLocal_node]
  split_ifs
  · exact hasIrreparableViolation_node_left
      ((hasIrreparableViolation_mapRootColor_iff Color.subBlack).mpr h)
  · exact hasIrreparableViolation_node_left h

private theorem hasIrreparableViolation_symbolicTransferLocal_right {p : Color} {k : α}
    {l r : RBTree α} (h : HasIrreparableViolation r) :
    HasIrreparableViolation (symbolicTransferLocal (.node p k l r)) := by
  rw [symbolicTransferLocal_node]
  split_ifs
  · exact hasIrreparableViolation_node_right
      ((hasIrreparableViolation_mapRootColor_iff Color.subBlack).mpr h)
  · exact hasIrreparableViolation_node_right h

private theorem hasIrreparableViolation_removeDBUpward_of_not_rotationFree [LinearOrder α]
    {t : RBTree α} {h : ℕ} (ht : IsDBSubtree t h) (hnot : ¬ RotationFreeDB t) :
    HasIrreparableViolation (removeDBUpward t) := by
  induction t generalizing h with
  | nil c =>
    exact (hnot (rotationFreeDB_nil c)).elim
  | node p k l r il ir =>
    obtain ⟨h', hbl, hbr, rfl⟩ := hasBlackHeight_node_iff.mp ht.hasBlackHeight
    obtain ⟨hlb_l, hlb_r⟩ := leavesBlackOrDB_node.mp ht.leavesBlackOrDB
    obtain ⟨_, hnr_l, hnr_r⟩ := noConsecutiveRed_node.mp ht.noConsecutiveRed
    obtain ⟨hbst_l, hbst_r, _, _⟩ := isBST_node.mp ht.isBST
    have hcnt := ht.dbCount_le_one
    simp only [dbCount_node] at hcnt
    have hl_sub : IsDBSubtree l h' := ⟨hlb_l, hnr_l, hbl, by omega, hbst_l⟩
    have hr_sub : IsDBSubtree r h' := ⟨hlb_r, hnr_r, hbr, by omega, hbst_r⟩
    by_cases hrf_l : RotationFreeDB l
    · by_cases hrf_r : RotationFreeDB r
      · -- Both children are RotationFreeDB, so the failure occurs right here at `p`
        have hfail : ((removeDBUpward l).rootColor = .doubleBlack ∧
              ¬ HasBlackSiblingWithBlackChildren r) ∨
            ((removeDBUpward r).rootColor = .doubleBlack ∧
              ¬ HasBlackSiblingWithBlackChildren l) := by
          by_contra hneither
          push Not at hneither
          exact hnot (rotationFreeDB_node.mpr ⟨hrf_l, hrf_r, hneither.1, hneither.2⟩)
        rcases hfail with ⟨hl1_db, hnot_sib⟩ | ⟨hr1_db, hnot_sib⟩
        · -- Left child propagated DB, right sibling fails HasBlackSiblingWithBlackChildren
          have hl_pos : l.dbCount ≠ 0 := by
            intro hl0
            rw [removeDBUpward_of_dbCount_eq_zero hl0] at hl1_db
            have hln := Color.isStandard_iff_ne_doubleBlack.mp
              (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hl0))
            exact hln hl1_db
          have hr0 : r.dbCount = 0 := by omega
          have hp_std : p.isStandard := Color.isStandard_iff_ne_doubleBlack.mpr (by
            intro hpdb; subst hpdb; simp at hcnt; omega)
          have hr1_eq : removeDBUpward r = r := removeDBUpward_of_dbCount_eq_zero hr0
          obtain ⟨hl1_sub, _⟩ := removeDBUpward_spec_of_rotationFree hl_sub hrf_l
          simp only [removeDBUpward_node, hr1_eq]
          by_cases hrb : r.rootColor = .black
          · right
            intro hsub
            have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp_std
            have hnr_all :
                NoConsecutiveRed (symbolicTransferLocal (.node p k (removeDBUpward l) r)) := by
              simp only [symbolicTransferLocal_node, hl1_db, true_or, hpne, ne_eq,
                not_false_eq_true, and_self, ↓reduceIte] at hsub ⊢
              exact noConsecutiveRed_node.mpr ⟨fun h => (Color.addBlackOrKeep_ne_red h).elim,
                hsub.1, hsub.2⟩
            exact hnot_sib ((noConsecutiveRed_symbolicTransferLocal_left_iff hp_std
              hl1_sub.hasBlackHeight hbr hl1_db hr0 hrb hl1_sub.noConsecutiveRed hnr_r).mp hnr_all)
          · left
            intro hbb
            exact hrb ((blackBalanced_symbolicTransferLocal_left_iff hp_std
              hl1_sub.hasBlackHeight hbr hl1_db hr0).mp hbb)
        · -- Right child propagated DB, left sibling fails HasBlackSiblingWithBlackChildren
          have hr_pos : r.dbCount ≠ 0 := by
            intro hr0
            rw [removeDBUpward_of_dbCount_eq_zero hr0] at hr1_db
            have hrn := Color.isStandard_iff_ne_doubleBlack.mp
              (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hr0))
            exact hrn hr1_db
          have hl0 : l.dbCount = 0 := by omega
          have hp_std : p.isStandard := Color.isStandard_iff_ne_doubleBlack.mpr (by
            intro hpdb; subst hpdb; simp at hcnt; omega)
          have hl1_eq : removeDBUpward l = l := removeDBUpward_of_dbCount_eq_zero hl0
          obtain ⟨hr1_sub, _⟩ := removeDBUpward_spec_of_rotationFree hr_sub hrf_r
          simp only [removeDBUpward_node, hl1_eq]
          by_cases hlb : l.rootColor = .black
          · right
            intro hsub
            have hpne : p ≠ .doubleBlack := Color.isStandard_iff_ne_doubleBlack.mp hp_std
            have hnr_all :
                NoConsecutiveRed (symbolicTransferLocal (.node p k l (removeDBUpward r))) := by
              simp only [symbolicTransferLocal_node, hr1_db, or_true, hpne, ne_eq,
                not_false_eq_true, and_self, ↓reduceIte] at hsub ⊢
              exact noConsecutiveRed_node.mpr ⟨fun h => (Color.addBlackOrKeep_ne_red h).elim,
                hsub.1, hsub.2⟩
            exact hnot_sib ((noConsecutiveRed_symbolicTransferLocal_right_iff hp_std
              hbl hr1_sub.hasBlackHeight hr1_db hl0 hlb hnr_l hr1_sub.noConsecutiveRed).mp hnr_all)
          · left
            intro hbb
            exact hlb ((blackBalanced_symbolicTransferLocal_right_iff hp_std
              hbl hr1_sub.hasBlackHeight hr1_db hl0).mp hbb)
      · exact hasIrreparableViolation_symbolicTransferLocal_right (ir hr_sub hrf_r)
    · exact hasIrreparableViolation_symbolicTransferLocal_left (il hl_sub hrf_l)

/-- Exact necessity-and-sufficiency theorem for `doubleBlackRemoval`: on any `ValidDBState t h`,
the symbolic-arithmetic removal procedure yields a valid red-black tree if and only if every
sibling encountered along the upward `DB` traversal is black with two black children
(`RotationFreeDB t`). -/
theorem isRedBlackTree_doubleBlackRemoval_iff [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : ValidDBState t h) :
    IsRedBlackTree (doubleBlackRemoval t) ↔ RotationFreeDB t := by
  constructor
  · intro hrb
    by_contra hnot
    have hsub : IsDBSubtree t h :=
      ⟨ht.leavesBlackOrDB, ht.noConsecutiveRed, ht.hasBlackHeight, ht.dbCount_le_one, ht.isBST⟩
    have hviol : HasIrreparableViolation (removeDBUpward t) :=
      hasIrreparableViolation_removeDBUpward_of_not_rotationFree hsub hnot
    have hviol' : HasIrreparableViolation (doubleBlackRemoval t) := by
      rw [doubleBlackRemoval_eq_clearRootDB]
      by_cases hudb : (removeDBUpward t).rootColor = .doubleBlack
      · rw [clearRootDB_of_eq_doubleBlack hudb]
        exact (hasIrreparableViolation_mapRootColor_iff Color.subBlack).mpr hviol
      · rw [clearRootDB_of_ne_doubleBlack hudb]
        exact hviol
    rcases hviol' with hbb | hnr
    · exact hbb hrb.blackBalanced
    · exact hnr (noConsecutiveRedSubtrees_of_noConsecutiveRed hrb.noConsecutiveRed)
  · intro hrf
    exact (isRedBlackTree_doubleBlackRemoval_of_rotationFree ht hrf).1

/-- Exact necessity-and-sufficiency theorem for full deletion `symbolicDelete x t`: deleting `x`
from a valid red-black tree `t` via the paper's symbolic-arithmetic algorithm produces a valid
red-black tree if and only if the post-splicing state `bstDeleteRaw x t` lies in `RotationFreeDB`.
-/
theorem isRedBlackTree_symbolicDelete_iff [LinearOrder α] {t : RBTree α}
    (ht : IsRedBlackTree t) (x : α) :
    IsRedBlackTree (symbolicDelete x t) ↔ RotationFreeDB (bstDeleteRaw x t) := by
  obtain ⟨h, _, hdb, _⟩ := bstDeleteRaw_spec ht x
  exact isRedBlackTree_doubleBlackRemoval_iff hdb

/-- Soundness for DB-free deletion cases (Section 4.1, Figs. 4, 8, 9: deletion of a red leaf, or
deletion of an internal/root black node replaced by a red leaf via `B + R = B`): whenever raw
deletion introduces no `DB` node (`(bstDeleteRaw x t).dbCount = 0`), `symbolicDelete x t` is
immediately a valid red-black tree with unchanged black-height `h`. -/
theorem isRedBlackTree_symbolicDelete_of_dbCount_zero [LinearOrder α] {t : RBTree α} {h : ℕ}
    (ht : IsRedBlackTree t) (hh : HasBlackHeight t h) (x : α)
    (hdb0 : (bstDeleteRaw x t).dbCount = 0) :
    IsRedBlackTree (symbolicDelete x t) ∧ HasBlackHeight (symbolicDelete x t) h := by
  obtain ⟨h', hh', hv, _⟩ := bstDeleteRaw_spec ht x
  have heq : h' = h := hasBlackHeight_unique hh' hh
  subst heq
  have hrf : RotationFreeDB (bstDeleteRaw x t) := rotationFreeDB_of_dbCount_eq_zero hdb0
  have hup : removeDBUpward (bstDeleteRaw x t) = bstDeleteRaw x t :=
    removeDBUpward_of_dbCount_eq_zero hdb0
  have hne : (bstDeleteRaw x t).rootColor ≠ .doubleBlack :=
    Color.isStandard_iff_ne_doubleBlack.mp
      (rootColor_isStandard_of_allStandard (allStandard_iff_dbCount_eq_zero.mpr hdb0))
  obtain ⟨hrb, hbh⟩ := isRedBlackTree_doubleBlackRemoval_of_rotationFree hv hrf
  simp only [hup, hne, ↓reduceIte] at hbh
  exact ⟨hrb, hbh⟩

end RBTree

end Papers.arxiv_2312_07566
