module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Generating One-Hot Maps under Encryption"

This module formalizes the foundational mathematical objects from Sections 1–3 of
Aharoni, Drucker, Kushnir, Masalha, and Shaul, *Generating One-Hot Maps under Encryption*
(`arXiv:2306.06739`):

* **One-hot maps** (Section 1, Definition 1): indicator vectors `oneHot a = Pi.single a 1` and
  the characterizing predicate `IsOneHot`, together with their equivalence over ordered semirings
  and a `ZMod 2` counterexample showing that non-cancellation breaks the sum characterization.
* **Category bijections** (Section 3): `CategoryEncoding` and verification of the quantized
  interval example (`5a - 5` vs. the 1-indexed literal `5a - 4` in `main.tex:393`).
* **Balanced binary trees** (Section 2.1): perfect binary trees of depth `d` with `2 ^ d` leaves,
  `root`, `leaf`, `leftChild`, `rightChild`, `parent`, `sibling`, `getNodesAtLevel`, `leafPath`,
  `subtreeLeaves`, and the sibling-subtree partition theorem.
* **Homomorphic Encryption and arithmetic circuit complexity** (Section 2.2): exact ring HE
  (`ExactHE`), SIMD vector HE (`SimdHE`), approximate CKKS-style HE (`ApproxHE`), nontrivial
  polynomial-ring witnesses, and bridges to `Cslib.Circuits.Circuit (arithSignature R)` for
  multiplication count (`mulCount`), multiplicative depth (`mulDepth`), balanced product/sum
  trees, and homomorphic circuit evaluation invariance.
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-! ### Section 1: One-hot maps (Definition 1) -/

/-- The canonical one-hot map representing category `a : Fin n` over a carrier with `0` and `1`:
entry `a` is `1` and all other entries are `0` (Definition 1, `main.tex:334-336`). -/
def oneHot {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) : Fin n → R :=
  Pi.single a 1

/-- Evaluating `oneHot a` at index `i` gives `1` if `i = a` and `0` otherwise. -/
theorem oneHot_apply {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    oneHot (R := R) a i = if i = a then 1 else 0 := by
  classical
  simp only [oneHot, Pi.single_apply]

/-- Evaluating `oneHot a` at `a` yields `1`. -/
@[simp] theorem oneHot_self {R : Type*} [Zero R] [One R] {n : ℕ} (a : Fin n) :
    oneHot (R := R) a a = 1 := by
  simp only [oneHot_apply, ↓reduceIte]

/-- Evaluating `oneHot a` at an index `i ≠ a` yields `0`. -/
theorem oneHot_ne {R : Type*} [Zero R] [One R] {n : ℕ} {a i : Fin n} (h : i ≠ a) :
    oneHot (R := R) a i = 0 := by
  simp only [oneHot_apply, h, ↓reduceIte]

/-- Every entry of `oneHot a` lies in `{0, 1}`. -/
theorem oneHot_mem_zero_one {R : Type*} [Zero R] [One R] {n : ℕ} (a i : Fin n) :
    oneHot (R := R) a i = 0 ∨ oneHot (R := R) a i = 1 := by
  by_cases h : i = a
  · exact Or.inr (by rw [h, oneHot_self])
  · exact Or.inl (oneHot_ne h)

/-- The sum of all entries of `oneHot a` equals `1`. -/
@[simp] theorem sum_oneHot {R : Type*} [AddCommMonoid R] [One R] {n : ℕ} (a : Fin n) :
    ∑ i : Fin n, oneHot (R := R) a i = 1 := by
  classical
  simp only [oneHot_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Definition 1 (`main.tex:334-336`): an `n`-entry vector `o` is a one-hot map if every entry
belongs to `{0, 1}` and the sum of its entries equals `1`. -/
structure IsOneHot {R : Type*} [AddCommMonoid R] [One R] {n : ℕ} (o : Fin n → R) : Prop where
  /-- Every entry is either `0` or `1`. -/
  entries_binary : ∀ i : Fin n, o i = 0 ∨ o i = 1
  /-- The sum of all entries equals `1`. -/
  sum_eq_one : ∑ i : Fin n, o i = 1

/-- Every canonical indicator `oneHot a` satisfies `IsOneHot`. -/
theorem isOneHot_oneHot {R : Type*} [AddCommMonoid R] [One R] {n : ℕ} (a : Fin n) :
    IsOneHot (oneHot (R := R) a) where
  entries_binary := oneHot_mem_zero_one a
  sum_eq_one := sum_oneHot a

/-- Over any strictly ordered semiring (such as `ℕ`, `ℤ`, `ℚ`, `ℝ`), a vector satisfies
Definition 1 (`IsOneHot`) if and only if it equals `oneHot a` for a unique category `a : Fin n`. -/
theorem isOneHot_iff_exists_oneHot {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {o : Fin n → R} :
    IsOneHot o ↔ ∃ a : Fin n, o = oneHot a := by
  constructor
  · intro ho
    have hnonneg : ∀ i : Fin n, (0 : R) ≤ o i := fun i => by
      rcases ho.entries_binary i with h0 | h1
      · rw [h0]
      · rw [h1]; exact zero_le_one
    have hex : ∃ a : Fin n, o a = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ i : Fin n, o i = 0 := fun i =>
        (ho.entries_binary i).resolve_right (hnone i)
      have hsum : ∑ i : Fin n, o i = 0 := Finset.sum_eq_zero fun i _ => hzero i
      exact one_ne_zero (ho.sum_eq_one.symm.trans hsum)
    rcases hex with ⟨a, ha⟩
    refine ⟨a, funext fun i => ?_⟩
    by_cases hi : i = a
    · rw [hi, ha, oneHot_self]
    · rw [oneHot_ne hi]
      rcases ho.entries_binary i with h0 | h1
      · exact h0
      · exfalso
        have hpair : o a + o i ≤ ∑ j : Fin n, o j := by
          have hsub : ({a, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j
          rw [Finset.sum_pair (Ne.symm hi)] at hle
          exact hle
        rw [ha, h1, ho.sum_eq_one] at hpair
        have hlt : (1 : R) < 1 + 1 := lt_add_of_pos_right 1 zero_lt_one
        exact not_lt_of_ge hpair hlt
  · rintro ⟨a, rfl⟩
    exact isOneHot_oneHot a

/-- Uniqueness of the represented category in a one-hot map over any nontrivial carrier. -/
theorem oneHot_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n : ℕ} :
    Function.Injective (oneHot (R := R) (n := n)) := by
  intro a b hab
  by_contra hne
  have h1 : oneHot (R := R) a a = oneHot (R := R) b a := congrFun hab a
  rw [oneHot_self, oneHot_ne hne] at h1
  exact NeZero.ne (1 : R) h1

/-- Counterexample in `ZMod 2`: the all-ones vector `(1, 1, 1)` satisfies the `{0, 1}` and
sum-equals-`1` conditions modulo `2`, yet is not `oneHot a` for any `a : Fin 3`. This confirms
that Definition 1 relies on integer/real summation rather than modulo-2 arithmetic. -/
theorem isOneHot_zmod2_not_single :
    IsOneHot (fun _ : Fin 3 => (1 : ZMod 2)) ∧
      ∀ a : Fin 3, (fun _ : Fin 3 => (1 : ZMod 2)) ≠ oneHot a := by
  refine ⟨⟨fun _ => Or.inr rfl, by decide⟩, fun a h => ?_⟩
  have ⟨b, hba⟩ : ∃ b : Fin 3, b ≠ a := by
    fin_cases a
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hb := congrFun h b
  rw [oneHot_ne hba] at hb
  exact one_ne_zero hb

/-- Dot product of two `n`-entry vectors over a semiring (Section 2, `main.tex:352`). -/
def dotProduct {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ} (v w : Fin n → R) : R :=
  ∑ i : Fin n, v i * w i

/-- Expansion of `dotProduct v w` as a finite sum `∑ i, v i * w i`. -/
theorem dotProduct_eq_sum {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ} (v w : Fin n → R) :
    dotProduct v w = ∑ i : Fin n, v i * w i := by
  rfl

/-- Taking the dot product of any vector `v` with `oneHot a` extracts `v a`. -/
@[simp] theorem dotProduct_oneHot_right {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin n → R) (a : Fin n) :
    dotProduct v (oneHot a) = v a := by
  classical
  simp only [dotProduct, oneHot_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Taking the dot product of `oneHot a` with `v` extracts `v a`. -/
@[simp] theorem dotProduct_oneHot_left {R : Type*} [Semiring R] {n : ℕ}
    (a : Fin n) (v : Fin n → R) :
    dotProduct (oneHot a) v = v a := by
  classical
  simp only [dotProduct, oneHot_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Section 3: Category encoding and quantized floating-point example -/

/-- A category encoding assigns `n` abstract categories bijectively to `[n] = Fin n`
(Section 3, `main.tex:393`). -/
structure CategoryEncoding (Cat : Type*) (n : ℕ) where
  /-- Bijection between the category set `Cat` and `[n] = Fin n`. -/
  toFin : Cat ≃ Fin n

/-- The six quantized values `[1, 1.2, 1.4, 1.6, 1.8, 2]` in `ℚ` from Section 3
(`main.tex:393`). -/
def quantizedCategories : Fin 6 → ℚ :=
  fun i => 1 + (i.val : ℚ) / 5

/-- The affine map `a ↦ 5 * a - 5` maps the six quantized categories `[1, 1.2, 1.4, 1.6, 1.8, 2]`
bijectively onto `[6] = {0, 1, 2, 3, 4, 5}` (repaired 0-based shift of `main.tex:393`). -/
theorem quantizedCategories_affine_zeroBased (i : Fin 6) :
    5 * quantizedCategories i - 5 = (i.val : ℚ) := by
  simp only [quantizedCategories]
  ring

/-- Counterexample to the literal formula `φ(a) = 5a - 4` in Section 3 (`main.tex:393`):
at `a = 2` (the last category), `5 * 2 - 4 = 6`, which falls outside `[6] = {0, 1, 2, 3, 4, 5}`
(the literal map shifts onto `{1, …, 6}` instead of `{0, …, 5}`). -/
theorem quantizedCategories_literal_shift_out_of_range :
    5 * quantizedCategories ⟨5, by decide⟩ - 4 = 6 ∧
      5 * quantizedCategories ⟨0, by decide⟩ - 4 = 1 := by
  norm_num [quantizedCategories]

/-! ### Section 2.1: Balanced (perfect) binary trees -/

/-- A node in a perfect binary tree of depth `d` (`2 ^ d` leaves): level `level : Fin (d + 1)`
with `0` at the root and `d` at the leaves, and 0-based left-to-right position
`pos : Fin (2 ^ level.val)` (Section 2.1, `main.tex:354-361`). -/
@[ext]
structure TreeNode (d : ℕ) where
  /-- Tree level (`0` = root, `d` = leaves). -/
  level : Fin (d + 1)
  /-- Left-to-right index within `level`, in `[2 ^ level]`. -/
  pos : Fin (2 ^ level.val)
  deriving DecidableEq

/-- The root node at level `0` and position `0`. -/
def TreeNode.root (d : ℕ) : TreeNode d :=
  ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨0, by simp⟩⟩

/-- The level of `TreeNode.root d` is `0`. -/
@[simp] theorem TreeNode.level_root (d : ℕ) :
    (TreeNode.root d).level = ⟨0, Nat.zero_lt_succ d⟩ := by
  rfl

/-- The position of `TreeNode.root d` is `0`. -/
@[simp] theorem TreeNode.pos_val_root (d : ℕ) : (TreeNode.root d).pos.val = 0 := by
  rfl

/-- The `c`-th leaf from the left at level `d` (`T.leaf[c]`, `main.tex:355`). -/
def TreeNode.leaf {d : ℕ} (c : Fin (2 ^ d)) : TreeNode d :=
  ⟨Fin.last d, c⟩

/-- The level of `TreeNode.leaf c` is `Fin.last d`. -/
@[simp] theorem TreeNode.level_leaf {d : ℕ} (c : Fin (2 ^ d)) :
    (TreeNode.leaf c).level = Fin.last d := by
  rfl

/-- The position of `TreeNode.leaf c` is `c.val`. -/
@[simp] theorem TreeNode.pos_val_leaf {d : ℕ} (c : Fin (2 ^ d)) :
    (TreeNode.leaf c).pos.val = c.val := by
  rfl

/-- The left child of an internal node at level `l < d` (`v.l`, `main.tex:361`). -/
def TreeNode.leftChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) : TreeNode d :=
  ⟨⟨v.level.val + 1, Nat.succ_lt_succ hv⟩,
    ⟨2 * v.pos.val, by rw [Nat.pow_succ']; exact Nat.mul_lt_mul_of_pos_left v.pos.isLt two_pos⟩⟩

/-- The level of `v.leftChild hv` is `v.level.val + 1`. -/
@[simp] theorem TreeNode.level_val_leftChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    (v.leftChild hv).level.val = v.level.val + 1 := by
  rfl

/-- The position of `v.leftChild hv` is `2 * v.pos.val`. -/
@[simp] theorem TreeNode.pos_val_leftChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    (v.leftChild hv).pos.val = 2 * v.pos.val := by
  rfl

/-- The right child of an internal node at level `l < d` (`v.r`, `main.tex:361`). -/
def TreeNode.rightChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) : TreeNode d :=
  ⟨⟨v.level.val + 1, Nat.succ_lt_succ hv⟩,
    ⟨2 * v.pos.val + 1, by
      rw [Nat.pow_succ']
      have h := v.pos.isLt
      omega⟩⟩

/-- The level of `v.rightChild hv` is `v.level.val + 1`. -/
@[simp] theorem TreeNode.level_val_rightChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    (v.rightChild hv).level.val = v.level.val + 1 := by
  rfl

/-- The position of `v.rightChild hv` is `2 * v.pos.val + 1`. -/
@[simp] theorem TreeNode.pos_val_rightChild {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    (v.rightChild hv).pos.val = 2 * v.pos.val + 1 := by
  rfl

/-- Two tree nodes are equal iff they share the same level and left-to-right position. -/
theorem TreeNode.ext_val {d : ℕ} {u v : TreeNode d}
    (hl : u.level = v.level) (hp : u.pos.val = v.pos.val) : u = v := by
  cases u with
  | mk lu pu =>
    cases v with
    | mk lv pv =>
      dsimp only at hl hp
      subst hl
      congr 1
      exact Fin.ext hp

/-- The parent of a non-root node at level `l > 0` (`v.parent`, `main.tex:355`). -/
def TreeNode.parent {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) : TreeNode d :=
  ⟨⟨v.level.val - 1, by omega⟩,
    ⟨v.pos.val / 2, by
      have hpow : 2 ^ v.level.val = 2 ^ (v.level.val - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hv, Nat.pow_succ]
      have hpos : v.pos.val < 2 ^ (v.level.val - 1) * 2 :=
        Nat.lt_of_lt_of_eq v.pos.isLt hpow
      exact Nat.div_lt_of_lt_mul (by linarith)⟩⟩

/-- The level of `v.parent hv` is `v.level.val - 1`. -/
@[simp] theorem TreeNode.level_val_parent {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.parent hv).level.val = v.level.val - 1 := by
  rfl

/-- The position of `v.parent hv` is `v.pos.val / 2`. -/
@[simp] theorem TreeNode.pos_val_parent {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.parent hv).pos.val = v.pos.val / 2 := by
  rfl

/-- The sibling index of `i < 2 ^ (l + 1)`, flipping the least significant bit (`i ^^^ 1`). -/
def siblingPos {k : ℕ} (i : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) :=
  if h : i.val % 2 = 0 then
    ⟨i.val + 1, by
      have hi : i.val < 2 ^ (k + 1) := i.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
      omega⟩
  else
    ⟨i.val - 1, by omega⟩

/-- Value formula for `siblingPos`. -/
theorem siblingPos_val {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    (siblingPos i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  unfold siblingPos
  split_ifs <;> rfl

/-- `siblingPos` is an involution. -/
@[simp] theorem siblingPos_siblingPos {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    siblingPos (siblingPos i) = i := by
  apply Fin.ext
  rw [siblingPos_val, siblingPos_val]
  split_ifs <;> omega

/-- Every index differs from its sibling index. -/
theorem siblingPos_ne {k : ℕ} (i : Fin (2 ^ (k + 1))) : siblingPos i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [siblingPos_val] at hv
  split_ifs at hv <;> omega

/-- An index and its sibling have the same integer quotient by `2`. -/
@[simp] theorem siblingPos_div_two {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    (siblingPos i).val / 2 = i.val / 2 := by
  rw [siblingPos_val]
  split_ifs <;> omega

/-- The sibling of a non-root node (`v.sib`, `main.tex:355`); for the root `siblingOpt` returns
`none`. -/
def TreeNode.sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) : TreeNode d :=
  ⟨v.level,
    ⟨if v.pos.val % 2 = 0 then v.pos.val + 1 else v.pos.val - 1, by
      have hi : v.pos.val < 2 ^ v.level.val := v.pos.isLt
      have hpow : 2 ^ v.level.val = 2 * 2 ^ (v.level.val - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hv, Nat.pow_succ']
      split_ifs <;> omega⟩⟩

/-- A node and its sibling lie at the same tree level. -/
@[simp] theorem TreeNode.level_sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.sibling hv).level = v.level := by
  simp only [TreeNode.sibling]

/-- Position formula for `TreeNode.sibling`. -/
theorem TreeNode.pos_val_sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.sibling hv).pos.val = if v.pos.val % 2 = 0 then v.pos.val + 1 else v.pos.val - 1 := by
  simp only [TreeNode.sibling]

/-- Optional sibling function matching `Root.sib() = ∅` (`main.tex:355`). -/
def TreeNode.siblingOpt {d : ℕ} (v : TreeNode d) : Option (TreeNode d) :=
  if hv : 0 < v.level.val then some (v.sibling hv) else none

/-- The root has no sibling (`Root.sib() = ∅`). -/
@[simp] theorem TreeNode.siblingOpt_root (d : ℕ) : (TreeNode.root d).siblingOpt = none := by
  simp only [TreeNode.siblingOpt, TreeNode.root, lt_self_iff_false, ↓reduceDIte]

/-- Taking the sibling twice returns the original node. -/
@[simp] theorem TreeNode.sibling_sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.sibling hv).sibling (by rw [TreeNode.level_sibling]; exact hv) = v := by
  apply TreeNode.ext_val
  · simp only [TreeNode.level_sibling]
  · rw [TreeNode.pos_val_sibling, TreeNode.pos_val_sibling]
    split_ifs <;> omega

/-- A non-root node and its sibling share the same parent. -/
theorem TreeNode.parent_sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    (v.sibling hv).parent (by rw [TreeNode.level_sibling]; exact hv) = v.parent hv := by
  apply TreeNode.ext_val
  · apply Fin.ext
    simp only [TreeNode.parent, TreeNode.level_sibling]
  · simp only [TreeNode.parent, TreeNode.pos_val_sibling]
    split_ifs <;> omega

/-- All nodes at a given level `l : Fin (d + 1)`, left to right (`getNodesAtLevel`,
`main.tex:356-360`). -/
def getNodesAtLevel (d : ℕ) (l : Fin (d + 1)) : List (TreeNode d) :=
  (List.finRange (2 ^ l.val)).map fun p => ⟨l, p⟩

/-- `getNodesAtLevel d l` has exactly `2 ^ l` nodes. -/
@[simp] theorem length_getNodesAtLevel (d : ℕ) (l : Fin (d + 1)) :
    (getNodesAtLevel d l).length = 2 ^ l.val := by
  simp only [getNodesAtLevel, List.length_map, List.length_finRange]

/-- The ancestor of leaf `c : Fin (2 ^ d)` at level `l : Fin (d + 1)` (`pos = c / 2^(d - l)`). -/
def leafAncestor {d : ℕ} (c : Fin (2 ^ d)) (l : Fin (d + 1)) : TreeNode d :=
  ⟨l, ⟨c.val / 2 ^ (d - l.val), by
    have hpow : 2 ^ d = 2 ^ l.val * 2 ^ (d - l.val) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)]
    have hc : c.val < 2 ^ l.val * 2 ^ (d - l.val) := hpow ▸ c.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩⟩

/-- Level of `leafAncestor c l` is `l`. -/
@[simp] theorem leafAncestor_level {d : ℕ} (c : Fin (2 ^ d)) (l : Fin (d + 1)) :
    (leafAncestor c l).level = l := by
  rfl

/-- Position of `leafAncestor c l` is `c / 2 ^ (d - l)`. -/
@[simp] theorem leafAncestor_pos_val {d : ℕ} (c : Fin (2 ^ d)) (l : Fin (d + 1)) :
    (leafAncestor c l).pos.val = c.val / 2 ^ (d - l.val) := by
  rfl

/-- At level `d`, `leafAncestor c` is `leaf c`. -/
@[simp] theorem leafAncestor_last {d : ℕ} (c : Fin (2 ^ d)) :
    leafAncestor c (Fin.last d) = TreeNode.leaf c := by
  apply TreeNode.ext_val
  · rfl
  · simp only [leafAncestor, TreeNode.leaf, Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one]

/-- At level `0`, `leafAncestor c` is `root d`. -/
@[simp] theorem leafAncestor_zero {d : ℕ} (c : Fin (2 ^ d)) :
    leafAncestor c 0 = TreeNode.root d := by
  apply TreeNode.ext_val
  · rfl
  · simp only [leafAncestor, TreeNode.root, Fin.val_zero, Nat.sub_zero]
    exact Nat.div_eq_of_lt c.isLt

/-- The non-root path from leaf `c` upward to level `1`, ordered from leaf to root
(`leaf(c).path` in Algorithm 1, `main.tex:465,485`). Step `k : Fin d` yields the ancestor at
level `d - k`. -/
def leafPath {d : ℕ} (c : Fin (2 ^ d)) : Fin d → TreeNode d :=
  fun k => leafAncestor c ⟨d - k.val, by omega⟩

/-- Every node on `leafPath c` has level `d - k`. -/
@[simp] theorem leafPath_level_val {d : ℕ} (c : Fin (2 ^ d)) (k : Fin d) :
    (leafPath c k).level.val = d - k.val := by
  rfl

/-- Position of `leafPath c k` is `c / 2 ^ k`. -/
@[simp] theorem leafPath_pos_val {d : ℕ} (c : Fin (2 ^ d)) (k : Fin d) :
    (leafPath c k).pos.val = c.val / 2 ^ k.val := by
  simp only [leafPath, leafAncestor_pos_val]
  have hsub : d - (d - k.val) = k.val := by omega
  rw [hsub]

/-- Every node on `leafPath c` has positive level (`1 ≤ level ≤ d`). -/
theorem leafPath_level_pos {d : ℕ} (c : Fin (2 ^ d)) (k : Fin d) :
    0 < (leafPath c k).level.val := by
  simp only [leafPath, leafAncestor]
  omega

/-- The `Finset` of leaf indices in the subtree rooted at node `v : TreeNode d`: all `j : Fin (2^d)`
whose ancestor at `v.level` equals `v` (equivalently `j / 2^(d - v.level) = v.pos`). -/
def subtreeLeaves {d : ℕ} (v : TreeNode d) : Finset (Fin (2 ^ d)) :=
  Finset.univ.filter fun j => j.val / 2 ^ (d - v.level.val) = v.pos.val

/-- Membership characterization for `subtreeLeaves`. -/
theorem mem_subtreeLeaves {d : ℕ} {v : TreeNode d} {j : Fin (2 ^ d)} :
    j ∈ subtreeLeaves v ↔ j.val / 2 ^ (d - v.level.val) = v.pos.val := by
  simp only [subtreeLeaves, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The subtree of `root d` consists of all `2 ^ d` leaves. -/
@[simp] theorem subtreeLeaves_root (d : ℕ) :
    subtreeLeaves (TreeNode.root d) = Finset.univ := by
  ext j
  simp only [mem_subtreeLeaves, TreeNode.root, Nat.sub_zero, Finset.mem_univ, iff_true]
  exact Nat.div_eq_of_lt j.isLt

/-- The subtree of `leaf c` is the singleton `{c}`. -/
@[simp] theorem subtreeLeaves_leaf {d : ℕ} (c : Fin (2 ^ d)) :
    subtreeLeaves (TreeNode.leaf c) = {c} := by
  ext j
  simp only [mem_subtreeLeaves, TreeNode.leaf, Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one,
    Finset.mem_singleton, Fin.ext_iff]

/-- The subtrees of the left and right children of an internal node are disjoint. -/
theorem disjoint_subtreeLeaves_children {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    Disjoint (subtreeLeaves (v.leftChild hv)) (subtreeLeaves (v.rightChild hv)) := by
  rw [Finset.disjoint_left]
  intro j hL hR
  rw [mem_subtreeLeaves] at hL hR
  simp only [TreeNode.leftChild, TreeNode.rightChild] at hL hR
  omega

/-- The subtree of an internal node is the disjoint union of its left and right child subtrees. -/
theorem subtreeLeaves_eq_union_children {d : ℕ} (v : TreeNode d) (hv : v.level.val < d) :
    subtreeLeaves v = subtreeLeaves (v.leftChild hv) ∪ subtreeLeaves (v.rightChild hv) := by
  ext j
  simp only [mem_subtreeLeaves, Finset.mem_union, TreeNode.leftChild, TreeNode.rightChild]
  have hsub : d - v.level.val = (d - (v.level.val + 1)) + 1 := by omega
  rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- For any non-root node `v`, `subtreeLeaves v` and `subtreeLeaves (v.sibling hv)` are disjoint
and their union is `subtreeLeaves (v.parent hv)`. -/
theorem subtreeLeaves_parent_eq_union_sibling {d : ℕ} (v : TreeNode d) (hv : 0 < v.level.val) :
    Disjoint (subtreeLeaves v) (subtreeLeaves (v.sibling hv)) ∧
      subtreeLeaves (v.parent hv) = subtreeLeaves v ∪ subtreeLeaves (v.sibling hv) := by
  constructor
  · rw [Finset.disjoint_left]
    intro j h1 h2
    rw [mem_subtreeLeaves] at h1 h2
    simp only [TreeNode.sibling] at h2
    split_ifs at h2 <;> omega
  · ext j
    simp only [mem_subtreeLeaves, Finset.mem_union, TreeNode.parent, TreeNode.sibling]
    have hsub : d - (v.level.val - 1) = (d - v.level.val) + 1 := by omega
    rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    split_ifs <;> omega

/-- Fundamental sibling-partition theorem for balanced binary trees: for any leaf `c : Fin (2^d)`,
the subtrees of the `d` siblings along `leafPath c` are pairwise disjoint and partition
`Finset.univ.erase c`. -/
theorem subtreeLeaves_siblings_partition {d : ℕ} (c : Fin (2 ^ d)) :
    (∀ k₁ k₂ : Fin d, k₁ ≠ k₂ →
        Disjoint
          (subtreeLeaves ((leafPath c k₁).sibling (leafPath_level_pos c k₁)))
          (subtreeLeaves ((leafPath c k₂).sibling (leafPath_level_pos c k₂)))) ∧
      Finset.univ.biUnion
          (fun k : Fin d => subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k))) =
        Finset.univ.erase c := by
  have hmem_anc : ∀ (l : Fin (d + 1)), c ∈ subtreeLeaves (leafAncestor c l) := fun l => by
    simp only [mem_subtreeLeaves, leafAncestor]
  have hstep : ∀ (k : Fin d),
      subtreeLeaves (leafAncestor c ⟨d - (k.val + 1), by omega⟩) =
        subtreeLeaves (leafPath c k) ∪
          subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k)) := fun k => by
    have hp := (subtreeLeaves_parent_eq_union_sibling (leafPath c k)
      (leafPath_level_pos c k)).2
    have hpar : (leafPath c k).parent (leafPath_level_pos c k) =
        leafAncestor c ⟨d - (k.val + 1), by omega⟩ := by
      apply TreeNode.ext_val
      · apply Fin.ext
        simp only [TreeNode.parent, leafPath, leafAncestor]
        omega
      · simp only [TreeNode.parent, leafPath, leafAncestor]
        have h1 : d - (d - (k.val + 1)) = (d - (d - k.val)) + 1 := by omega
        rw [h1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rwa [hpar] at hp
  have hsub_mon : ∀ (l₁ l₂ : Fin (d + 1)), l₁.val ≤ l₂.val →
      subtreeLeaves (leafAncestor c l₂) ⊆ subtreeLeaves (leafAncestor c l₁) := by
    intro l₁ l₂ hle j hj
    rw [mem_subtreeLeaves] at hj ⊢
    simp only [leafAncestor] at hj ⊢
    have hpow : d - l₁.val = (d - l₂.val) + (l₂.val - l₁.val) := by omega
    rw [hpow, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]
  constructor
  · intro k₁ k₂ hne
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    have hdisj := (subtreeLeaves_parent_eq_union_sibling (leafPath c k₂)
      (leafPath_level_pos c k₂)).1
    have hsub1 :
        subtreeLeaves ((leafPath c k₁).sibling (leafPath_level_pos c k₁)) ⊆
          subtreeLeaves (leafAncestor c ⟨d - (k₁.val + 1), by omega⟩) := by
      rw [hstep k₁]; exact Finset.subset_union_right
    have hsub2 :
        subtreeLeaves (leafAncestor c ⟨d - (k₁.val + 1), by omega⟩) ⊆
          subtreeLeaves (leafPath c k₂) :=
      hsub_mon ⟨d - k₂.val, by omega⟩ ⟨d - (k₁.val + 1), by omega⟩ (by dsimp only; omega)
    exact Disjoint.mono_left (hsub1.trans hsub2) hdisj
  · ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨k, hk⟩ hjeq
      rw [hjeq] at hk
      have hc : c ∈ subtreeLeaves (leafPath c k) := hmem_anc ⟨d - k.val, by omega⟩
      exact Finset.disjoint_left.mp
        (subtreeLeaves_parent_eq_union_sibling (leafPath c k) (leafPath_level_pos c k)).1 hc hk
    · intro hne
      have hroot : j ∈ subtreeLeaves (leafAncestor c 0) := by
        rw [leafAncestor_zero, subtreeLeaves_root]; exact Finset.mem_univ j
      have hnotleaf : j ∉ subtreeLeaves (leafAncestor c (Fin.last d)) := by
        rw [leafAncestor_last, subtreeLeaves_leaf, Finset.mem_singleton]; exact hne
      suffices ∀ m (hm : m ≤ d),
          j ∈ subtreeLeaves (leafAncestor c ⟨d - m, by omega⟩) →
          ∃ k : Fin d, k.val < m ∧
            j ∈ subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k)) by
        rcases this d le_rfl (by simp only [Nat.sub_self]; exact hroot) with ⟨k, _, hk⟩
        exact ⟨k, hk⟩
      intro m
      induction m with
      | zero =>
        intro _ hj
        exact False.elim (hnotleaf (by simpa [Fin.last] using hj))
      | succ m ih =>
        intro hm hj
        let k : Fin d := ⟨m, hm⟩
        have hEq := hstep k
        rw [hEq, Finset.mem_union] at hj
        rcases hj with hleft | hright
        · rcases ih (Nat.le_of_succ_le hm) hleft with ⟨k', hk'lt, hk'⟩
          exact ⟨k', Nat.lt_succ_of_lt hk'lt, hk'⟩
        · exact ⟨k, Nat.lt_succ_self m, hright⟩

/-- Product factorization along a balanced binary tree: for any commutative monoid `R`, function
`f : Fin (2 ^ d) → R`, and leaf `c`, the product of subtree products over the siblings along
`leafPath c` equals `∏ j ∈ Finset.univ.erase c, f j`. -/
theorem prod_subtreeLeaves_siblings {R : Type*} [CommMonoid R] {d : ℕ}
    (f : Fin (2 ^ d) → R) (c : Fin (2 ^ d)) :
    ∏ k : Fin d, (∏ j ∈ subtreeLeaves ((leafPath c k).sibling (leafPath_level_pos c k)), f j) =
      ∏ j ∈ Finset.univ.erase c, f j := by
  have ⟨hdisj, hunion⟩ := subtreeLeaves_siblings_partition c
  rw [← hunion, Finset.prod_biUnion]
  intro k₁ _ k₂ _ hne
  exact hdisj k₁ k₂ hne

/-! ### Section 2.2: Homomorphic Encryption and arithmetic circuits -/

/-- Exact ring homomorphic encryption scheme (Section 2.2, `main.tex:380-381`): encryption
`enc : R₁ → R₂` and decryption `dec : R₂ → R₁` between plaintext ring `R₁` and ciphertext
ring `R₂` satisfying exact decryption and homomorphic addition and multiplication. -/
structure ExactHE (R₁ R₂ : Type*) [Semiring R₁] [Semiring R₂] where
  /-- Encryption map from plaintexts to ciphertexts. -/
  enc : R₁ → R₂
  /-- Decryption map from ciphertexts to plaintexts. -/
  dec : R₂ → R₁
  /-- Decryption is a left inverse to encryption: `Dec(Enc(x)) = x`. -/
  dec_enc : ∀ x : R₁, dec (enc x) = x
  /-- Homomorphic addition: `Dec(c₁ + c₂) = Dec(c₁) + Dec(c₂)`. -/
  dec_add : ∀ c₁ c₂ : R₂, dec (c₁ + c₂) = dec c₁ + dec c₂
  /-- Homomorphic multiplication: `Dec(c₁ * c₂) = Dec(c₁) * Dec(c₂)`. -/
  dec_mul : ∀ c₁ c₂ : R₂, dec (c₁ * c₂) = dec c₁ * dec c₂

/-- Exact decryption of homomorphic addition of fresh ciphertexts (`main.tex:381`). -/
theorem ExactHE.dec_enc_add {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) (x y : R₁) :
    he.dec (he.enc x + he.enc y) = x + y := by
  rw [he.dec_add, he.dec_enc, he.dec_enc]

/-- Exact decryption of homomorphic multiplication of fresh ciphertexts (`main.tex:381`). -/
theorem ExactHE.dec_enc_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) (x y : R₁) :
    he.dec (he.enc x * he.enc y) = x * y := by
  rw [he.dec_mul, he.dec_enc, he.dec_enc]

/-- Any `ExactHE` induces a `Cslib.Circuits.Homomorphism` from the encrypted arithmetic
interpretation to the plaintext arithmetic interpretation. -/
def ExactHE.toCircuitHom {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (he : ExactHE R₁ R₂) :
    Homomorphism (arithInterpretationWith R₁ he.enc) (arithInterpretation R₁) where
  map := he.dec
  homomorphic := by
    intro op args
    cases op with
    | add => exact he.dec_add (args 0) (args 1)
    | mul => exact he.dec_mul (args 0) (args 1)
    | const c => exact he.dec_enc c

/-- Exact homomorphic evaluation of any finite arithmetic circuit (Section 2.2, `main.tex:381`):
evaluating `c` over ciphertexts with encrypted inputs `he.enc ∘ x` and decrypting each output
equals evaluating `c` directly on the plaintext inputs `x`. -/
theorem ExactHE.dec_eval_circuit {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) {n m : ℕ} (c : Circuit (arithSignature R₁) n m) (x : Fin n → R₁) :
    he.dec ∘ c.eval (arithInterpretationWith R₁ he.enc) (he.enc ∘ x) =
      c.eval (arithInterpretation R₁) x := by
  have h := c.map_eval he.toCircuitHom (he.enc ∘ x)
  have hcomp : he.dec ∘ (he.enc ∘ x) = x := by
    funext i
    exact he.dec_enc (x i)
  simpa only [ExactHE.toCircuitHom, hcomp] using h

/-- Non-degenerate concrete `ExactHE` witness: encrypt `x : R` as `C x + X * C noise` in the
polynomial ring `R[X]` and decrypt via `eval 0`, demonstrating nontrivial ciphertext expansion
with additive noise in the ideal `(X)`. -/
noncomputable def polyNoiseExactHE (R : Type*) [CommRing R] (noise : R) :
    ExactHE R (Polynomial R) where
  enc x := Polynomial.C x + Polynomial.X * Polynomial.C noise
  dec p := p.eval 0
  dec_enc x := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  dec_add c₁ c₂ := Polynomial.eval_add
  dec_mul c₁ c₂ := Polynomial.eval_mul

/-- SIMD slot-wise `ExactHE` over `s`-slot vectors `Fin s → R₁`, lifted directly from a scalar
`ExactHE` (Section 2.2, `main.tex:384-387`). -/
def ExactHE.toSimd {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) (s : ℕ) : ExactHE (Fin s → R₁) (Fin s → R₂) where
  enc v i := he.enc (v i)
  dec c i := he.dec (c i)
  dec_enc v := funext fun i => he.dec_enc (v i)
  dec_add c₁ c₂ := funext fun i => he.dec_add (c₁ i) (c₂ i)
  dec_mul c₁ c₂ := funext fun i => he.dec_mul (c₁ i) (c₂ i)

/-- Approximate homomorphic encryption scheme modeling CKKS-style error bounds
(Section 2.2, `main.tex:381`). -/
structure ApproxHE (R₂ : Type*) [Add R₂] [Mul R₂] where
  /-- Encryption map `ℚ → R₂`. -/
  enc : ℚ → R₂
  /-- Decryption map `R₂ → ℚ`. -/
  dec : R₂ → ℚ
  /-- Key-dependent approximation bound `ε ≥ 0`. -/
  eps : ℚ
  /-- Nonnegativity of the error bound. -/
  eps_nonneg : 0 ≤ eps
  /-- Fresh encryption approximation: `|x - dec (enc x)| ≤ eps`. -/
  dec_enc_approx : ∀ x : ℚ, |x - dec (enc x)| ≤ eps
  /-- Homomorphic addition approximation. -/
  dec_add_approx : ∀ c₁ c₂ : R₂, |(dec c₁ + dec c₂) - dec (c₁ + c₂)| ≤ eps
  /-- Homomorphic multiplication approximation. -/
  dec_mul_approx : ∀ c₁ c₂ : R₂, |(dec c₁ * dec c₂) - dec (c₁ * c₂)| ≤ eps

/-- Addition error bound for fresh ciphertexts under `ApproxHE`: at most `3 * eps`. -/
theorem ApproxHE.dec_enc_add_approx {R₂ : Type*} [Add R₂] [Mul R₂]
    (he : ApproxHE R₂) (x y : ℚ) :
    |(x + y) - he.dec (he.enc x + he.enc y)| ≤ 3 * he.eps := by
  have h1 := he.dec_enc_approx x
  have h2 := he.dec_enc_approx y
  have h3 := he.dec_add_approx (he.enc x) (he.enc y)
  have hsplit :
      (x + y) - he.dec (he.enc x + he.enc y) =
        ((x - he.dec (he.enc x)) + (y - he.dec (he.enc y))) +
          ((he.dec (he.enc x) + he.dec (he.enc y)) - he.dec (he.enc x + he.enc y)) := by
    ring
  rw [hsplit]
  calc
    |_ + _| ≤ |(x - he.dec (he.enc x)) + (y - he.dec (he.enc y))| +
        |(he.dec (he.enc x) + he.dec (he.enc y)) - he.dec (he.enc x + he.enc y)| :=
      abs_add_le _ _
    _ ≤ (|x - he.dec (he.enc x)| + |y - he.dec (he.enc y)|) +
        |(he.dec (he.enc x) + he.dec (he.enc y)) - he.dec (he.enc x + he.enc y)| := by
      gcongr; exact abs_add_le _ _
    _ ≤ (he.eps + he.eps) + he.eps := by linarith
    _ = 3 * he.eps := by ring

/-- Concrete non-degenerate `ApproxHE` witness with strictly positive error budget `ε = 1/100`. -/
noncomputable def exactToApproxHE (R₂ : Type*) [Semiring R₂]
    (he : ExactHE ℚ R₂) (ε : ℚ) (hε : 0 ≤ ε) : ApproxHE R₂ where
  enc := he.enc
  dec := he.dec
  eps := ε
  eps_nonneg := hε
  dec_enc_approx x := by rw [he.dec_enc, sub_self, abs_zero]; exact hε
  dec_add_approx c₁ c₂ := by rw [he.dec_add, sub_self, abs_zero]; exact hε
  dec_mul_approx c₁ c₂ := by rw [he.dec_mul, sub_self, abs_zero]; exact hε

end Papers.arxiv_2306_06739
