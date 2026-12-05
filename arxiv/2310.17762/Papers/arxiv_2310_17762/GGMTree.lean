module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GGM Tree, Post-Order Traversal, and Modified Korten's Reduction

Formalizes Section 3.1–3.2 and the computational history `Histree(C, f)` of Section 3.3 of
Zeyong Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform* (`arXiv:2310.17762`).

## Main definitions

* `encodeNat`, `decodeNat`: fixed-width little-endian natural-number bit encodings.
* `IsTreeVertex`, `leftChild`, `rightChild`, `IsAncestor`, `ProperLeftChildren`,
  `rootPath`, `ancestorAt`, `isRightTurn`, `postOrderLt`, `postOrderRank`, `lcaLevel`:
  perfect binary trees and their post-order traversal order `<_P`.
* `ggmStep`, `ggmNodeVal`, `ggmTreeOutput`, `allStringsLeaf`: the GGM tree construction
  and the hard truth table concatenating all `2 * n`-bit strings.
* `lexMinPreimage`, `rawHistreeAtHeight`, `rawHistreeVal`, `findFirstNoneAtHeight`,
  `kortenTermVertex`, `histree`, `kortenOutput`: modified post-order Korten reduction and
  its computational history `Histree(C, f)`.

## Main results

* `wordLt_iff_binaryValue_lt`: equivalence of `wordLt` and big-endian `binaryValue` order.
* `postOrderLt_iff_rank_lt`: exact order isomorphism between `<_P` and `postOrderRank`,
  yielding Fact 1 (`postOrderLt_of_strict_ancestor`, `postOrderLt_left_right`), strict
  linear order properties, and Fact 2 (`computableInPolyTime_postOrderLt`).
* `ggmNodeVal_add`, `ggmNodeVal_eq_foldl`: subtree composition and top-down iteration of
  GGM tree evaluation.
* `allStringsLeaf_not_in_ggm_image`: the concatenation of all `2 * n`-bit strings avoids
  the image of `GGM_T[C]` for every length-doubling map `C` (`1 ≤ n`).
* `kortenOutput_isNonImage`: correctness of modified Korten's reduction (Algorithm 1).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib.BitString Turing.MultiTapeTM

/-! ### Bit-Word Order and Fixed-Width Natural Encodings -/

/-- `binaryValue` on a cons cell splits off the most significant bit. -/
theorem binaryValue_cons (b : Bool) (w : List Bool) :
    binaryValue (b :: w) = b.toNat * 2 ^ w.length + binaryValue w := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton ws c ih =>
    rw [← List.cons_append, binaryValue_snoc, binaryValue_snoc, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

private theorem wordLt_cons (a b : Bool) (xs ys : List Bool) :
    wordLt (a :: xs) (b :: ys) = ((!a && b) || ((a == b) && wordLt xs ys)) := by
  unfold wordLt
  rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map]
  simp only [List.range_zero, List.all_nil, Bool.true_and, List.getD_cons_zero]
  congr 1
  cases a <;> cases b
  · simp only [beq_self_eq_true, Bool.true_and]
    refine List.any_congr rfl fun i => ?_
    simp only [Function.comp_apply, List.range_succ_eq_map, List.all_cons, List.all_map,
      List.getD_cons_zero, beq_self_eq_true, Bool.true_and, List.getD_cons_succ]
    rfl
  · change _ = false
    rw [List.any_eq_false]
    intro i _
    simp [List.range_succ_eq_map]
  · change _ = false
    rw [List.any_eq_false]
    intro i _
    simp [List.range_succ_eq_map]
  · simp only [beq_self_eq_true, Bool.true_and]
    refine List.any_congr rfl fun i => ?_
    simp only [Function.comp_apply, List.range_succ_eq_map, List.all_cons, List.all_map,
      List.getD_cons_zero, beq_self_eq_true, Bool.true_and, List.getD_cons_succ]
    rfl

/-- On equal-length bit lists, `wordLt` coincides with big-endian `binaryValue` order. -/
theorem wordLt_iff_binaryValue_lt {n : ℕ} {x y : List Bool}
    (hx : x.length = n) (hy : y.length = n) :
    wordLt x y = true ↔ binaryValue x < binaryValue y := by
  induction n generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp_all [wordLt, binaryValue]
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
        rw [wordLt_cons, binaryValue_cons, binaryValue_cons, hx, hy]
        have hxs : binaryValue xs < 2 ^ n := by simpa [hx] using binaryValue_lt_two_pow xs
        have hys : binaryValue ys < 2 ^ n := by simpa [hy] using binaryValue_lt_two_pow ys
        cases a <;> cases b <;> simp [ih hx hy] <;> omega

/-- Fixed-width little-endian `k`-bit encoding of a natural number `a`. -/
@[expose] def encodeNat (k a : ℕ) : List Bool :=
  lowBits k a

/-- Decoding of a little-endian bit string to a natural number. -/
@[expose] def decodeNat (bs : List Bool) : ℕ :=
  binaryValue bs.reverse

/-- `decodeNat` equals `binaryValue` of the reversed bit list. -/
theorem decodeNat_eq_binaryValue_reverse (bs : List Bool) :
    decodeNat bs = binaryValue bs.reverse := rfl

/-- `encodeNat k a` always has length `k`. -/
@[simp] theorem length_encodeNat (k a : ℕ) : (encodeNat k a).length = k :=
  length_lowBits k a

/-- `decodeNat bs` is strictly less than `2 ^ bs.length`. -/
theorem decodeNat_lt_two_pow (bs : List Bool) : decodeNat bs < 2 ^ bs.length := by
  simpa [decodeNat, List.length_reverse] using binaryValue_lt_two_pow bs.reverse

private theorem lowBits_succ_eq_cons (k a : ℕ) :
    lowBits (k + 1) a = a.testBit 0 :: lowBits k (a / 2) := by
  unfold lowBits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.testBit_succ]

/-- `decodeNat` is a left inverse to `encodeNat k` on numbers below `2 ^ k`. -/
theorem decodeNat_encodeNat {k a : ℕ} (ha : a < 2 ^ k) :
    decodeNat (encodeNat k a) = a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ k ih =>
    rw [encodeNat, lowBits_succ_eq_cons, decodeNat, List.reverse_cons, binaryValue_snoc]
    have hdiv : a / 2 < 2 ^ k := by
      rw [pow_succ'] at ha
      omega
    have hrec := ih hdiv
    rw [encodeNat, decodeNat] at hrec
    rw [hrec, Nat.testBit_zero]
    have hmod : (decide (a % 2 = 1)).toNat = a % 2 := by
      have : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hmod]
    omega

/-- `encodeNat k` is a left inverse to `decodeNat` on `k`-bit strings. -/
theorem encodeNat_decodeNat {k : ℕ} {bs : List Bool} (hbs : bs.length = k) :
    encodeNat k (decodeNat bs) = bs := by
  have hlt : decodeNat bs < 2 ^ k := hbs ▸ decodeNat_lt_two_pow bs
  have hrev : (encodeNat k (decodeNat bs)).reverse = bs.reverse := by
    apply binaryValue_injective_of_length_eq
    · simp [hbs]
    · exact decodeNat_encodeNat hlt
  exact List.reverse_injective hrev

/-! ### Perfect Binary Tree Vertices and Post-Order Traversal -/

/-- A vertex `(i, j)` lies in the perfect binary tree of height `k` when `i ≤ k` and
`j < 2 ^ i`. -/
@[expose] def IsTreeVertex (k : ℕ) (u : ℕ × ℕ) : Prop :=
  u.1 ≤ k ∧ u.2 < 2 ^ u.1

/-- Decidable test for membership in the perfect binary tree of height `k`. -/
@[expose] def isTreeVertexBool (k : ℕ) (u : ℕ × ℕ) : Bool :=
  decide (u.1 ≤ k) && decide (u.2 < 2 ^ u.1)

/-- `isTreeVertexBool` reflects `IsTreeVertex`. -/
theorem isTreeVertexBool_eq_true_iff (k : ℕ) (u : ℕ × ℕ) :
    isTreeVertexBool k u = true ↔ IsTreeVertex k u := by
  simp [isTreeVertexBool, IsTreeVertex]

/-- Boolean formula for `isTreeVertexBool`. -/
theorem isTreeVertexBool_eq (k : ℕ) (u : ℕ × ℕ) :
    isTreeVertexBool k u = (decide (u.1 ≤ k) && decide (u.2 < 2 ^ u.1)) := rfl

/-- Left child `(i + 1, 2 * j)` of vertex `(i, j)`. -/
@[expose] def leftChild (u : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 + 1, 2 * u.2)

/-- Level coordinate of `leftChild u`. -/
@[simp] theorem leftChild_fst (u : ℕ × ℕ) : (leftChild u).1 = u.1 + 1 := rfl

/-- Index coordinate of `leftChild u`. -/
@[simp] theorem leftChild_snd (u : ℕ × ℕ) : (leftChild u).2 = 2 * u.2 := rfl

/-- Right child `(i + 1, 2 * j + 1)` of vertex `(i, j)`. -/
@[expose] def rightChild (u : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 + 1, 2 * u.2 + 1)

/-- Level coordinate of `rightChild u`. -/
@[simp] theorem rightChild_fst (u : ℕ × ℕ) : (rightChild u).1 = u.1 + 1 := rfl

/-- Index coordinate of `rightChild u`. -/
@[simp] theorem rightChild_snd (u : ℕ × ℕ) : (rightChild u).2 = 2 * u.2 + 1 := rfl

/-- The left child of an internal vertex of height `k` is a vertex of height `k`. -/
theorem isTreeVertex_leftChild {k : ℕ} {u : ℕ × ℕ} (hu : IsTreeVertex k u) (hi : u.1 < k) :
    IsTreeVertex k (leftChild u) := by
  refine ⟨hi, ?_⟩
  rw [leftChild, pow_succ']
  have := hu.2
  omega

/-- The right child of an internal vertex of height `k` is a vertex of height `k`. -/
theorem isTreeVertex_rightChild {k : ℕ} {u : ℕ × ℕ} (hu : IsTreeVertex k u) (hi : u.1 < k) :
    IsTreeVertex k (rightChild u) := by
  refine ⟨hi, ?_⟩
  rw [rightChild, pow_succ']
  have := hu.2
  omega

/-- `u` is an ancestor of `v` in the binary tree. -/
@[expose] def IsAncestor (u v : ℕ × ℕ) : Prop :=
  u.1 ≤ v.1 ∧ v.2 / 2 ^ (v.1 - u.1) = u.2

/-- Ancestor relation is reflexive. -/
theorem isAncestor_refl (u : ℕ × ℕ) : IsAncestor u u := by
  simp [IsAncestor]

/-- Ancestor relation is transitive. -/
theorem isAncestor_trans {u v w : ℕ × ℕ} (huv : IsAncestor u v) (hvw : IsAncestor v w) :
    IsAncestor u w := by
  refine ⟨huv.1.trans hvw.1, ?_⟩
  have hsub : w.1 - u.1 = (w.1 - v.1) + (v.1 - u.1) := by
    have := huv.1; have := hvw.1; omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, hvw.2, huv.2]

/-- The root `(0, 0)` is an ancestor of every valid tree vertex. -/
theorem isAncestor_root {k : ℕ} {u : ℕ × ℕ} (hu : IsTreeVertex k u) :
    IsAncestor (0, 0) u :=
  ⟨Nat.zero_le _, Nat.div_eq_of_lt hu.2⟩

/-- `u` is an ancestor of its left child. -/
theorem isAncestor_leftChild (u : ℕ × ℕ) : IsAncestor u (leftChild u) := by
  simp [IsAncestor, leftChild]

/-- `u` is an ancestor of its right child. -/
theorem isAncestor_rightChild (u : ℕ × ℕ) : IsAncestor u (rightChild u) := by
  simp only [IsAncestor, rightChild, Nat.add_sub_cancel_left, pow_one]
  exact ⟨Nat.le_succ _, by omega⟩

/-- Proper left children of a vertex set `S` (Section 3.3, Definition,
`ECCC_4_4_2024.tex:527-530`). -/
def ProperLeftChildren (S : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {u | ∃ w ∈ S, leftChild w = u ∧ u ∉ S}

/-- The set of ancestors on the unique root-to-`u` path. -/
def rootPath (u : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {w | IsAncestor w u}

/-- Whether the path from root to `u* = (i*, j*)` takes a right branch at level `t < i*`. -/
@[expose] def isRightTurn (iStar jStar t : ℕ) : Bool :=
  decide (t < iStar) && jStar.testBit (iStar - 1 - t)

/-- Boolean formula for `isRightTurn`. -/
theorem isRightTurn_eq (iStar jStar t : ℕ) :
    isRightTurn iStar jStar t = (decide (t < iStar) && jStar.testBit (iStar - 1 - t)) := rfl

/-- Characterization of `isRightTurn iStar jStar t = true`. -/
theorem isRightTurn_eq_true_iff (iStar jStar t : ℕ) :
    isRightTurn iStar jStar t = true ↔ t < iStar ∧ jStar.testBit (iStar - 1 - t) = true := by
  simp [isRightTurn]

/-- The ancestor of `(i*, j*)` at level `t ≤ i*`. -/
@[expose] def ancestorAt (u : ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  (t, u.2 / 2 ^ (u.1 - t))

/-- Level coordinate of `ancestorAt u t`. -/
@[simp] theorem ancestorAt_fst (u : ℕ × ℕ) (t : ℕ) : (ancestorAt u t).1 = t := rfl

/-- Index coordinate of `ancestorAt u t`. -/
@[simp] theorem ancestorAt_snd (u : ℕ × ℕ) (t : ℕ) :
    (ancestorAt u t).2 = u.2 / 2 ^ (u.1 - t) := rfl

/-- Stepping one level down the binary representation of `j` splits off bit `i - 1 - t`. -/
theorem div_pow_sub_succ (j i t : ℕ) (ht : t < i) :
    j / 2 ^ (i - (t + 1)) = 2 * (j / 2 ^ (i - t)) + (j.testBit (i - 1 - t)).toNat := by
  have h1 : i - t = (i - (t + 1)) + 1 := by omega
  have h2 : i - 1 - t = i - (t + 1) := by omega
  rw [h1, h2, pow_succ, ← Nat.div_div_eq_div_mul]
  have hbit : (j.testBit (i - (t + 1))).toNat = (j / 2 ^ (i - (t + 1))) % 2 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (j / 2 ^ (i - (t + 1))) % 2 = 0 ∨ (j / 2 ^ (i - (t + 1))) % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [hbit]
  omega

/-- Characterization of the proper left children of the root-to-`u*` path: they are
`leftChild u*` together with the left children of ancestors `(t, j* / 2 ^ (i* - t))` where
`u*` turns right (`t < i*`). -/
theorem mem_properLeftChildren_rootPath_iff (uStar v : ℕ × ℕ) :
    v ∈ ProperLeftChildren (rootPath uStar) ↔
      v = leftChild uStar ∨
        ∃ t < uStar.1, isRightTurn uStar.1 uStar.2 t = true ∧
          v = leftChild (ancestorAt uStar t) := by
  constructor
  · rintro ⟨w, hw, rfl, hnot⟩
    by_cases hEq : w.1 = uStar.1
    · left
      have h2 : w.2 = uStar.2 := by simpa [hEq] using hw.2.symm
      rw [Prod.ext hEq h2]
    · right
      have hlt : w.1 < uStar.1 := lt_of_le_of_ne hw.1 hEq
      have hwEq : w = ancestorAt uStar w.1 := Prod.ext rfl hw.2.symm
      refine ⟨w.1, hlt, ?_, by rw [← hwEq]⟩
      simp only [isRightTurn, Bool.and_eq_true, decide_eq_true_eq, hlt, true_and]
      cases hbit : uStar.2.testBit (uStar.1 - 1 - w.1) with
      | true => rfl
      | false =>
        exfalso
        apply hnot
        refine ⟨by simp [leftChild]; omega, ?_⟩
        simp only [leftChild]
        rw [div_pow_sub_succ uStar.2 uStar.1 w.1 hlt, hbit, hw.2]
        rfl
  · rintro (rfl | ⟨t, ht, hrt, rfl⟩)
    · refine ⟨uStar, isAncestor_refl uStar, rfl, fun hanc => ?_⟩
      have := hanc.1
      simp [leftChild] at this
    · simp only [isRightTurn, Bool.and_eq_true, decide_eq_true_eq] at hrt
      refine ⟨ancestorAt uStar t, ⟨ht.le, rfl⟩, rfl, fun hanc => ?_⟩
      have h1 := hanc.2
      simp only [leftChild, ancestorAt] at h1
      rw [div_pow_sub_succ uStar.2 uStar.1 t ht, hrt.2] at h1
      simp at h1

/-! ### Post-Order Traversal Comparison (`<_P`) -/

/-- Post-order comparison `u <_P v` on vertices of a perfect binary tree (Section 3.2):
compare ancestors at `m = min u.1 v.1`; if equal, the deeper vertex precedes the shallower
one; otherwise the smaller index precedes the larger one. -/
@[expose] def postOrderLt (u v : ℕ × ℕ) : Bool :=
  let m := min u.1 v.1
  let a := u.2 >>> (u.1 - m)
  let b := v.2 >>> (v.1 - m)
  if a == b then decide (v.1 < u.1) else decide (a < b)

/-- Strict integer post-order rank in a tree of height `k`: the pair
`((j + 1) * 2 ^ (k - i), k - i)` packed into a single natural number. -/
@[expose] def postOrderRank (k : ℕ) (u : ℕ × ℕ) : ℕ :=
  (u.2 + 1) * 2 ^ (k - u.1) * (k + 1) + (k - u.1)

private theorem rightEndpoint_bounds {k i m j : ℕ} (hi : i ≤ k) (hm : m ≤ i) :
    (j / 2 ^ (i - m)) * 2 ^ (k - m) < (j + 1) * 2 ^ (k - i) ∧
      (j + 1) * 2 ^ (k - i) ≤ (j / 2 ^ (i - m) + 1) * 2 ^ (k - m) := by
  have hsub : k - m = (i - m) + (k - i) := by omega
  have hpow : 2 ^ (k - m) = 2 ^ (i - m) * 2 ^ (k - i) := by rw [hsub, pow_add]
  have hpos : 0 < 2 ^ (k - i) := Nat.two_pow_pos _
  have hpos' : 0 < 2 ^ (i - m) := Nat.two_pow_pos _
  have hlo : (j / 2 ^ (i - m)) * 2 ^ (i - m) ≤ j := Nat.div_mul_le_self j _
  have hhi : j + 1 ≤ (j / 2 ^ (i - m) + 1) * 2 ^ (i - m) := by
    have := Nat.lt_mul_div_succ j hpos'
    rw [Nat.mul_comm] at this
    omega
  constructor
  · rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  · rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hhi

/-- On vertices of height at most `k`, `postOrderLt` is strictly reflected by
`postOrderRank k`. -/
theorem postOrderLt_iff_rank_lt {k : ℕ} {u v : ℕ × ℕ} (hu : u.1 ≤ k) (hv : v.1 ≤ k) :
    postOrderLt u v = true ↔ postOrderRank k u < postOrderRank k v := by
  unfold postOrderLt postOrderRank
  dsimp only
  simp only [Nat.shiftRight_eq_div_pow]
  by_cases hle : v.1 ≤ u.1
  · have hmin : min u.1 v.1 = v.1 := Nat.min_eq_right hle
    rw [hmin, Nat.sub_self, pow_zero, Nat.div_one]
    obtain ⟨hlo, hhi⟩ := rightEndpoint_bounds hu hle (j := u.2)
    have hpow : 0 < 2 ^ (k - v.1) := Nat.two_pow_pos _
    generalize ha : u.2 / 2 ^ (u.1 - v.1) = a at hlo hhi ⊢
    by_cases hab : a = v.2
    · rw [hab] at hlo hhi ⊢
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hlt
        have hku : k - u.1 < k - v.1 := by omega
        have hmul : (u.2 + 1) * 2 ^ (k - u.1) * (k + 1) ≤
            (v.2 + 1) * 2 ^ (k - v.1) * (k + 1) := Nat.mul_le_mul_right _ hhi
        omega
      · intro hlt
        by_contra hge
        have heq : u.1 = v.1 := by omega
        have ha' : v.2 = u.2 := by rw [← hab, ← ha]; simp [heq]
        rw [heq, ha'] at hlt
        omega
    · have hbeq : (a == v.2) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hlt
        have hstep : (a + 1) * 2 ^ (k - v.1) ≤ v.2 * 2 ^ (k - v.1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (v.2 + 1) * 2 ^ (k - v.1) = v.2 * 2 ^ (k - v.1) + 2 ^ (k - v.1) := by ring
        have hstrict : (u.2 + 1) * 2 ^ (k - u.1) + 1 ≤ (v.2 + 1) * 2 ^ (k - v.1) := by omega
        have hmul := Nat.mul_le_mul_right (k + 1) hstrict
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · intro hlt
        by_contra hge
        have hstep : (v.2 + 1) * 2 ^ (k - v.1) ≤ a * 2 ^ (k - v.1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstrict : (v.2 + 1) * 2 ^ (k - v.1) + 1 ≤ (u.2 + 1) * 2 ^ (k - u.1) := by omega
        have hmul := Nat.mul_le_mul_right (k + 1) hstrict
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  · have hlt : u.1 < v.1 := by omega
    have hmin : min u.1 v.1 = u.1 := Nat.min_eq_left hlt.le
    rw [hmin, Nat.sub_self, pow_zero, Nat.div_one]
    obtain ⟨hlo, hhi⟩ := rightEndpoint_bounds hv hlt.le (j := v.2)
    have hpow : 0 < 2 ^ (k - u.1) := Nat.two_pow_pos _
    generalize hb : v.2 / 2 ^ (v.1 - u.1) = b at hlo hhi ⊢
    by_cases hab : u.2 = b
    · rw [← hab] at hlo hhi ⊢
      have hnot : ¬ v.1 < u.1 := by omega
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, hnot, false_iff, not_lt]
      have hmul : (v.2 + 1) * 2 ^ (k - v.1) * (k + 1) ≤
          (u.2 + 1) * 2 ^ (k - u.1) * (k + 1) := Nat.mul_le_mul_right _ hhi
      omega
    · have hbeq : (u.2 == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hult
        have hstep : (u.2 + 1) * 2 ^ (k - u.1) ≤ b * 2 ^ (k - u.1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstrict : (u.2 + 1) * 2 ^ (k - u.1) + 1 ≤ (v.2 + 1) * 2 ^ (k - v.1) := by omega
        have hmul := Nat.mul_le_mul_right (k + 1) hstrict
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · intro hrlt
        by_contra hge
        have hstep : (b + 1) * 2 ^ (k - u.1) ≤ u.2 * 2 ^ (k - u.1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (u.2 + 1) * 2 ^ (k - u.1) = u.2 * 2 ^ (k - u.1) + 2 ^ (k - u.1) := by ring
        have hstrict : (v.2 + 1) * 2 ^ (k - v.1) + 1 ≤ (u.2 + 1) * 2 ^ (k - u.1) := by omega
        have hmul := Nat.mul_le_mul_right (k + 1) hstrict
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

/-- `postOrderRank k` is injective on vertices of depth at most `k`. -/
theorem postOrderRank_injective {k : ℕ} {u v : ℕ × ℕ} (hu : u.1 ≤ k) (hv : v.1 ≤ k)
    (h : postOrderRank k u = postOrderRank k v) : u = v := by
  unfold postOrderRank at h
  have hmod : k - u.1 = k - v.1 := by
    have h1 := congrArg (· % (k + 1)) h
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : k - u.1 < k + 1),
      Nat.mod_eq_of_lt (by omega : k - v.1 < k + 1)] at h1
    exact h1
  have h1 : u.1 = v.1 := by omega
  have hdiv : (u.2 + 1) * 2 ^ (k - u.1) = (v.2 + 1) * 2 ^ (k - u.1) := by
    rw [← hmod] at h
    have h2 : (u.2 + 1) * 2 ^ (k - u.1) * (k + 1) =
        (v.2 + 1) * 2 ^ (k - u.1) * (k + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h2
  have h2 : u.2 = v.2 := by
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (k - u.1)) hdiv
    omega
  exact Prod.ext h1 h2

/-- `postOrderLt` is irreflexive. -/
@[simp] theorem postOrderLt_self (u : ℕ × ℕ) : postOrderLt u u = false := by
  simp [postOrderLt]

/-- `postOrderLt` is asymmetric. -/
theorem postOrderLt_asymm {u v : ℕ × ℕ} (h : postOrderLt u v = true) :
    postOrderLt v u = false := by
  let k := max u.1 v.1
  have h1 := (postOrderLt_iff_rank_lt (le_max_left _ _) (le_max_right _ _)).mp h
  by_contra h2
  simp only [Bool.not_eq_false] at h2
  have h3 := (postOrderLt_iff_rank_lt (le_max_right _ _) (le_max_left _ _)).mp h2
  omega

/-- `postOrderLt` is transitive. -/
theorem postOrderLt_trans {u v w : ℕ × ℕ}
    (huv : postOrderLt u v = true) (hvw : postOrderLt v w = true) :
    postOrderLt u w = true := by
  let k := max (max u.1 v.1) w.1
  have hu : u.1 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hv : v.1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hw : w.1 ≤ k := le_max_right _ _
  have h1 := (postOrderLt_iff_rank_lt hu hv).mp huv
  have h2 := (postOrderLt_iff_rank_lt hv hw).mp hvw
  exact (postOrderLt_iff_rank_lt hu hw).mpr (h1.trans h2)

/-- Trichotomy for `postOrderLt`: any two distinct vertices are comparable. -/
theorem postOrderLt_trichotomy (u v : ℕ × ℕ) :
    postOrderLt u v = true ∨ u = v ∨ postOrderLt v u = true := by
  let k := max u.1 v.1
  have hu : u.1 ≤ k := le_max_left _ _
  have hv : v.1 ≤ k := le_max_right _ _
  rcases lt_trichotomy (postOrderRank k u) (postOrderRank k v) with hlt | heq | hgt
  · exact Or.inl ((postOrderLt_iff_rank_lt hu hv).mpr hlt)
  · exact Or.inr (Or.inl (postOrderRank_injective hu hv heq))
  · exact Or.inr (Or.inr ((postOrderLt_iff_rank_lt hv hu).mpr hgt))

/-- **Fact 1 (part 1)** (`ECCC_4_4_2024.tex:481-483`): every strict descendant of `w` is
visited before `w` in post-order traversal. -/
theorem postOrderLt_of_strict_ancestor {w v : ℕ × ℕ} (hanc : IsAncestor w v) (hne : v ≠ w) :
    postOrderLt v w = true := by
  have hlt : w.1 < v.1 := by
    by_contra hge
    have heq : v.1 = w.1 := le_antisymm (by omega) hanc.1
    have h2 : v.2 = w.2 := by simpa [heq] using hanc.2
    exact hne (Prod.ext heq h2)
  unfold postOrderLt
  dsimp only
  rw [Nat.min_eq_right hanc.1, Nat.sub_self, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    hanc.2]
  simp [hlt]

/-- The left child of `u` strictly precedes `u` in post-order traversal. -/
theorem postOrderLt_leftChild (u : ℕ × ℕ) : postOrderLt (leftChild u) u = true :=
  postOrderLt_of_strict_ancestor (isAncestor_leftChild u) (fun h => by
    have := congrArg Prod.fst h; simp [leftChild] at this)

/-- The right child of `u` strictly precedes `u` in post-order traversal. -/
theorem postOrderLt_rightChild (u : ℕ × ℕ) : postOrderLt (rightChild u) u = true :=
  postOrderLt_of_strict_ancestor (isAncestor_rightChild u) (fun h => by
    have := congrArg Prod.fst h; simp [rightChild] at this)

/-- **Fact 1 (part 2)** (`ECCC_4_4_2024.tex:481-483`): every vertex in the left subtree of
`w` precedes every vertex in the right subtree of `w` in post-order traversal. -/
theorem postOrderLt_left_right {w u v : ℕ × ℕ}
    (hu : IsAncestor (leftChild w) u) (hv : IsAncestor (rightChild w) v) :
    postOrderLt u v = true := by
  let k := max u.1 v.1
  have hu' : u.1 ≤ k := le_max_left _ _
  have hv' : v.1 ≤ k := le_max_right _ _
  rw [postOrderLt_iff_rank_lt hu' hv']
  have h1 := (rightEndpoint_bounds hu' hu.1 (j := u.2)).2
  have h2 := (rightEndpoint_bounds hv' hv.1 (j := v.2)).1
  rw [hu.2] at h1
  rw [hv.2] at h2
  simp only [leftChild] at h1
  simp only [rightChild] at h2
  have hlt : (u.2 + 1) * 2 ^ (k - u.1) < (v.2 + 1) * 2 ^ (k - v.1) := by omega
  unfold postOrderRank
  have hmul : ((u.2 + 1) * 2 ^ (k - u.1) + 1) * (k + 1) ≤
      (v.2 + 1) * 2 ^ (k - v.1) * (k + 1) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- **Fact 2** (`ECCC_4_4_2024.tex:489-496`): deciding post-order comparison `u <_P v` is
computable in polynomial time in the tree height (depths in unary, indices in binary). -/
@[fun_prop]
theorem computableInPolyTime_postOrderLt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => postOrderLt p.1 p.2)
      (encPair (encPair encUnary encNat) (encPair encUnary encNat)) encBool := by
  let encV := encPair encUnary encNat
  let encP := encPair encV encV
  have hu1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst encV encV).fst'
  have hu2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) encP encNat :=
    (ComputableInPolyTime.fst encV encV).snd'
  have hv1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) encP encUnary :=
    (ComputableInPolyTime.snd encV encV).fst'
  have hv2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) encP encNat :=
    (ComputableInPolyTime.snd encV encV).snd'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => min p.1.1 p.2.1) encP encUnary :=
    ComputableInPolyTime.unary_min.comp (hu1.prod hv1)
  have ha : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2 >>> (p.1.1 - min p.1.1 p.2.1)) encP encNat :=
    ComputableInPolyTime.binary_shiftRight' hu2
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hu1 hm))
  have hb : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 >>> (p.2.1 - min p.1.1 p.2.1)) encP encNat :=
    ComputableInPolyTime.binary_shiftRight' hv2
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hv1 hm))
  have heq : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (p.1.2 >>> (p.1.1 - min p.1.1 p.2.1)) == (p.2.2 >>> (p.2.1 - min p.1.1 p.2.1)))
      encP encBool := by fun_prop
  have hlt1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 < p.1.1)) encP encBool :=
    ComputableInPolyTime.unary_lt.comp (hv1.prod hu1)
  have hlt2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide ((p.1.2 >>> (p.1.1 - min p.1.1 p.2.1)) < (p.2.2 >>> (p.2.1 - min p.1.1 p.2.1))))
      encP encBool :=
    ComputableInPolyTime.binary_lt' ha hb
  exact ComputableInPolyTime.ite' heq hlt1 hlt2

/-! ### Lowest Common Ancestor Level -/

/-- The level of the lowest common ancestor of `u` and `v`. -/
@[expose] def lcaLevel (u v : ℕ × ℕ) : ℕ :=
  ((List.range (min u.1 v.1 + 1)).filter fun t =>
    (u.2 >>> (u.1 - t)) == (v.2 >>> (v.1 - t))).getLastD 0

private theorem lca_pred_downward {u v : ℕ × ℕ} {t : ℕ} (ht : t + 1 ≤ min u.1 v.1)
    (h : u.2 / 2 ^ (u.1 - (t + 1)) = v.2 / 2 ^ (v.1 - (t + 1))) :
    u.2 / 2 ^ (u.1 - t) = v.2 / 2 ^ (v.1 - t) := by
  have hu : u.1 - t = (u.1 - (t + 1)) + 1 := by omega
  have hv : v.1 - t = (v.1 - (t + 1)) + 1 := by omega
  rw [hu, hv, pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- Properties of `lcaLevel u v` for valid tree vertices `u, v`. -/
theorem lcaLevel_spec {k : ℕ} {u v : ℕ × ℕ} (hu : IsTreeVertex k u) (hv : IsTreeVertex k v) :
    lcaLevel u v ≤ min u.1 v.1 ∧
      u.2 / 2 ^ (u.1 - lcaLevel u v) = v.2 / 2 ^ (v.1 - lcaLevel u v) ∧
      (lcaLevel u v < min u.1 v.1 →
        u.2 / 2 ^ (u.1 - (lcaLevel u v + 1)) ≠ v.2 / 2 ^ (v.1 - (lcaLevel u v + 1))) := by
  let P : ℕ → Bool := fun t => (u.2 >>> (u.1 - t)) == (v.2 >>> (v.1 - t))
  let L := (List.range (min u.1 v.1 + 1)).filter P
  have h0 : 0 ∈ L := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨Nat.succ_pos _, ?_⟩
    simp only [P, Nat.sub_zero, Nat.shiftRight_eq_div_pow, beq_iff_eq,
      Nat.div_eq_of_lt hu.2, Nat.div_eq_of_lt hv.2]
  have hne : L ≠ [] := List.ne_nil_of_mem h0
  have hlast : lcaLevel u v = L.getLast hne := by
    change L.getLastD 0 = L.getLast hne
    have haux : ∀ (l : List ℕ) (h : l ≠ []), l.getLastD 0 = l.getLast h := by
      intro l h
      induction l with
      | nil => exact absurd rfl h
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => exact ih (List.cons_ne_nil y ys)
    exact haux L hne
  have hmem : lcaLevel u v ∈ L := hlast ▸ List.getLast_mem hne
  rw [List.mem_filter, List.mem_range] at hmem
  have hle : lcaLevel u v ≤ min u.1 v.1 := Nat.lt_succ_iff.mp hmem.1
  have heq : u.2 / 2 ^ (u.1 - lcaLevel u v) = v.2 / 2 ^ (v.1 - lcaLevel u v) := by
    simpa [P, Nat.shiftRight_eq_div_pow] using hmem.2
  refine ⟨hle, heq, fun hlt hsame => ?_⟩
  have hsucc : lcaLevel u v + 1 ∈ L := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, by simpa [P, Nat.shiftRight_eq_div_pow] using hsame⟩
  have hsorted : L.Pairwise (· < ·) :=
    List.Pairwise.filter P List.pairwise_lt_range
  have hle_last : ∀ x ∈ L, x ≤ L.getLast hne := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hEq | hLt
    · simp [hEq]
    · exact (List.pairwise_iff_getElem.mp hsorted i (L.length - 1) hi
        (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) hLt).le
  have := hle_last (lcaLevel u v + 1) hsucc
  omega

/-- When `u <_P v` and `lcaLevel u v < min u.1 v.1`, `u` branches left and `v` branches
right at `lcaLevel u v`. -/
theorem lcaLevel_branch_of_postOrderLt {k : ℕ} {u v : ℕ × ℕ}
    (hu : IsTreeVertex k u) (hv : IsTreeVertex k v)
    (huv : postOrderLt u v = true) (hlt : lcaLevel u v < min u.1 v.1) :
    u.2.testBit (u.1 - 1 - lcaLevel u v) = false ∧
      v.2.testBit (v.1 - 1 - lcaLevel u v) = true := by
  obtain ⟨_, heq, hne⟩ := lcaLevel_spec hu hv
  have hneq := hne hlt
  have hu_lt : lcaLevel u v < u.1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hv_lt : lcaLevel u v < v.1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hdu := div_pow_sub_succ u.2 u.1 (lcaLevel u v) hu_lt
  have hdv := div_pow_sub_succ v.2 v.1 (lcaLevel u v) hv_lt
  rw [heq] at hdu
  cases hbu : u.2.testBit (u.1 - 1 - lcaLevel u v) <;>
    cases hbv : v.2.testBit (v.1 - 1 - lcaLevel u v)
  · simp [hbu, hbv] at hdu hdv; exact absurd (hdu.trans hdv.symm) hneq
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hancU : IsAncestor (rightChild (ancestorAt v (lcaLevel u v))) u := by
      refine ⟨by simp [rightChild, ancestorAt]; omega, ?_⟩
      simp [rightChild, ancestorAt, hdu, hbu]
    have hancV : IsAncestor (leftChild (ancestorAt v (lcaLevel u v))) v := by
      refine ⟨by simp [leftChild, ancestorAt]; omega, ?_⟩
      simp [leftChild, ancestorAt, hdv, hbv]
    have hvu := postOrderLt_left_right hancV hancU
    rw [postOrderLt_asymm huv] at hvu
    exact Bool.noConfusion hvu
  · simp [hbu, hbv] at hdu hdv; exact absurd (hdu.trans hdv.symm) hneq

/-- `lcaLevel` is unchanged when moving from `u` to either child of `u`, provided
`u <_P u*`. -/
theorem lcaLevel_child_eq {k : ℕ} {u uStar : ℕ × ℕ}
    (hu : IsTreeVertex k u) (huStar : IsTreeVertex k uStar) (hi : u.1 < k)
    (hlt : postOrderLt u uStar = true) (b : Bool) :
    let c := if b then rightChild u else leftChild u
    lcaLevel c uStar = lcaLevel u uStar := by
  intro c
  have hc : IsTreeVertex k c := by
    cases b <;> simp only [c, ↓reduceIte, Bool.false_eq_true]
    · exact isTreeVertex_leftChild hu hi
    · exact isTreeVertex_rightChild hu hi
  have hc1 : c.1 = u.1 + 1 := by cases b <;> rfl
  have hc2 : c.2 / 2 = u.2 := by cases b <;> simp [c, leftChild, rightChild]; omega
  have hdiv : ∀ t ≤ u.1, c.2 / 2 ^ (c.1 - t) = u.2 / 2 ^ (u.1 - t) := by
    intro t ht
    have hsub : c.1 - t = 1 + (u.1 - t) := by omega
    rw [hsub, pow_add, pow_one, ← Nat.div_div_eq_div_mul, hc2]
  obtain ⟨hle, heq, hne⟩ := lcaLevel_spec hu huStar
  obtain ⟨hle', heq', hne'⟩ := lcaLevel_spec hc huStar
  have hnotAnc : ¬ IsAncestor u uStar := by
    intro hanc
    by_cases hEq : uStar = u
    · subst hEq; simp at hlt
    · have hbad := postOrderLt_of_strict_ancestor hanc hEq
      rw [postOrderLt_asymm hlt] at hbad
      exact Bool.noConfusion hbad
  have hl_lt_u : lcaLevel u uStar < u.1 := by
    by_contra hge
    have heql : lcaLevel u uStar = u.1 := by omega
    apply hnotAnc
    refine ⟨by omega, ?_⟩
    have := heq
    rw [heql, Nat.sub_self, pow_zero, Nat.div_one] at this
    exact this.symm
  have hl'_le_u : lcaLevel c uStar ≤ u.1 := by
    by_contra hgt
    have hu1_le : u.1 ≤ uStar.1 := by omega
    have hstep : ∀ d, u.1 + d ≤ lcaLevel c uStar →
        c.2 / 2 ^ (c.1 - (u.1 + d)) = uStar.2 / 2 ^ (uStar.1 - (u.1 + d)) →
        c.2 / 2 ^ (c.1 - u.1) = uStar.2 / 2 ^ (uStar.1 - u.1) := by
      intro d hd hEqd
      induction d with
      | zero => simpa using hEqd
      | succ d ih => exact ih (by omega) (lca_pred_downward (by omega) hEqd)
    have hagree := hstep (lcaLevel c uStar - u.1) (by omega) (by
      have hsum : u.1 + (lcaLevel c uStar - u.1) = lcaLevel c uStar := by omega
      rw [hsum]; exact heq')
    rw [hdiv u.1 le_rfl, Nat.sub_self, pow_zero, Nat.div_one] at hagree
    exact hnotAnc ⟨hu1_le, hagree.symm⟩
  apply le_antisymm
  · by_contra hgt
    have hlt_min : lcaLevel u uStar < min u.1 uStar.1 := by omega
    have hstep : ∀ d, lcaLevel u uStar + 1 + d ≤ lcaLevel c uStar →
        c.2 / 2 ^ (c.1 - (lcaLevel u uStar + 1 + d)) =
          uStar.2 / 2 ^ (uStar.1 - (lcaLevel u uStar + 1 + d)) →
        c.2 / 2 ^ (c.1 - (lcaLevel u uStar + 1)) =
          uStar.2 / 2 ^ (uStar.1 - (lcaLevel u uStar + 1)) := by
      intro d hd hEqd
      induction d with
      | zero => simpa using hEqd
      | succ d ih => exact ih (by omega) (lca_pred_downward (by omega) hEqd)
    have hsame := hstep (lcaLevel c uStar - (lcaLevel u uStar + 1)) (by omega) (by
      have hsum : lcaLevel u uStar + 1 + (lcaLevel c uStar - (lcaLevel u uStar + 1)) =
          lcaLevel c uStar := by omega
      rw [hsum]; exact heq')
    rw [hdiv (lcaLevel u uStar + 1) (by omega)] at hsame
    exact hne hlt_min hsame
  · by_contra hgt
    have hlt_min' : lcaLevel c uStar < min c.1 uStar.1 := by omega
    have hstep : ∀ d, lcaLevel c uStar + 1 + d ≤ lcaLevel u uStar →
        u.2 / 2 ^ (u.1 - (lcaLevel c uStar + 1 + d)) =
          uStar.2 / 2 ^ (uStar.1 - (lcaLevel c uStar + 1 + d)) →
        u.2 / 2 ^ (u.1 - (lcaLevel c uStar + 1)) =
          uStar.2 / 2 ^ (uStar.1 - (lcaLevel c uStar + 1)) := by
      intro d hd hEqd
      induction d with
      | zero => simpa using hEqd
      | succ d ih => exact ih (by omega) (lca_pred_downward (by omega) hEqd)
    have hsame := hstep (lcaLevel u uStar - (lcaLevel c uStar + 1)) (by omega) (by
      have hsum : lcaLevel c uStar + 1 + (lcaLevel u uStar - (lcaLevel c uStar + 1)) =
          lcaLevel u uStar := by omega
      rw [hsum]; exact heq)
    rw [← hdiv (lcaLevel c uStar + 1) (by omega)] at hsame
    exact hne' hlt_min' hsame

/-! ### The GGM Tree Construction and Hard Truth Table -/

/-- One GGM tree branching step: take the first `n` bits of `C x` on `false`, or the last
`n` bits on `true`. -/
@[expose] def ggmStep (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (bit : Bool) :
    List Bool :=
  if bit then (C x).drop n else (C x).take n

/-- Explicit formula for `ggmStep`. -/
theorem ggmStep_eq (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (bit : Bool) :
    ggmStep n C x bit = if bit then (C x).drop n else (C x).take n := rfl

/-- Value `v_{i, j}` assigned to vertex `(i, j)` in the GGM tree starting from seed `x`
(Section 3.1, Definition 7). -/
@[expose] def ggmNodeVal (n : ℕ) (C : List Bool → List Bool) (x : List Bool) :
    ℕ → ℕ → List Bool
  | 0, _ => x
  | i + 1, j => ggmStep n C (ggmNodeVal n C x i (j / 2)) (j % 2 == 1)

/-- At level `0`, `ggmNodeVal` returns the seed `x`. -/
@[simp] theorem ggmNodeVal_zero (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (j : ℕ) :
    ggmNodeVal n C x 0 j = x := rfl

/-- Output length of `ggmStep` is `n` whenever `C` maps `n`-bit inputs to `2 * n`-bit
outputs. -/
theorem length_ggmStep {n : ℕ} {C : List Bool → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n) {x : List Bool} (hx : x.length = n)
    (b : Bool) : (ggmStep n C x b).length = n := by
  cases b <;> simp [ggmStep, hC x hx] <;> omega

/-- Every GGM tree node value has length `n`. -/
theorem length_ggmNodeVal {n : ℕ} {C : List Bool → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n) {x : List Bool} (hx : x.length = n) :
    ∀ i j, (ggmNodeVal n C x i j).length = n
  | 0, _ => hx
  | i + 1, j => length_ggmStep hC (length_ggmNodeVal hC hx i (j / 2)) _

/-- `ggmNodeVal` at a left child takes the first `n` bits of `C` on the parent. -/
theorem ggmNodeVal_leftChild (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (i j : ℕ) :
    ggmNodeVal n C x (i + 1) (2 * j) = (C (ggmNodeVal n C x i j)).take n := by
  simp [ggmNodeVal, ggmStep]

/-- `ggmNodeVal` at a right child takes the remaining bits of `C` on the parent. -/
theorem ggmNodeVal_rightChild (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (i j : ℕ) :
    ggmNodeVal n C x (i + 1) (2 * j + 1) = (C (ggmNodeVal n C x i j)).drop n := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  simp [ggmNodeVal, ggmStep, h1, h2]

/-- Subtree composition law for GGM tree evaluation. -/
theorem ggmNodeVal_add (n : ℕ) (C : List Bool → List Bool) (x : List Bool) (i : ℕ) :
    ∀ d j', ggmNodeVal n C x (i + d) j' =
      ggmNodeVal n C (ggmNodeVal n C x i (j' / 2 ^ d)) d j'
  | 0, j' => by simp [ggmNodeVal]
  | d + 1, j' => by
    rw [← Nat.add_assoc, ggmNodeVal, ggmNodeVal, ggmNodeVal_add n C x i d (j' / 2)]
    rw [Nat.div_div_eq_div_mul, ← pow_succ']

/-- Top-down iterative evaluation of `ggmNodeVal n C y d j` (`Lemma lem:GGM_eval`). -/
theorem ggmNodeVal_eq_foldl (n : ℕ) (C : List Bool → List Bool) (y : List Bool) :
    ∀ d j,
      (List.range d).foldl (fun acc t => ggmStep n C acc (j.testBit (d - 1 - t))) y =
        ggmNodeVal n C y d j
  | 0, _ => rfl
  | d + 1, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hshift :
        (List.range d).foldl (fun acc t => ggmStep n C acc (j.testBit (d + 1 - 1 - t))) y =
          (List.range d).foldl
            (fun acc t => ggmStep n C acc ((j / 2).testBit (d - 1 - t))) y := by
      have hcongr : ∀ (l : List ℕ) (init : List Bool),
          (∀ t ∈ l, t < d) →
          l.foldl (fun acc t => ggmStep n C acc (j.testBit (d + 1 - 1 - t))) init =
            l.foldl (fun acc t => ggmStep n C acc ((j / 2).testBit (d - 1 - t))) init := by
        intro l init hl
        induction l generalizing init with
        | nil => rfl
        | cons t ts ih =>
          simp only [List.foldl_cons]
          have ht : t < d := hl t (List.mem_cons_self ..)
          have hidx : d + 1 - 1 - t = (d - 1 - t) + 1 := by omega
          rw [hidx, Nat.testBit_succ]
          exact ih _ fun s hs => hl s (List.mem_cons_of_mem _ hs)
      exact hcongr (List.range d) y fun t ht => List.mem_range.mp ht
    rw [hshift, ggmNodeVal_eq_foldl n C y d (j / 2)]
    have h0 : d + 1 - 1 - d = 0 := by omega
    rw [h0, Nat.testBit_zero, ggmNodeVal]
    have hbeq : decide (j % 2 = 1) = (j % 2 == 1) := by
      have : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hbeq]

/-- The GGM tree output `GGM_T[C](x)` (Section 3.1, Definition 7). -/
@[expose] def ggmTreeOutput (n k T : ℕ) (C : List Bool → List Bool) (x : List Bool) :
    List Bool :=
  (((List.range (2 ^ k)).map fun j => ggmNodeVal n C x k j).flatten).take T

/-- The `j`-th `n`-bit leaf of the canonical truth table `f` concatenating all `2 * n`-bit
strings (`T = n * 2 ^ (2 * n + 1)`). -/
@[expose] def allStringsLeaf (n j : ℕ) : List Bool :=
  if j % 2 == 0 then lowBits n (j >>> 1) else lowBits n (j >>> (n + 1))

/-- Explicit formula for `allStringsLeaf`. -/
theorem allStringsLeaf_eq (n j : ℕ) :
    allStringsLeaf n j = if j % 2 == 0 then lowBits n (j >>> 1) else lowBits n (j >>> (n + 1)) :=
  rfl

/-- Every leaf `allStringsLeaf n j` has length `n`. -/
@[simp] theorem length_allStringsLeaf (n j : ℕ) : (allStringsLeaf n j).length = n := by
  unfold allStringsLeaf
  split <;> simp

/-- Concatenating sibling leaves `2 * m` and `2 * m + 1` gives `lowBits (2 * n) m`. -/
theorem allStringsLeaf_pair (n m : ℕ) :
    allStringsLeaf n (2 * m) ++ allStringsLeaf n (2 * m + 1) = lowBits (2 * n) m := by
  have heven : (2 * m) % 2 = 0 := by omega
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  have hs1 : (2 * m) >>> 1 = m := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hs2 : (2 * m + 1) >>> (n + 1) = m >>> n := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ',
      ← Nat.div_div_eq_div_mul]
    have : (2 * m + 1) / 2 = m := by omega
    rw [this]
  simp only [allStringsLeaf, heven, hodd, beq_self_eq_true, ↓reduceIte, hs1, hs2,
    Nat.one_ne_zero, beq_iff_eq]
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [lowBits, List.length_append, List.length_map, List.length_range] at hi₁
  by_cases hin : i < n
  · rw [List.getElem_append_left (by simp [hin])]
    simp only [lowBits, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [lowBits, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [Nat.testBit_shiftRight]
    congr 1
    omega

/-- The concatenation of all `2 * n`-bit strings (`allStringsLeaf n`) is never in the
image of the height-`(2 * n + 1)` GGM tree of any length-doubling map `C` (`1 ≤ n`). -/
theorem allStringsLeaf_not_in_ggm_image {n : ℕ} (hn : 1 ≤ n)
    {C : List Bool → List Bool} (hC : ∀ x, x.length = n → (C x).length = 2 * n) :
    ∀ x : List Bool, x.length = n →
      ∃ j < 2 ^ (2 * n + 1), ggmNodeVal n C x (2 * n + 1) j ≠ allStringsLeaf n j := by
  intro x hx
  let f : (Fin n → Bool) → (Fin (2 * n) → Bool) :=
    fun a i => (C (List.ofFn a)).getD i.val false
  have hnotSurj : ¬ Function.Surjective f := by
    intro hsurj
    have hcard := Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    have hlt : 2 ^ n < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [Function.Surjective] at hnotSurj
  push Not at hnotSurj
  obtain ⟨yFn, hy⟩ := hnotSurj
  let y : List Bool := List.ofFn yFn
  have hylen : y.length = 2 * n := List.length_ofFn
  let m := decodeNat y
  have hm : m < 2 ^ (2 * n) := hylen ▸ decodeNat_lt_two_pow y
  have hlow : lowBits (2 * n) m = y := encodeNat_decodeNat hylen
  by_contra hall
  push Not at hall
  have h2m : 2 * m < 2 ^ (2 * n + 1) := by rw [pow_succ']; omega
  have h2m1 : 2 * m + 1 < 2 ^ (2 * n + 1) := by rw [pow_succ']; omega
  have hL := hall (2 * m) h2m
  have hR := hall (2 * m + 1) h2m1
  rw [ggmNodeVal_leftChild] at hL
  rw [ggmNodeVal_rightChild] at hR
  let z := ggmNodeVal n C x (2 * n) m
  have hzlen : z.length = n := length_ggmNodeVal hC hx (2 * n) m
  have hCz : C z = y := by
    rw [← List.take_append_drop n (C z), hL, hR, allStringsLeaf_pair, hlow]
  let zFn : Fin n → Bool := fun i => z[i.val]'(by omega)
  have hzEq : List.ofFn zFn = z := by
    refine List.ext_getElem (by simp [hzlen]) fun i hi₁ hi₂ => ?_
    simp [zFn]
  apply hy zFn
  ext i
  simp [f, hzEq, hCz, y, List.getD_eq_getElem?_getD]

/-! ### Modified Korten's Reduction (`Histree`) -/

/-- Lexicographically smallest `n`-bit preimage of `y` under `C`, if one exists. -/
@[expose] def lexMinPreimage (n : ℕ) (C : List Bool → List Bool) (y : List Bool) :
    Option (List Bool) :=
  ((List.range (2 ^ n)).map (binaryWord n)).find? fun x => C x == y

/-- Exact specification of `lexMinPreimage n C y = some x`. -/
theorem lexMinPreimage_eq_some_iff {n : ℕ} {C : List Bool → List Bool}
    {y x : List Bool} :
    lexMinPreimage n C y = some x ↔
      x.length = n ∧ C x = y ∧
        ∀ x' : List Bool, x'.length = n → wordLt x' x = true → C x' ≠ y := by
  unfold lexMinPreimage
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hCx, xs, ys, heq, hnone⟩
    have hCx' : C x = y := beq_iff_eq.mp hCx
    have hxmem : x ∈ (List.range (2 ^ n)).map (binaryWord n) := by
      rw [heq]; simp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxmem
    have halt : a < 2 ^ n := List.mem_range.mp ha
    have hxlen : (binaryWord n a).length = n := length_binaryWord halt
    refine ⟨hxlen, hCx', fun x' hx' hlt hCx' => ?_⟩
    have hbv : binaryValue x' < binaryValue (binaryWord n a) :=
      (wordLt_iff_binaryValue_lt hx' hxlen).mp hlt
    rw [binaryValue_binaryWord] at hbv
    have hx'eq : binaryWord n (binaryValue x') = x' := by
      apply binaryValue_injective_of_length_eq
      · rw [length_binaryWord (hbv.trans halt), hx']
      · exact binaryValue_binaryWord n _
    have htake : ((List.range (2 ^ n)).map (binaryWord n)).take a = xs := by
      have hidx : ((List.range (2 ^ n)).map (binaryWord n))[a]'(by simp [halt]) =
          binaryWord n a := by simp
      have hlen_xs : xs.length = a := by
        have hnodup : ((List.range (2 ^ n)).map (binaryWord n)).Nodup := by
          refine List.Nodup.map_on (fun b hb c hc hbc => ?_) List.nodup_range
          have := congrArg binaryValue hbc
          simpa [binaryValue_binaryWord] using this
        have h1 : ((List.range (2 ^ n)).map (binaryWord n))[xs.length]'(by
            rw [heq]; simp) = binaryWord n a := by
          simp [heq]
        exact (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans hidx.symm)
      rw [heq, ← hlen_xs, List.take_left]
    have hx'in : x' ∈ xs := by
      rw [← htake, ← hx'eq]
      have hlt_take :
          binaryValue x' < (((List.range (2 ^ n)).map (binaryWord n)).take a).length := by
        simp [halt.le, hbv]
      have hget : (((List.range (2 ^ n)).map (binaryWord n)).take a)[binaryValue x']'hlt_take =
          binaryWord n (binaryValue x') := by simp
      rw [← hget]
      exact List.getElem_mem hlt_take
    have hfalse := hnone x' hx'in
    simp [hCx'] at hfalse
  · rintro ⟨hxlen, hCx, hmin⟩
    let a := binaryValue x
    have halt : a < 2 ^ n := hxlen ▸ binaryValue_lt_two_pow x
    have hxeq : binaryWord n a = x := by
      apply binaryValue_injective_of_length_eq
      · rw [length_binaryWord halt, hxlen]
      · exact binaryValue_binaryWord n a
    refine ⟨beq_iff_eq.mpr hCx,
      (List.range a).map (binaryWord n),
      ((List.range (2 ^ n)).drop (a + 1)).map (binaryWord n), ?_, ?_⟩
    · have htake : (List.range (2 ^ n)).take a = List.range a := by
        refine List.ext_getElem (by simp [halt.le]) fun i hi₁ hi₂ => by simp
      have hdrop : (List.range (2 ^ n)).drop a = a :: (List.range (2 ^ n)).drop (a + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [halt])]
        simp
      have hsplit : List.range (2 ^ n) =
          List.range a ++ a :: (List.range (2 ^ n)).drop (a + 1) := by
        calc List.range (2 ^ n)
            = (List.range (2 ^ n)).take a ++ (List.range (2 ^ n)).drop a :=
                (List.take_append_drop a (List.range (2 ^ n))).symm
          _ = List.range a ++ a :: (List.range (2 ^ n)).drop (a + 1) := by
                rw [htake, hdrop]
      calc (List.range (2 ^ n)).map (binaryWord n)
          = (List.range a ++ a :: (List.range (2 ^ n)).drop (a + 1)).map (binaryWord n) :=
              congrArg (List.map (binaryWord n)) hsplit
        _ = (List.range a).map (binaryWord n) ++
              x :: ((List.range (2 ^ n)).drop (a + 1)).map (binaryWord n) := by
              rw [List.map_append, List.map_cons, hxeq]
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      have hba : b < a := List.mem_range.mp hb
      have hblen : (binaryWord n b).length = n := length_binaryWord (hba.trans halt)
      have hlt : wordLt (binaryWord n b) x = true := by
        rw [wordLt_iff_binaryValue_lt hblen hxlen, binaryValue_binaryWord]
        exact hba
      simp [beq_false_of_ne (hmin _ hblen hlt)]

/-- `lexMinPreimage n C y = none` iff `y` has no `n`-bit preimage under `C`. -/
theorem lexMinPreimage_eq_none_iff {n : ℕ} {C : List Bool → List Bool} {y : List Bool} :
    lexMinPreimage n C y = none ↔ ∀ x : List Bool, x.length = n → C x ≠ y := by
  unfold lexMinPreimage
  rw [List.find?_eq_none]
  constructor
  · intro h x hx hCx
    let a := binaryValue x
    have halt : a < 2 ^ n := hx ▸ binaryValue_lt_two_pow x
    have hxeq : binaryWord n a = x :=
      binaryValue_injective_of_length_eq (by rw [length_binaryWord halt, hx])
        (binaryValue_binaryWord n a)
    have hmem : x ∈ (List.range (2 ^ n)).map (binaryWord n) :=
      List.mem_map.mpr ⟨a, List.mem_range.mpr halt, hxeq⟩
    exact h x hmem (beq_iff_eq.mpr hCx)
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have hne := h (binaryWord n a) (length_binaryWord (List.mem_range.mp ha))
    simp [hne]

/-- Bottom-up evaluation of the modified Korten tree indexed by height `d = k - i` above
the leaves. -/
@[expose] def rawHistreeAtHeight (n : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) :
    ℕ → ℕ → Option (List Bool)
  | 0, j => some (f j)
  | d + 1, j =>
    match rawHistreeAtHeight n C f d (2 * j), rawHistreeAtHeight n C f d (2 * j + 1) with
    | some vL, some vR => lexMinPreimage n C (vL ++ vR)
    | _, _ => none

/-- Bottom-up value of vertex `u` in the height-`k` tree before truncation at `u*`. -/
@[expose] def rawHistreeVal (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (u : ℕ × ℕ) : Option (List Bool) :=
  rawHistreeAtHeight n C f (k - u.1) u.2

/-- Leaf evaluation of `rawHistreeVal`. -/
theorem rawHistreeVal_leaf (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    {u : ℕ × ℕ} (hu : u.1 = k) :
    rawHistreeVal n k C f u = some (f u.2) := by
  simp [rawHistreeVal, hu, rawHistreeAtHeight]

/-- Internal-node recurrence of `rawHistreeVal`. -/
theorem rawHistreeVal_internal (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    {u : ℕ × ℕ} (hu : u.1 < k) :
    rawHistreeVal n k C f u =
      match rawHistreeVal n k C f (leftChild u), rawHistreeVal n k C f (rightChild u) with
      | some vL, some vR => lexMinPreimage n C (vL ++ vR)
      | _, _ => none := by
  have hsub : k - u.1 = (k - (u.1 + 1)) + 1 := by omega
  unfold rawHistreeVal
  rw [hsub, rawHistreeAtHeight]
  rfl

/-- Every non-`none` value of `rawHistreeAtHeight` has length `n`. -/
theorem length_rawHistreeAtHeight {n : ℕ} {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hf : ∀ j, (f j).length = n) :
    ∀ d j v, rawHistreeAtHeight n C f d j = some v → v.length = n
  | 0, j, v, hv => by
    simp only [rawHistreeAtHeight, Option.some.injEq] at hv
    subst hv
    exact hf j
  | d + 1, j, v, hv => by
    simp only [rawHistreeAtHeight] at hv
    cases hL : rawHistreeAtHeight n C f d (2 * j) with
    | none => simp only [hL] at hv; exact nomatch hv
    | some vL =>
      cases hR : rawHistreeAtHeight n C f d (2 * j + 1) with
      | none => simp only [hL, hR] at hv; exact nomatch hv
      | some vR =>
        simp only [hL, hR] at hv
        exact (lexMinPreimage_eq_some_iff.mp hv).1

/-- Subtree GGM invariant of `rawHistreeAtHeight`: if a vertex at height `d` gets value
`some v`, then every descendant `t` steps below it has value `some (ggmNodeVal n C v t j')`. -/
theorem rawHistreeAtHeight_ggm {n : ℕ} {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n) :
    ∀ d j v, rawHistreeAtHeight n C f d j = some v →
      ∀ t ≤ d, ∀ j', j' / 2 ^ t = j →
        rawHistreeAtHeight n C f (d - t) j' = some (ggmNodeVal n C v t j')
  | d, j, v, hv, 0, _, j', hj' => by
    simp only [pow_zero, Nat.div_one] at hj'
    subst hj'
    simpa [ggmNodeVal] using hv
  | 0, _, _, _, t + 1, ht, _, _ => by omega
  | d + 1, j, v, hv, t + 1, ht, j', hj' => by
    simp only [rawHistreeAtHeight] at hv
    cases hL : rawHistreeAtHeight n C f d (2 * j) with
    | none => simp only [hL] at hv; exact nomatch hv
    | some vL =>
      cases hR : rawHistreeAtHeight n C f d (2 * j + 1) with
      | none => simp only [hL, hR] at hv; exact nomatch hv
      | some vR =>
        simp only [hL, hR] at hv
        obtain ⟨_, hCv, _⟩ := lexMinPreimage_eq_some_iff.mp hv
        have hvLlen : vL.length = n := length_rawHistreeAtHeight hf d (2 * j) vL hL
        have htake : (C v).take n = vL := by rw [hCv, List.take_left' hvLlen]
        have hdrop : (C v).drop n = vR := by rw [hCv, List.drop_left' hvLlen]
        have hsub : d + 1 - (t + 1) = d - t := by omega
        rw [hsub]
        have hstep : j' / 2 ^ t = 2 * j ∨ j' / 2 ^ t = 2 * j + 1 := by
          have : (j' / 2 ^ t) / 2 = j := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hj']
          omega
        rcases hstep with hEven | hOdd
        · have hggm := ggmNodeVal_add n C v 1 t j'
          rw [Nat.add_comm 1 t] at hggm
          have h1 : ggmNodeVal n C v 1 (j' / 2 ^ t) = vL := by
            rw [hEven, ggmNodeVal_leftChild, ggmNodeVal, htake]
          rw [hggm, h1]
          exact rawHistreeAtHeight_ggm hC hf d (2 * j) vL hL t (by omega) j' hEven
        · have hggm := ggmNodeVal_add n C v 1 t j'
          rw [Nat.add_comm 1 t] at hggm
          have h1 : ggmNodeVal n C v 1 (j' / 2 ^ t) = vR := by
            rw [hOdd, ggmNodeVal_rightChild, ggmNodeVal, hdrop]
          rw [hggm, h1]
          exact rawHistreeAtHeight_ggm hC hf d (2 * j + 1) vR hR t (by omega) j' hOdd

/-- Post-order search for the first `none` vertex in the subtree rooted at height `d` above
leaves (vertex `(k - d, j)`). -/
@[expose] def findFirstNoneAtHeight (n : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (k : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | d + 1, j =>
    match findFirstNoneAtHeight n C f k d (2 * j) with
    | some u => some u
    | none =>
      match findFirstNoneAtHeight n C f k d (2 * j + 1) with
      | some u => some u
      | none =>
        match rawHistreeAtHeight n C f (d + 1) j with
        | some _ => none
        | none => some (k - (d + 1), j)

/-- `findFirstNoneAtHeight` returns `none` iff the subtree root is non-`none`. -/
theorem findFirstNoneAtHeight_eq_none_iff (n : ℕ) (C : List Bool → List Bool)
    (f : ℕ → List Bool) (k : ℕ) :
    ∀ d j, findFirstNoneAtHeight n C f k d j = none ↔
      (rawHistreeAtHeight n C f d j).isSome = true
  | 0, j => by simp [findFirstNoneAtHeight, rawHistreeAtHeight]
  | d + 1, j => by
    simp only [findFirstNoneAtHeight, rawHistreeAtHeight]
    have ihL := findFirstNoneAtHeight_eq_none_iff n C f k d (2 * j)
    have ihR := findFirstNoneAtHeight_eq_none_iff n C f k d (2 * j + 1)
    cases hFL : findFirstNoneAtHeight n C f k d (2 * j) with
    | some u =>
      simp only [hFL, Option.some_ne_none, false_iff] at ihL
      cases hL : rawHistreeAtHeight n C f d (2 * j) with
      | none => simp
      | some _ => simp [hL] at ihL
    | none =>
      have hLsome : (rawHistreeAtHeight n C f d (2 * j)).isSome = true := ihL.mp hFL
      obtain ⟨vL, hL⟩ := Option.isSome_iff_exists.mp hLsome
      cases hFR : findFirstNoneAtHeight n C f k d (2 * j + 1) with
      | some u =>
        simp only [hFR, Option.some_ne_none, false_iff] at ihR
        cases hR : rawHistreeAtHeight n C f d (2 * j + 1) with
        | none => simp [hL]
        | some _ => simp [hR] at ihR
      | none =>
        have hRsome : (rawHistreeAtHeight n C f d (2 * j + 1)).isSome = true := ihR.mp hFR
        obtain ⟨vR, hR⟩ := Option.isSome_iff_exists.mp hRsome
        simp only [hL, hR]
        cases hP : lexMinPreimage n C (vL ++ vR) <;> simp

/-- Complete structural invariants of `findFirstNoneAtHeight`. -/
theorem findFirstNoneAtHeight_spec (n : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (k : ℕ) :
    ∀ d ≤ k, ∀ j < 2 ^ (k - d), ∀ uStar,
      findFirstNoneAtHeight n C f k d j = some uStar →
        IsTreeVertex k uStar ∧ uStar.1 < k ∧
        IsAncestor (k - d, j) uStar ∧
        rawHistreeVal n k C f uStar = none ∧
        (rawHistreeVal n k C f (leftChild uStar)).isSome = true ∧
        (rawHistreeVal n k C f (rightChild uStar)).isSome = true ∧
        ∀ v, IsTreeVertex k v → IsAncestor (k - d, j) v →
          postOrderLt v uStar = true → (rawHistreeVal n k C f v).isSome = true
  | 0, _, _, _, _, h => by simp [findFirstNoneAtHeight] at h
  | d + 1, hd, j, hj, uStar, h => by
    have hkd : k - (d + 1) + 1 = k - d := by omega
    have hjL : 2 * j < 2 ^ (k - d) := by rw [← hkd, pow_succ']; omega
    have hjR : 2 * j + 1 < 2 ^ (k - d) := by rw [← hkd, pow_succ']; omega
    have hleftEq : leftChild (k - (d + 1), j) = (k - d, 2 * j) := by
      simp [leftChild, hkd]
    have hrightEq : rightChild (k - (d + 1), j) = (k - d, 2 * j + 1) := by
      simp [rightChild, hkd]
    have hsplitAnc : ∀ v, IsAncestor (k - (d + 1), j) v →
        v = (k - (d + 1), j) ∨
          IsAncestor (k - d, 2 * j) v ∨ IsAncestor (k - d, 2 * j + 1) v := by
      intro v hv
      have hv1 := hv.1
      by_cases heq : v.1 = k - (d + 1)
      · left
        have h2 : v.2 = j := by simpa [heq] using hv.2
        exact Prod.ext heq h2
      · right
        have hdiv : (v.2 / 2 ^ (v.1 - (k - d))) / 2 = j := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          have hsub : v.1 - (k - d) + 1 = v.1 - (k - (d + 1)) := by omega
          rw [hsub]
          exact hv.2
        have : v.2 / 2 ^ (v.1 - (k - d)) = 2 * j ∨
            v.2 / 2 ^ (v.1 - (k - d)) = 2 * j + 1 := by omega
        rcases this with hE | hO
        · exact Or.inl ⟨by omega, hE⟩
        · exact Or.inr ⟨by omega, hO⟩
    have hallSome : ∀ d' ≤ k, ∀ j' < 2 ^ (k - d'),
        (rawHistreeAtHeight n C f d' j').isSome = true →
        ∀ v, IsTreeVertex k v → IsAncestor (k - d', j') v →
          (rawHistreeVal n k C f v).isSome = true := by
      intro d'
      induction d' with
      | zero =>
        intro _ j' _ _ v hv hanc
        have hv1 : v.1 = k := le_antisymm hv.1 (by simpa using hanc.1)
        simp [rawHistreeVal, hv1, rawHistreeAtHeight]
      | succ d' ih =>
        intro hd' j' hj' hsome v hv hanc
        have hanc1 := hanc.1
        have hkd' : k - (d' + 1) + 1 = k - d' := by omega
        by_cases heq : v.1 = k - (d' + 1)
        · have h2 : v.2 = j' := by simpa [heq] using hanc.2
          have hvEq : v = (k - (d' + 1), j') := Prod.ext heq h2
          subst hvEq
          have hkk : k - (k - (d' + 1)) = d' + 1 := by omega
          simpa [rawHistreeVal, hkk] using hsome
        · simp only [rawHistreeAtHeight] at hsome
          cases hL : rawHistreeAtHeight n C f d' (2 * j') with
          | none => simp only [hL] at hsome; exact nomatch hsome
          | some _ =>
            cases hR : rawHistreeAtHeight n C f d' (2 * j' + 1) with
            | none => simp only [hL, hR] at hsome; exact nomatch hsome
            | some _ =>
              have hdiv : (v.2 / 2 ^ (v.1 - (k - d'))) / 2 = j' := by
                rw [Nat.div_div_eq_div_mul, ← pow_succ]
                have hsub : v.1 - (k - d') + 1 = v.1 - (k - (d' + 1)) := by omega
                rw [hsub]
                exact hanc.2
              have : v.2 / 2 ^ (v.1 - (k - d')) = 2 * j' ∨
                  v.2 / 2 ^ (v.1 - (k - d')) = 2 * j' + 1 := by omega
              rcases this with hE | hO
              · exact ih (by omega) (2 * j') (by rw [← hkd', pow_succ']; omega) (by simp [hL])
                  v hv ⟨by omega, hE⟩
              · exact ih (by omega) (2 * j' + 1) (by rw [← hkd', pow_succ']; omega) (by simp [hR])
                  v hv ⟨by omega, hO⟩
    simp only [findFirstNoneAtHeight] at h
    cases hFL : findFirstNoneAtHeight n C f k d (2 * j) with
    | some u =>
      simp only [hFL, Option.some.injEq] at h
      subst h
      obtain ⟨huV, huLt, huAnc, huNone, huL, huR, huAll⟩ :=
        findFirstNoneAtHeight_spec n C f k d (by omega) (2 * j) hjL u hFL
      refine ⟨huV, huLt, isAncestor_trans (hleftEq ▸ isAncestor_leftChild _) huAnc,
        huNone, huL, huR, fun v hv hvAnc hlt => ?_⟩
      rcases hsplitAnc v hvAnc with rfl | hvL | hvR
      · exfalso
        have hbad := postOrderLt_of_strict_ancestor
          (isAncestor_trans (hleftEq ▸ isAncestor_leftChild _) huAnc)
          (fun hEq => by have := congrArg Prod.fst hEq; have := huAnc.1; omega)
        rw [postOrderLt_asymm hlt] at hbad
        exact Bool.noConfusion hbad
      · exact huAll v hv hvL hlt
      · exfalso
        have hbad := postOrderLt_left_right (w := (k - (d + 1), j))
          (hleftEq ▸ huAnc) (hrightEq ▸ hvR)
        rw [postOrderLt_asymm hlt] at hbad
        exact Bool.noConfusion hbad
    | none =>
      have hLsome := (findFirstNoneAtHeight_eq_none_iff n C f k d (2 * j)).mp hFL
      cases hFR : findFirstNoneAtHeight n C f k d (2 * j + 1) with
      | some u =>
        simp only [hFL, hFR, Option.some.injEq] at h
        subst h
        obtain ⟨huV, huLt, huAnc, huNone, huL, huR, huAll⟩ :=
          findFirstNoneAtHeight_spec n C f k d (by omega) (2 * j + 1) hjR u hFR
        refine ⟨huV, huLt, isAncestor_trans (hrightEq ▸ isAncestor_rightChild _) huAnc,
          huNone, huL, huR, fun v hv hvAnc hlt => ?_⟩
        rcases hsplitAnc v hvAnc with rfl | hvL | hvR
        · exfalso
          have hbad := postOrderLt_of_strict_ancestor
            (isAncestor_trans (hrightEq ▸ isAncestor_rightChild _) huAnc)
            (fun hEq => by have := congrArg Prod.fst hEq; have := huAnc.1; omega)
          rw [postOrderLt_asymm hlt] at hbad
          exact Bool.noConfusion hbad
        · exact hallSome d (by omega) (2 * j) hjL hLsome v hv hvL
        · exact huAll v hv hvR hlt
      | none =>
        have hRsome := (findFirstNoneAtHeight_eq_none_iff n C f k d (2 * j + 1)).mp hFR
        simp only [hFL, hFR] at h
        cases hCur : rawHistreeAtHeight n C f (d + 1) j with
        | some _ => simp only [hCur] at h; exact nomatch h
        | none =>
          simp only [hCur, Option.some.injEq] at h
          subst h
          have hsub1 : k - (k - (d + 1)) = d + 1 := by omega
          have hsub2 : k - (k - (d + 1) + 1) = d := by omega
          refine ⟨⟨by omega, hj⟩, by omega, isAncestor_refl _, by simp [rawHistreeVal, hsub1, hCur],
            by simp [rawHistreeVal, leftChild, hsub2, hLsome],
            by simp [rawHistreeVal, rightChild, hsub2, hRsome], fun v hv hvAnc hlt => ?_⟩
          rcases hsplitAnc v hvAnc with rfl | hvL | hvR
          · simp at hlt
          · exact hallSome d (by omega) (2 * j) hjL hLsome v hv hvL
          · exact hallSome d (by omega) (2 * j + 1) hjR hRsome v hv hvR

/-- Termination vertex `u*` of modified Korten's reduction `Korten'(C, f)`. -/
@[expose] def kortenTermVertex (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) :
    ℕ × ℕ :=
  (findFirstNoneAtHeight n C f k k 0).getD (0, 0)

/-- Computational history `Histree(C, f)` of modified Korten's reduction (Section 3.3,
Definition, `ECCC_4_4_2024.tex:521-523`). -/
@[expose] def histree (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (u : ℕ × ℕ) : Option (List Bool) :=
  if postOrderLt u (kortenTermVertex n k C f) then rawHistreeVal n k C f u else none

/-- Explicit post-order characterization of `histree`. -/
theorem histree_eq_ite (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) (u : ℕ × ℕ) :
    histree n k C f u =
      if postOrderLt u (kortenTermVertex n k C f) then rawHistreeVal n k C f u else none :=
  rfl

/-- Output string `v_{i*+1, 2j*} ++ v_{i*+1, 2j*+1}` returned by `Korten'(C, f)`. -/
@[expose] def kortenOutput (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) :
    List Bool :=
  let uStar := kortenTermVertex n k C f
  (rawHistreeVal n k C f (leftChild uStar)).getD [] ++
    (rawHistreeVal n k C f (rightChild uStar)).getD []

/-- Explicit child-concatenation formula for `kortenOutput`. -/
theorem kortenOutput_eq (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) :
    kortenOutput n k C f =
      (rawHistreeVal n k C f (leftChild (kortenTermVertex n k C f))).getD [] ++
        (rawHistreeVal n k C f (rightChild (kortenTermVertex n k C f))).getD [] :=
  rfl

/-- Whenever `f` is outside the image of the height-`k` GGM tree of `C`, `findFirstNoneAtHeight`
terminates at `some (kortenTermVertex n k C f)`. -/
theorem findFirstNoneAtHeight_root_eq_some {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j) :
    findFirstNoneAtHeight n C f k k 0 = some (kortenTermVertex n k C f) := by
  have hrootNone : rawHistreeAtHeight n C f k 0 = none := by
    cases h : rawHistreeAtHeight n C f k 0 with
    | none => rfl
    | some v =>
      exfalso
      have hvlen : v.length = n := length_rawHistreeAtHeight hf k 0 v h
      obtain ⟨j, hj, hne⟩ := hHard v hvlen
      have hleaf := rawHistreeAtHeight_ggm hC hf k 0 v h k le_rfl j (Nat.div_eq_of_lt hj)
      simp only [Nat.sub_self, rawHistreeAtHeight, Option.some.injEq] at hleaf
      exact hne hleaf.symm
  cases hfind : findFirstNoneAtHeight n C f k k 0 with
  | none =>
    have hsome := (findFirstNoneAtHeight_eq_none_iff n C f k k 0).mp hfind
    simp [hrootNone] at hsome
  | some u =>
    simp [kortenTermVertex, hfind]

/-- Correctness of modified Korten's reduction (`Algorithm 1`, `ECCC_4_4_2024.tex:498-515`):
on any hard truth table `f ∉ Im(GGM[C])`, `kortenOutput n k C f` is a `2 * n`-bit string
outside the image of `C`. -/
theorem kortenOutput_isNonImage {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j) :
    (kortenOutput n k C f).length = 2 * n ∧
      ∀ x : List Bool, x.length = n → C x ≠ kortenOutput n k C f := by
  have hfind := findFirstNoneAtHeight_root_eq_some hC hf hHard
  obtain ⟨huV, huLt, _, huNone, huL, huR, _⟩ :=
    findFirstNoneAtHeight_spec n C f k k le_rfl 0 (by simp) _ hfind
  set uStar := kortenTermVertex n k C f
  obtain ⟨vL, hvL⟩ := Option.isSome_iff_exists.mp huL
  obtain ⟨vR, hvR⟩ := Option.isSome_iff_exists.mp huR
  have hsub : k - uStar.1 = (k - (uStar.1 + 1)) + 1 := by omega
  have hvL' : rawHistreeAtHeight n C f (k - (uStar.1 + 1)) (2 * uStar.2) = some vL := hvL
  have hvR' : rawHistreeAtHeight n C f (k - (uStar.1 + 1)) (2 * uStar.2 + 1) = some vR := hvR
  have hvLlen : vL.length = n := length_rawHistreeAtHeight hf _ _ vL hvL'
  have hvRlen : vR.length = n := length_rawHistreeAtHeight hf _ _ vR hvR'
  have hout : kortenOutput n k C f = vL ++ vR := by
    simp [kortenOutput, uStar, hvL, hvR]
  rw [hout]
  refine ⟨by simp [hvLlen, hvRlen]; omega, ?_⟩
  have hnone : lexMinPreimage n C (vL ++ vR) = none := by
    unfold rawHistreeVal at huNone
    rw [hsub, rawHistreeAtHeight, hvL', hvR'] at huNone
    exact huNone
  exact lexMinPreimage_eq_none_iff.mp hnone

end Papers.arxiv_2310_17762
