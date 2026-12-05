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

public import Papers.arxiv_2310_17762.GGMTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct `Histree` Descriptions and `Π₁` Verifier

Formalizes the succinct description `D_h` (`Lemma lem:short_description`) and its `Π₁`
verifier (`Lemma lem:verify_history`) from Section 3.3 of Zeyong Li, *Symmetric
Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*
(`arXiv:2310.17762`).

## Main definitions

* `descBitLen`, `descTermVertex`, `descSlot`, `descLeftChild`, `descRightChild`,
  `descOutput`, `isValidDescBits`, `canonicalDescBits`, `evalDesc`: canonical fixed-width
  succinct description `D_h` of `Histree(C, f)` of size `2 * k + (k + 2) * n`.
* `witnessBitLen`, `verifyHistory`: `Π₁` verifier checking `D_h` against a leaf oracle `f`
  and witness `w` of length `2 * k + n`.

## Main results

* `length_canonicalDescBits`, `evalDesc_canonicalDescBits`: Lemma `lem:short_description`.
* `verifyHistory_iff`: Lemma `lem:verify_history` (`D_h` is the unique accepted bitstring).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib.BitString

/-! ### Succinct Description `D_h` (`Lemma lem:short_description`) -/

/-- Fixed bit-length of a canonical succinct description `D_h` for parameter `n` and tree
height `k`: `k` bits for `i*`, `k` bits for `j*`, `k` slots of `n` bits for proper left
children, and `2` slots of `n` bits for the two children of `u*`. -/
@[expose] def descBitLen (n k : ℕ) : ℕ :=
  2 * k + (k + 2) * n

/-- Explicit formula for `descBitLen`. -/
theorem descBitLen_eq (n k : ℕ) : descBitLen n k = 2 * k + (k + 2) * n := rfl

/-- Extract the termination vertex `u* = (i*, j*)` from a description bitstring `bs`. -/
@[expose] def descTermVertex (k : ℕ) (bs : List Bool) : ℕ × ℕ :=
  (boundedBinaryValue k (bs.take k).reverse, decodeNat ((bs.drop k).take k))

/-- Explicit formula for `descTermVertex`. -/
theorem descTermVertex_eq (k : ℕ) (bs : List Bool) :
    descTermVertex k bs =
      (boundedBinaryValue k (bs.take k).reverse, decodeNat ((bs.drop k).take k)) := rfl

/-- Extract the `t`-th proper-left-child `n`-bit slot from `bs` (`t < k`). -/
@[expose] def descSlot (n k : ℕ) (bs : List Bool) (t : ℕ) : List Bool :=
  (bs.drop (2 * k + t * n)).take n

/-- Explicit formula for `descSlot`. -/
theorem descSlot_eq (n k : ℕ) (bs : List Bool) (t : ℕ) :
    descSlot n k bs t = (bs.drop (2 * k + t * n)).take n := rfl

/-- Extract the stored left child value of `u*` from `bs`. -/
@[expose] def descLeftChild (n k : ℕ) (bs : List Bool) : List Bool :=
  (bs.drop (2 * k + k * n)).take n

/-- Explicit formula for `descLeftChild`. -/
theorem descLeftChild_eq (n k : ℕ) (bs : List Bool) :
    descLeftChild n k bs = (bs.drop (2 * k + k * n)).take n := rfl

/-- Extract the stored right child value of `u*` from `bs`. -/
@[expose] def descRightChild (n k : ℕ) (bs : List Bool) : List Bool :=
  (bs.drop (2 * k + (k + 1) * n)).take n

/-- Explicit formula for `descRightChild`. -/
theorem descRightChild_eq (n k : ℕ) (bs : List Bool) :
    descRightChild n k bs = (bs.drop (2 * k + (k + 1) * n)).take n := rfl

/-- Extract the candidate non-image `v_{i*+1, 2j*} ++ v_{i*+1, 2j*+1}` from `bs`. -/
@[expose] def descOutput (n k : ℕ) (bs : List Bool) : List Bool :=
  descLeftChild n k bs ++ descRightChild n k bs

/-- Explicit formula for `descOutput`. -/
theorem descOutput_eq (n k : ℕ) (bs : List Bool) :
    descOutput n k bs = descLeftChild n k bs ++ descRightChild n k bs := rfl

/-- Structural validity check on a candidate description `bs`: exact length, `i* < k`,
`j* < 2 ^ i*`, and every inactive slot padded with `false^n`. -/
@[expose] def isValidDescBits (n k : ℕ) (bs : List Bool) : Bool :=
  let iRaw := decodeNat (bs.take k)
  let uStar := descTermVertex k bs
  (bs.length == descBitLen n k) &&
  decide (iRaw < k) &&
  decide (uStar.2 < 2 ^ uStar.1) &&
  (List.range k).all fun t =>
    isRightTurn uStar.1 uStar.2 t || (descSlot n k bs t == List.replicate n false)

/-- Canonical succinct bitstring description `D_h` of `Histree(C, f)` (Section 3.3,
Lemma `lem:short_description`). -/
@[expose] def canonicalDescBits (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool) :
    List Bool :=
  let uStar := kortenTermVertex n k C f
  let slots := ((List.range k).map fun t =>
    if isRightTurn uStar.1 uStar.2 t then
      (rawHistreeVal n k C f (leftChild (ancestorAt uStar t))).getD (List.replicate n false)
    else
      List.replicate n false).flatten
  let vL := (rawHistreeVal n k C f (leftChild uStar)).getD (List.replicate n false)
  let vR := (rawHistreeVal n k C f (rightChild uStar)).getD (List.replicate n false)
  encodeNat k uStar.1 ++ encodeNat k uStar.2 ++ slots ++ vL ++ vR

/-- Evaluating a description `bs` at vertex `u` via GGM evaluation from its stored ancestor
(Section 3.3, Lemma `lem:short_description`). -/
@[expose] def evalDesc (n k : ℕ) (C : List Bool → List Bool) (bs : List Bool)
    (u : ℕ × ℕ) : Option (List Bool) :=
  if !isValidDescBits n k bs then none
  else
    let uStar := descTermVertex k bs
    if !postOrderLt u uStar then none
    else
      let l := lcaLevel u uStar
      if l == uStar.1 then
        let childVal :=
          if u.2.testBit (u.1 - 1 - uStar.1) then descRightChild n k bs
          else descLeftChild n k bs
        some (ggmNodeVal n C childVal (u.1 - (uStar.1 + 1)) u.2)
      else
        some (ggmNodeVal n C (descSlot n k bs l) (u.1 - (l + 1)) u.2)

/-- Explicit evaluation equation for `evalDesc`. -/
theorem evalDesc_eq (n k : ℕ) (C : List Bool → List Bool) (bs : List Bool) (u : ℕ × ℕ) :
    evalDesc n k C bs u =
      if !isValidDescBits n k bs then none
      else
        let uStar := descTermVertex k bs
        if !postOrderLt u uStar then none
        else
          let l := lcaLevel u uStar
          if l == uStar.1 then
            let childVal :=
              if u.2.testBit (u.1 - 1 - uStar.1) then descRightChild n k bs
              else descLeftChild n k bs
            some (ggmNodeVal n C childVal (u.1 - (uStar.1 + 1)) u.2)
          else
            some (ggmNodeVal n C (descSlot n k bs l) (u.1 - (l + 1)) u.2) :=
  rfl

/-- Length of `descSlot` on a valid description. -/
theorem length_descSlot_of_valid {n k : ℕ} {bs : List Bool}
    (hv : isValidDescBits n k bs = true) {t : ℕ} (ht : t < k) :
    (descSlot n k bs t).length = n := by
  have hlen : bs.length = descBitLen n k := by
    simp only [isValidDescBits, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1.1.1
  simp only [descSlot, List.length_take, List.length_drop, hlen, descBitLen]
  have hmul : (t + 1) * n ≤ (k + 2) * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Length of `descLeftChild` on a valid description. -/
theorem length_descLeftChild_of_valid {n k : ℕ} {bs : List Bool}
    (hv : isValidDescBits n k bs = true) : (descLeftChild n k bs).length = n := by
  have hlen : bs.length = descBitLen n k := by
    simp only [isValidDescBits, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1.1.1
  simp only [descLeftChild, List.length_take, List.length_drop, hlen, descBitLen]
  have : (k + 2) * n = k * n + n + n := by ring
  omega

/-- Length of `descRightChild` on a valid description. -/
theorem length_descRightChild_of_valid {n k : ℕ} {bs : List Bool}
    (hv : isValidDescBits n k bs = true) : (descRightChild n k bs).length = n := by
  have hlen : bs.length = descBitLen n k := by
    simp only [isValidDescBits, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1.1.1
  simp only [descRightChild, List.length_take, List.length_drop, hlen, descBitLen]
  have : (k + 2) * n = (k + 1) * n + n := by ring
  omega

/-- The termination vertex decoded from a valid description is an internal tree vertex. -/
theorem isTreeVertex_descTermVertex {n k : ℕ} {bs : List Bool}
    (hv : isValidDescBits n k bs = true) :
    IsTreeVertex k (descTermVertex k bs) ∧ (descTermVertex k bs).1 < k := by
  simp only [isValidDescBits, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hiRaw : binaryValue (bs.take k).reverse < k := hv.1.1.2
  have hu1 : (descTermVertex k bs).1 = binaryValue (bs.take k).reverse := by
    simp only [descTermVertex, boundedBinaryValue_eq, Nat.min_eq_right hiRaw.le]
  exact ⟨⟨by omega, hv.1.2⟩, by omega⟩

/-- Every `evalDesc` output on a valid description has length `n` (whenever `C` doubles
length). -/
theorem length_of_evalDesc_eq_some {n k : ℕ} {C : List Bool → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n) {bs : List Bool}
    (hv : isValidDescBits n k bs = true) {u : ℕ × ℕ} (hu : IsTreeVertex k u)
    {v : List Bool} (he : evalDesc n k C bs u = some v) : v.length = n := by
  unfold evalDesc at he
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
  split at he
  · exact nomatch he
  · obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
    obtain ⟨hlLe, _, _⟩ := lcaLevel_spec hu huStarV
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      apply length_ggmNodeVal hC
      split
      · exact length_descRightChild_of_valid hv
      · exact length_descLeftChild_of_valid hv
    · simp only [Option.some.injEq] at he
      subst he
      have hlk : lcaLevel u (descTermVertex k bs) < k := lt_of_le_of_lt hlLe (by omega)
      exact length_ggmNodeVal hC (length_descSlot_of_valid hv hlk) _ _

/-- Automatic GGM consistency of `evalDesc`: for any valid description `bs` and any
internal vertex `u <_P u*`, `evalDesc` at `leftChild u` and `rightChild u` equal the first
and second halves of `C (evalDesc u)`. -/
theorem evalDesc_children {n k : ℕ} {C : List Bool → List Bool}
    {bs : List Bool} (hv : isValidDescBits n k bs = true)
    {u : ℕ × ℕ} (hu : IsTreeVertex k u) (hi : u.1 < k)
    (hlt : postOrderLt u (descTermVertex k bs) = true) :
    ∃ v, evalDesc n k C bs u = some v ∧
      evalDesc n k C bs (leftChild u) = some ((C v).take n) ∧
      evalDesc n k C bs (rightChild u) = some ((C v).drop n) := by
  obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
  have hLlt : postOrderLt (leftChild u) (descTermVertex k bs) = true :=
    postOrderLt_trans (postOrderLt_leftChild u) hlt
  have hRlt : postOrderLt (rightChild u) (descTermVertex k bs) = true :=
    postOrderLt_trans (postOrderLt_rightChild u) hlt
  have hlL : lcaLevel (leftChild u) (descTermVertex k bs) = lcaLevel u (descTermVertex k bs) :=
    lcaLevel_child_eq hu huStarV hi hlt false
  have hlR : lcaLevel (rightChild u) (descTermVertex k bs) = lcaLevel u (descTermVertex k bs) :=
    lcaLevel_child_eq hu huStarV hi hlt true
  have hnotAnc : ¬ IsAncestor u (descTermVertex k bs) := by
    intro hanc
    by_cases hEq : descTermVertex k bs = u
    · rw [hEq] at hlt; simp at hlt
    · have hbad := postOrderLt_of_strict_ancestor hanc hEq
      rw [postOrderLt_asymm hlt] at hbad
      exact Bool.noConfusion hbad
  obtain ⟨hlLe, hagree, _⟩ := lcaLevel_spec hu huStarV
  have hl_lt_u : lcaLevel u (descTermVertex k bs) < u.1 := by
    by_contra hge
    have heq : lcaLevel u (descTermVertex k bs) = u.1 := by omega
    apply hnotAnc
    refine ⟨by omega, ?_⟩
    simpa [heq] using hagree.symm
  unfold evalDesc
  dsimp only
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hLlt, hRlt, hlL, hlR]
  by_cases hlEq : lcaLevel u (descTermVertex k bs) = (descTermVertex k bs).1
  · simp only [hlEq, beq_self_eq_true, ↓reduceIte]
    have hbitL : (leftChild u).2.testBit ((leftChild u).1 - 1 - (descTermVertex k bs).1) =
        u.2.testBit (u.1 - 1 - (descTermVertex k bs).1) := by
      have hidx : (leftChild u).1 - 1 - (descTermVertex k bs).1 =
          (u.1 - 1 - (descTermVertex k bs).1) + 1 := by simp; omega
      rw [hidx, leftChild_snd, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
    have hbitR : (rightChild u).2.testBit ((rightChild u).1 - 1 - (descTermVertex k bs).1) =
        u.2.testBit (u.1 - 1 - (descTermVertex k bs).1) := by
      have hidx : (rightChild u).1 - 1 - (descTermVertex k bs).1 =
          (u.1 - 1 - (descTermVertex k bs).1) + 1 := by simp; omega
      rw [hidx, rightChild_snd, Nat.testBit_succ]
      have : (2 * u.2 + 1) / 2 = u.2 := by omega
      rw [this]
    have hdL : (leftChild u).1 - ((descTermVertex k bs).1 + 1) =
        (u.1 - ((descTermVertex k bs).1 + 1)) + 1 := by simp; omega
    have hdR : (rightChild u).1 - ((descTermVertex k bs).1 + 1) =
        (u.1 - ((descTermVertex k bs).1 + 1)) + 1 := by simp; omega
    rw [hbitL, hbitR, hdL, hdR]
    refine ⟨_, rfl, ?_, ?_⟩
    · congr 1; exact ggmNodeVal_leftChild n C _ _ u.2
    · congr 1; exact ggmNodeVal_rightChild n C _ _ u.2
  · have hbeq : (lcaLevel u (descTermVertex k bs) == (descTermVertex k bs).1) = false :=
      beq_false_of_ne hlEq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hdL : (leftChild u).1 - (lcaLevel u (descTermVertex k bs) + 1) =
        (u.1 - (lcaLevel u (descTermVertex k bs) + 1)) + 1 := by simp; omega
    have hdR : (rightChild u).1 - (lcaLevel u (descTermVertex k bs) + 1) =
        (u.1 - (lcaLevel u (descTermVertex k bs) + 1)) + 1 := by simp; omega
    rw [hdL, hdR]
    refine ⟨_, rfl, ?_, ?_⟩
    · congr 1; exact ggmNodeVal_leftChild n C _ _ u.2
    · congr 1; exact ggmNodeVal_rightChild n C _ _ u.2

/-- Evaluating a valid description `bs` at `leftChild u*` returns `some (descLeftChild bs)`. -/
theorem evalDesc_leftChild_termVertex {n k : ℕ} {C : List Bool → List Bool}
    {bs : List Bool} (hv : isValidDescBits n k bs = true) :
    evalDesc n k C bs (leftChild (descTermVertex k bs)) = some (descLeftChild n k bs) := by
  obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
  have hlt := postOrderLt_leftChild (descTermVertex k bs)
  have hcV := isTreeVertex_leftChild huStarV huStarLt
  obtain ⟨hlLe, _, hne⟩ := lcaLevel_spec hcV huStarV
  have hlEq : lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) =
      (descTermVertex k bs).1 := by
    have hmin : min (leftChild (descTermVertex k bs)).1 (descTermVertex k bs).1 =
        (descTermVertex k bs).1 := by simp
    by_contra hlt'
    have h1 : lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) <
        min (leftChild (descTermVertex k bs)).1 (descTermVertex k bs).1 := by omega
    have h1' : lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) <
        (descTermVertex k bs).1 := by simpa [hmin] using h1
    have hsame : (leftChild (descTermVertex k bs)).2 /
        2 ^ ((leftChild (descTermVertex k bs)).1 -
          (lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) =
        (descTermVertex k bs).2 /
        2 ^ ((descTermVertex k bs).1 -
          (lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) := by
      have hsub : (leftChild (descTermVertex k bs)).1 -
          (lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) + 1) =
          1 + ((descTermVertex k bs).1 -
            (lcaLevel (leftChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) := by
        change (descTermVertex k bs).1 + 1 - _ = _
        omega
      rw [hsub, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      simp
    exact hne h1 hsame
  unfold evalDesc
  dsimp only
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hlEq, beq_self_eq_true]
  have h0 : (leftChild (descTermVertex k bs)).1 - 1 - (descTermVertex k bs).1 = 0 := by simp
  have hsub : (leftChild (descTermVertex k bs)).1 - ((descTermVertex k bs).1 + 1) = 0 := by simp
  rw [h0, hsub, Nat.testBit_zero]
  simp

/-- Evaluating a valid description `bs` at `rightChild u*` returns `some (descRightChild bs)`. -/
theorem evalDesc_rightChild_termVertex {n k : ℕ} {C : List Bool → List Bool}
    {bs : List Bool} (hv : isValidDescBits n k bs = true) :
    evalDesc n k C bs (rightChild (descTermVertex k bs)) = some (descRightChild n k bs) := by
  obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
  have hlt := postOrderLt_rightChild (descTermVertex k bs)
  have hcV := isTreeVertex_rightChild huStarV huStarLt
  obtain ⟨hlLe, _, hne⟩ := lcaLevel_spec hcV huStarV
  have hlEq : lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) =
      (descTermVertex k bs).1 := by
    have hmin : min (rightChild (descTermVertex k bs)).1 (descTermVertex k bs).1 =
        (descTermVertex k bs).1 := by simp
    by_contra hlt'
    have h1 : lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) <
        min (rightChild (descTermVertex k bs)).1 (descTermVertex k bs).1 := by omega
    have h1' : lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) <
        (descTermVertex k bs).1 := by simpa [hmin] using h1
    have hsame : (rightChild (descTermVertex k bs)).2 /
        2 ^ ((rightChild (descTermVertex k bs)).1 -
          (lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) =
        (descTermVertex k bs).2 /
        2 ^ ((descTermVertex k bs).1 -
          (lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) := by
      have hsub : (rightChild (descTermVertex k bs)).1 -
          (lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) + 1) =
          1 + ((descTermVertex k bs).1 -
            (lcaLevel (rightChild (descTermVertex k bs)) (descTermVertex k bs) + 1)) := by
        change (descTermVertex k bs).1 + 1 - _ = _
        omega
      rw [hsub, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      have : (2 * (descTermVertex k bs).2 + 1) / 2 = (descTermVertex k bs).2 := by omega
      simp [this]
    exact hne h1 hsame
  unfold evalDesc
  dsimp only
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hlEq, beq_self_eq_true]
  have h0 : (rightChild (descTermVertex k bs)).1 - 1 - (descTermVertex k bs).1 = 0 := by simp
  have hsub : (rightChild (descTermVertex k bs)).1 - ((descTermVertex k bs).1 + 1) = 0 := by simp
  rw [h0, hsub, Nat.testBit_zero]
  simp

/-- Evaluating a valid description `bs` at an active proper left child
`leftChild (ancestorAt u* t)` returns `some (descSlot n k bs t)`. -/
theorem evalDesc_properLeftChild {n k : ℕ} {C : List Bool → List Bool}
    {bs : List Bool} (hv : isValidDescBits n k bs = true) {t : ℕ}
    (ht : isRightTurn (descTermVertex k bs).1 (descTermVertex k bs).2 t = true) :
    evalDesc n k C bs (leftChild (ancestorAt (descTermVertex k bs) t)) =
      some (descSlot n k bs t) := by
  obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
  rw [isRightTurn_eq_true_iff] at ht
  rcases ht with ⟨htLt, htBit⟩
  let w := leftChild (ancestorAt (descTermVertex k bs) t)
  have hancR : IsAncestor (rightChild (ancestorAt (descTermVertex k bs) t))
      (descTermVertex k bs) := by
    refine ⟨by simp; omega, ?_⟩
    simp only [rightChild_fst, rightChild_snd, ancestorAt_fst, ancestorAt_snd]
    rw [div_pow_sub_succ (descTermVertex k bs).2 (descTermVertex k bs).1 t htLt, htBit]
    rfl
  have hlt : postOrderLt w (descTermVertex k bs) = true :=
    postOrderLt_left_right (isAncestor_refl w) hancR
  have hwV : IsTreeVertex k w := by
    refine ⟨by simp [w]; omega, ?_⟩
    simp only [w, leftChild_fst, leftChild_snd, ancestorAt_fst, ancestorAt_snd, pow_succ']
    have : (descTermVertex k bs).2 / 2 ^ ((descTermVertex k bs).1 - t) < 2 ^ t := by
      have hpow : 2 ^ (descTermVertex k bs).1 = 2 ^ t * 2 ^ ((descTermVertex k bs).1 - t) := by
        rw [← pow_add]; congr 1; omega
      have hlt2 := huStarV.2
      rw [hpow, Nat.mul_comm] at hlt2
      exact Nat.div_lt_of_lt_mul hlt2
    omega
  obtain ⟨hlLe, hlAgree, hlNe⟩ := lcaLevel_spec hwV huStarV
  have hw1 : w.1 = t + 1 := rfl
  have hlEq : lcaLevel w (descTermVertex k bs) = t := by
    have hdis : w.2 / 2 ^ (w.1 - (t + 1)) ≠
        (descTermVertex k bs).2 / 2 ^ ((descTermVertex k bs).1 - (t + 1)) := by
      rw [hw1, Nat.sub_self, pow_zero, Nat.div_one]
      rw [div_pow_sub_succ (descTermVertex k bs).2 (descTermVertex k bs).1 t htLt, htBit]
      simp [w]
    have hlt_t1 : lcaLevel w (descTermVertex k bs) < t + 1 := by
      by_contra hge
      have hEq : lcaLevel w (descTermVertex k bs) = t + 1 := by omega
      rw [hEq] at hlAgree
      exact hdis hlAgree
    by_contra hne_t
    have hlt_t : lcaLevel w (descTermVertex k bs) < t := by omega
    have hsame : w.2 / 2 ^ (w.1 - (lcaLevel w (descTermVertex k bs) + 1)) =
        (descTermVertex k bs).2 /
          2 ^ ((descTermVertex k bs).1 - (lcaLevel w (descTermVertex k bs) + 1)) := by
      have hsubW : w.1 - (lcaLevel w (descTermVertex k bs) + 1) =
          1 + (t - (lcaLevel w (descTermVertex k bs) + 1)) := by omega
      have hsubU : (descTermVertex k bs).1 - (lcaLevel w (descTermVertex k bs) + 1) =
          ((descTermVertex k bs).1 - t) + (t - (lcaLevel w (descTermVertex k bs) + 1)) := by omega
      rw [hsubW, hsubU, pow_add, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      simp [w]
    exact hlNe (by omega) hsame
  have hneq : (t == (descTermVertex k bs).1) = false := beq_false_of_ne (by omega)
  change evalDesc n k C bs w = some (descSlot n k bs t)
  unfold evalDesc
  dsimp only
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hlEq, hneq]
  have hsub0 : w.1 - (t + 1) = 0 := by omega
  rw [hsub0, ggmNodeVal_zero]

/-- Canonicality: two valid descriptions with the same termination vertex and identical
stored values on all active proper left children and both children of `u*` are equal. -/
theorem eq_of_isValidDescBits_eq_evalDesc {n k : ℕ}
    {bs₁ bs₂ : List Bool}
    (hv₁ : isValidDescBits n k bs₁ = true) (hv₂ : isValidDescBits n k bs₂ = true)
    (hu : descTermVertex k bs₁ = descTermVertex k bs₂)
    (hL : descLeftChild n k bs₁ = descLeftChild n k bs₂)
    (hR : descRightChild n k bs₁ = descRightChild n k bs₂)
    (hS : ∀ t < k, isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t = true →
      descSlot n k bs₁ t = descSlot n k bs₂ t) :
    bs₁ = bs₂ := by
  have hparse := fun (bs : List Bool) (hv : isValidDescBits n k bs = true) => by
    simp only [isValidDescBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true] at hv
    exact hv
  obtain ⟨⟨⟨hlen₁, hi₁⟩, hj₁⟩, hpad₁⟩ := hparse bs₁ hv₁
  obtain ⟨⟨⟨hlen₂, hi₂⟩, hj₂⟩, hpad₂⟩ := hparse bs₂ hv₂
  have hi₁' : binaryValue (bs₁.take k).reverse ≤ k := hi₁.le
  have hi₂' : binaryValue (bs₂.take k).reverse ≤ k := hi₂.le
  have hu1 : (descTermVertex k bs₁).1 = decodeNat (bs₁.take k) := by
    simp only [descTermVertex, decodeNat_eq_binaryValue_reverse, boundedBinaryValue_eq,
      Nat.min_eq_right hi₁']
  have hu2 : (descTermVertex k bs₂).1 = decodeNat (bs₂.take k) := by
    simp only [descTermVertex, decodeNat_eq_binaryValue_reverse, boundedBinaryValue_eq,
      Nat.min_eq_right hi₂']
  have htake_k : bs₁.take k = bs₂.take k := by
    have hdec : decodeNat (bs₁.take k) = decodeNat (bs₂.take k) := by
      rw [← hu1, ← hu2, hu]
    have hl1 : (bs₁.take k).length = k := by simp [hlen₁, descBitLen]; omega
    have hl2 : (bs₂.take k).length = k := by simp [hlen₂, descBitLen]; omega
    rw [← encodeNat_decodeNat hl1, ← encodeNat_decodeNat hl2, hdec]
  have hmid_k : (bs₁.drop k).take k = (bs₂.drop k).take k := by
    have hdec : decodeNat ((bs₁.drop k).take k) = decodeNat ((bs₂.drop k).take k) :=
      congrArg Prod.snd hu
    have hl1 : ((bs₁.drop k).take k).length = k := by simp [hlen₁, descBitLen]; omega
    have hl2 : ((bs₂.drop k).take k).length = k := by simp [hlen₂, descBitLen]; omega
    rw [← encodeNat_decodeNat hl1, ← encodeNat_decodeNat hl2, hdec]
  have hallSlots : ∀ t < k, descSlot n k bs₁ t = descSlot n k bs₂ t := by
    intro t ht
    cases hrt : isRightTurn (descTermVertex k bs₁).1 (descTermVertex k bs₁).2 t with
    | true => exact hS t ht hrt
    | false =>
      have h1 : descSlot n k bs₁ t = List.replicate n false := by
        rcases hpad₁ t ht with h | h
        · rw [hrt] at h; exact nomatch h
        · exact h
      have h2 : descSlot n k bs₂ t = List.replicate n false := by
        rcases hpad₂ t ht with h | h
        · rw [← hu, hrt] at h; exact nomatch h
        · exact h
      rw [h1, h2]
  refine List.ext_getElem (by omega) fun idx hidx₁ hidx₂ => ?_
  by_cases h1 : idx < k
  · have := congrArg (fun l => l[idx]?) htake_k
    simpa [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hidx₁,
      List.getElem?_eq_getElem hidx₂] using this
  · by_cases h2 : idx < 2 * k
    · have := congrArg (fun l => l[idx - k]?) hmid_k
      have hsub : idx - k < k := by omega
      have hadd : k + (idx - k) = idx := by omega
      simpa [List.getElem?_take_of_lt hsub, List.getElem?_drop, hadd,
        List.getElem?_eq_getElem hidx₁, List.getElem?_eq_getElem hidx₂] using this
    · have hn0 : 0 < n := by
        rw [hlen₁, descBitLen] at hidx₁
        by_contra h0
        have : n = 0 := by omega
        subst this
        omega
      let off := idx - 2 * k
      let slotIdx := off / n
      let bitIdx := off % n
      have hbit : bitIdx < n := Nat.mod_lt _ hn0
      have hdivAdd : slotIdx * n + bitIdx = off := by
        have := Nat.div_add_mod off n
        rw [Nat.mul_comm] at this
        exact this
      have hoff : 2 * k + slotIdx * n + bitIdx = idx := by omega
      have hslotLt : slotIdx < k + 2 := by
        rw [hlen₁, descBitLen] at hidx₁
        have : off < (k + 2) * n := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
      have hEqBlock : (bs₁.drop (2 * k + slotIdx * n)).take n =
          (bs₂.drop (2 * k + slotIdx * n)).take n := by
        by_cases hs : slotIdx < k
        · exact hallSlots slotIdx hs
        · by_cases hs' : slotIdx = k
          · rw [hs']; exact hL
          · have hs'' : slotIdx = k + 1 := by omega
            rw [hs'']; exact hR
      have := congrArg (fun l => l[bitIdx]?) hEqBlock
      simpa [List.getElem?_take_of_lt hbit, List.getElem?_drop, hoff,
        List.getElem?_eq_getElem hidx₁, List.getElem?_eq_getElem hidx₂] using this

private theorem length_rawHistreeVal_getD {n k : ℕ} {C : List Bool → List Bool}
    {f : ℕ → List Bool} (hf : ∀ j, (f j).length = n) (u : ℕ × ℕ) :
    ((rawHistreeVal n k C f u).getD (List.replicate n false)).length = n := by
  cases hv : rawHistreeVal n k C f u with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact length_rawHistreeAtHeight hf (k - u.1) u.2 v hv

/-- **Lemma `lem:short_description` (size bound)** (`ECCC_4_4_2024.tex:534-540`):
the canonical succinct description `D_h` has exact bit-length `2 * k + (k + 2) * n`. -/
theorem length_canonicalDescBits (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (hf : ∀ j, (f j).length = n) :
    (canonicalDescBits n k C f).length = descBitLen n k := by
  let slotFn : ℕ → List Bool := fun t =>
    if isRightTurn (kortenTermVertex n k C f).1 (kortenTermVertex n k C f).2 t then
      (rawHistreeVal n k C f (leftChild (ancestorAt (kortenTermVertex n k C f) t))).getD
        (List.replicate n false)
    else List.replicate n false
  have hslotLen : ∀ t, (slotFn t).length = n := by
    intro t
    dsimp only [slotFn]
    split
    · exact length_rawHistreeVal_getD hf _
    · simp
  unfold canonicalDescBits descBitLen
  simp only [List.length_append, length_encodeNat, length_rawHistreeVal_getD hf,
    List.length_flatten]
  have hsum : (((List.range k).map slotFn).map List.length).sum = k * n := by
    rw [List.map_map]
    have hconst : (List.range k).map (List.length ∘ slotFn) = List.replicate k n := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp [Function.comp_def, hslotLen i]
    rw [hconst, List.sum_replicate, smul_eq_mul]
  change k + k + (((List.range k).map slotFn).map List.length).sum + n + n = 2 * k + (k + 2) * n
  rw [hsum]
  ring

private theorem take_drop_flatten_fixed {n : ℕ} (L : List (List Bool))
    (hlen : ∀ l ∈ L, l.length = n) {t : ℕ} (ht : t < L.length) :
    (L.flatten.drop (t * n)).take n = L[t] := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    have ha : a.length = n := hlen a (List.mem_cons_self ..)
    cases t with
    | zero =>
      simp [List.take_left' ha]
    | succ t =>
      simp only [List.flatten_cons, Nat.succ_mul, Nat.add_comm (t * n) n, ← List.drop_drop,
        List.drop_left' ha]
      exact ih (fun l hl => hlen l (List.mem_cons_of_mem _ hl)) (by simpa using ht)

/-- Structural unpacking and validity of `canonicalDescBits` when `f ∉ Im(GGM[C])`. -/
theorem canonicalDescBits_valid_and_parts {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j) :
    isValidDescBits n k (canonicalDescBits n k C f) = true ∧
      descTermVertex k (canonicalDescBits n k C f) = kortenTermVertex n k C f ∧
      (∀ t < k, isRightTurn (kortenTermVertex n k C f).1 (kortenTermVertex n k C f).2 t = true →
        some (descSlot n k (canonicalDescBits n k C f) t) =
          rawHistreeVal n k C f (leftChild (ancestorAt (kortenTermVertex n k C f) t))) ∧
      some (descLeftChild n k (canonicalDescBits n k C f)) =
        rawHistreeVal n k C f (leftChild (kortenTermVertex n k C f)) ∧
      some (descRightChild n k (canonicalDescBits n k C f)) =
        rawHistreeVal n k C f (rightChild (kortenTermVertex n k C f)) := by
  have hfind := findFirstNoneAtHeight_root_eq_some hC hf hHard
  obtain ⟨huV, huLt, _, _, huL, huR, huAll⟩ :=
    findFirstNoneAtHeight_spec n C f k k le_rfl 0 (by simp) _ hfind
  simp only [Nat.sub_self] at huAll
  set uStar := kortenTermVertex n k C f
  set bs := canonicalDescBits n k C f
  let slotList := (List.range k).map fun t =>
    if isRightTurn uStar.1 uStar.2 t then
      (rawHistreeVal n k C f (leftChild (ancestorAt uStar t))).getD (List.replicate n false)
    else List.replicate n false
  have hslotListLen : ∀ l ∈ slotList, l.length = n := by
    intro l hl
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
    split
    · exact length_rawHistreeVal_getD hf _
    · simp
  have hflatLen : slotList.flatten.length = k * n := by
    rw [List.length_flatten]
    have hmap : slotList.map List.length = List.replicate k n := by
      refine List.ext_getElem (by simp [slotList]) fun i hi₁ hi₂ => ?_
      have hi' : i < slotList.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_replicate]
      exact hslotListLen _ (List.getElem_mem hi')
    rw [hmap, List.sum_replicate, smul_eq_mul]
  let vL := (rawHistreeVal n k C f (leftChild uStar)).getD (List.replicate n false)
  let vR := (rawHistreeVal n k C f (rightChild uStar)).getD (List.replicate n false)
  have hvLlen : vL.length = n := length_rawHistreeVal_getD hf _
  have hvRlen : vR.length = n := length_rawHistreeVal_getD hf _
  have hbsEq : bs = encodeNat k uStar.1 ++ encodeNat k uStar.2 ++ slotList.flatten ++ vL ++ vR :=
    rfl
  have htake1 : bs.take k = encodeNat k uStar.1 := by
    rw [hbsEq, List.append_assoc, List.append_assoc, List.append_assoc,
      List.take_left' (length_encodeNat k uStar.1)]
  have hdrop1 : bs.drop k = encodeNat k uStar.2 ++ slotList.flatten ++ vL ++ vR := by
    rw [hbsEq, List.append_assoc, List.append_assoc, List.append_assoc,
      List.drop_left' (length_encodeNat k uStar.1), ← List.append_assoc, ← List.append_assoc]
  have htake2 : (bs.drop k).take k = encodeNat k uStar.2 := by
    rw [hdrop1, List.append_assoc, List.append_assoc, List.take_left' (length_encodeNat k uStar.2)]
  have hdrop2k : bs.drop (2 * k) = slotList.flatten ++ vL ++ vR := by
    have : 2 * k = k + k := by omega
    rw [this, ← List.drop_drop, hdrop1, List.append_assoc, List.append_assoc,
      List.drop_left' (length_encodeNat k uStar.2), ← List.append_assoc]
  have hiLtPow : uStar.1 < 2 ^ k := huLt.trans Nat.lt_two_pow_self
  have hjLtPow : uStar.2 < 2 ^ k := lt_of_lt_of_le huV.2 (Nat.pow_le_pow_right (by decide) huV.1)
  have hdec1 : decodeNat (bs.take k) = uStar.1 := by
    rw [htake1]; exact decodeNat_encodeNat hiLtPow
  have hdec2 : decodeNat ((bs.drop k).take k) = uStar.2 := by
    rw [htake2]; exact decodeNat_encodeNat hjLtPow
  have hterm : descTermVertex k bs = uStar := by
    refine Prod.ext ?_ hdec2
    simp only [descTermVertex, boundedBinaryValue_eq]
    have : binaryValue (bs.take k).reverse = uStar.1 := hdec1
    rw [this, Nat.min_eq_right huLt.le]
  have hslotEq : ∀ (t : ℕ) (ht : t < k),
      descSlot n k bs t = slotList[t]'(by simp [slotList, ht]) := by
    intro t ht
    unfold descSlot
    rw [← List.drop_drop, hdrop2k, List.append_assoc, List.drop_append_of_le_length]
    · rw [List.take_append_of_le_length]
      · exact take_drop_flatten_fixed slotList hslotListLen (by simp [slotList, ht])
      · rw [List.length_drop, hflatLen]
        have : (t + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    · rw [hflatLen]; exact Nat.mul_le_mul_right n ht.le
  have hLval : descLeftChild n k bs = vL := by
    unfold descLeftChild
    rw [← List.drop_drop, hdrop2k, List.append_assoc, List.drop_left' hflatLen,
      List.take_left' hvLlen]
  have hRval : descRightChild n k bs = vR := by
    unfold descRightChild
    have hkn : (k + 1) * n = k * n + n := by ring
    rw [hkn, ← Nat.add_assoc, ← List.drop_drop, ← List.drop_drop, hdrop2k, List.append_assoc,
      List.drop_left' hflatLen, List.drop_left' hvLlen, List.take_of_length_le hvRlen.le]
  have hvalid : isValidDescBits n k bs = true := by
    unfold isValidDescBits
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨length_canonicalDescBits n k C f hf, hdec1.symm ▸ huLt⟩,
      hterm.symm ▸ huV.2⟩, fun t ht => ?_⟩
    rw [hterm, hslotEq t ht]
    simp only [slotList, List.getElem_map, List.getElem_range]
    cases hrt : isRightTurn uStar.1 uStar.2 t <;> simp
  obtain ⟨wL, hwL⟩ := Option.isSome_iff_exists.mp huL
  obtain ⟨wR, hwR⟩ := Option.isSome_iff_exists.mp huR
  refine ⟨hvalid, hterm, fun t ht hrt => ?_, ?_, ?_⟩
  · rw [hslotEq t ht]
    simp only [slotList, List.getElem_map, List.getElem_range, hrt, ↓reduceIte]
    rw [isRightTurn_eq_true_iff] at hrt
    have hancR : IsAncestor (rightChild (ancestorAt uStar t)) uStar := by
      refine ⟨by simp; omega, ?_⟩
      simp only [rightChild_fst, rightChild_snd, ancestorAt_fst, ancestorAt_snd]
      rw [div_pow_sub_succ uStar.2 uStar.1 t hrt.1, hrt.2]
      rfl
    have hltW : postOrderLt (leftChild (ancestorAt uStar t)) uStar = true :=
      postOrderLt_left_right (isAncestor_refl _) hancR
    have hwV : IsTreeVertex k (leftChild (ancestorAt uStar t)) := by
      refine ⟨by simp; omega, ?_⟩
      simp only [leftChild_fst, leftChild_snd, ancestorAt_fst, ancestorAt_snd, pow_succ']
      have : uStar.2 / 2 ^ (uStar.1 - t) < 2 ^ t := by
        have hpow : 2 ^ uStar.1 = 2 ^ t * 2 ^ (uStar.1 - t) := by
          rw [← pow_add]; congr 1; omega
        have hlt2 := huV.2
        rw [hpow, Nat.mul_comm] at hlt2
        exact Nat.div_lt_of_lt_mul hlt2
      omega
    have hsomeW := huAll _ hwV (isAncestor_root hwV) hltW
    obtain ⟨wS, hwS⟩ := Option.isSome_iff_exists.mp hsomeW
    simp [hwS]
  · simp [hLval, vL, hwL]
  · simp [hRval, vR, hwR]

/-- **Lemma `lem:short_description` (evaluation agreement)** (`ECCC_4_4_2024.tex:534-561`):
`evalDesc` on the canonical succinct description `D_h` computes `Histree(C, f)` at every
vertex `u` of the height-`k` perfect binary tree. -/
theorem evalDesc_canonicalDescBits {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j)
    {u : ℕ × ℕ} (hu : IsTreeVertex k u) :
    evalDesc n k C (canonicalDescBits n k C f) u = histree n k C f u := by
  obtain ⟨hvalid, hterm, hslots, hL, hR⟩ := canonicalDescBits_valid_and_parts hC hf hHard
  obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hvalid
  rw [hterm] at huStarV huStarLt
  unfold evalDesc
  rw [histree_eq_ite]
  dsimp only
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hterm]
  cases hlt : postOrderLt u (kortenTermVertex n k C f) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlLe, hlAgree, _⟩ := lcaLevel_spec hu huStarV
    have hnotAnc : ¬ IsAncestor u (kortenTermVertex n k C f) := by
      intro hanc
      by_cases hEq : kortenTermVertex n k C f = u
      · rw [hEq] at hlt; simp at hlt
      · have hbad := postOrderLt_of_strict_ancestor hanc hEq
        rw [postOrderLt_asymm hlt] at hbad
        exact Bool.noConfusion hbad
    have hl_lt_u : lcaLevel u (kortenTermVertex n k C f) < u.1 := by
      by_contra hge
      have heq : lcaLevel u (kortenTermVertex n k C f) = u.1 := by omega
      apply hnotAnc
      refine ⟨by omega, ?_⟩
      simpa [heq] using hlAgree.symm
    by_cases hlEq : lcaLevel u (kortenTermVertex n k C f) = (kortenTermVertex n k C f).1
    · simp only [hlEq, beq_self_eq_true, ↓reduceIte]
      have huStar_lt_u : (kortenTermVertex n k C f).1 < u.1 := by omega
      have hdivU : u.2 / 2 ^ (u.1 - (kortenTermVertex n k C f).1) =
          (kortenTermVertex n k C f).2 := by simpa [hlEq] using hlAgree
      have hstep := div_pow_sub_succ u.2 u.1 (kortenTermVertex n k C f).1 huStar_lt_u
      rw [hdivU] at hstep
      have hsubD : k - ((kortenTermVertex n k C f).1 + 1) -
          (u.1 - ((kortenTermVertex n k C f).1 + 1)) = k - u.1 := by
        have := hu.1; omega
      cases hbit : u.2.testBit (u.1 - 1 - (kortenTermVertex n k C f).1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdivChild : u.2 / 2 ^ (u.1 - ((kortenTermVertex n k C f).1 + 1)) =
            2 * (kortenTermVertex n k C f).2 := by simpa [hbit] using hstep
        have hggm := rawHistreeAtHeight_ggm hC hf (k - ((kortenTermVertex n k C f).1 + 1))
          (2 * (kortenTermVertex n k C f).2)
          (descLeftChild n k (canonicalDescBits n k C f)) hL.symm
          (u.1 - ((kortenTermVertex n k C f).1 + 1)) (by have := hu.1; omega)
          u.2 hdivChild
        rw [hsubD] at hggm
        exact hggm.symm
      | true =>
        simp only [↓reduceIte]
        have hdivChild : u.2 / 2 ^ (u.1 - ((kortenTermVertex n k C f).1 + 1)) =
            2 * (kortenTermVertex n k C f).2 + 1 := by simpa [hbit] using hstep
        have hggm := rawHistreeAtHeight_ggm hC hf (k - ((kortenTermVertex n k C f).1 + 1))
          (2 * (kortenTermVertex n k C f).2 + 1)
          (descRightChild n k (canonicalDescBits n k C f)) hR.symm
          (u.1 - ((kortenTermVertex n k C f).1 + 1)) (by have := hu.1; omega)
          u.2 hdivChild
        rw [hsubD] at hggm
        exact hggm.symm
    · have hbeq : (lcaLevel u (kortenTermVertex n k C f) == (kortenTermVertex n k C f).1) = false :=
        beq_false_of_ne hlEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hl_lt_min : lcaLevel u (kortenTermVertex n k C f) <
          min u.1 (kortenTermVertex n k C f).1 := by omega
      obtain ⟨hbu, hbv⟩ := lcaLevel_branch_of_postOrderLt hu huStarV hlt hl_lt_min
      have hrt : isRightTurn (kortenTermVertex n k C f).1 (kortenTermVertex n k C f).2
          (lcaLevel u (kortenTermVertex n k C f)) = true :=
        (isRightTurn_eq_true_iff _ _ _).mpr ⟨by omega, hbv⟩
      have hslotVal := hslots (lcaLevel u (kortenTermVertex n k C f)) (by omega) hrt
      have hdivL : u.2 / 2 ^ (u.1 - (lcaLevel u (kortenTermVertex n k C f) + 1)) =
          2 * ((kortenTermVertex n k C f).2 /
            2 ^ ((kortenTermVertex n k C f).1 - lcaLevel u (kortenTermVertex n k C f))) := by
        rw [div_pow_sub_succ u.2 u.1 (lcaLevel u (kortenTermVertex n k C f)) hl_lt_u,
          hlAgree, hbu]
        rfl
      have hsubD : k - (lcaLevel u (kortenTermVertex n k C f) + 1) -
          (u.1 - (lcaLevel u (kortenTermVertex n k C f) + 1)) = k - u.1 := by
        have := hu.1; omega
      have hggm := rawHistreeAtHeight_ggm hC hf (k - (lcaLevel u (kortenTermVertex n k C f) + 1))
        (2 * ((kortenTermVertex n k C f).2 /
          2 ^ ((kortenTermVertex n k C f).1 - lcaLevel u (kortenTermVertex n k C f))))
        (descSlot n k (canonicalDescBits n k C f) (lcaLevel u (kortenTermVertex n k C f)))
        hslotVal.symm
        (u.1 - (lcaLevel u (kortenTermVertex n k C f) + 1)) (by have := hu.1; omega) u.2 hdivL
      rw [hsubD] at hggm
      exact hggm.symm

/-- The output stored in `canonicalDescBits` agrees with `kortenOutput`. -/
theorem descOutput_canonicalDescBits {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j) :
    descOutput n k (canonicalDescBits n k C f) = kortenOutput n k C f := by
  obtain ⟨_, _, _, hL, hR⟩ := canonicalDescBits_valid_and_parts hC hf hHard
  simp [descOutput, kortenOutput_eq, ← hL, ← hR]

/-! ### `Π₁` Verifier of `Histree` (`Lemma lem:verify_history`) -/

/-- Fixed witness bit-length `2 * k + n` for `verifyHistory`. -/
@[expose] def witnessBitLen (n k : ℕ) : ℕ :=
  2 * k + n

/-- Explicit formula for `witnessBitLen`. -/
theorem witnessBitLen_eq (n k : ℕ) : witnessBitLen n k = 2 * k + n := rfl

/-- `Π₁` verifier `V^f(C, bs, w)` for the succinct description of `Histree(C, f)`
(Section 3.3, Lemma `lem:verify_history`, `ECCC_4_4_2024.tex:587-617`). -/
@[expose] def verifyHistory (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs w : List Bool) : Bool :=
  if !isValidDescBits n k bs then false
  else
    let uStar := descTermVertex k bs
    let i := boundedBinaryValue k (w.take k).reverse
    let j := decodeNat ((w.drop k).take k)
    let x := ((w.drop (2 * k)) ++ List.replicate n false).take n
    if C x == descOutput n k bs then false
    else if !isTreeVertexBool k (i, j) then true
    else if !postOrderLt (i, j) uStar then
      (evalDesc n k C bs (i, j)).isNone
    else if i == k then
      evalDesc n k C bs (i, j) == some (f j)
    else
      let v := (evalDesc n k C bs (i, j)).getD []
      let vL := (evalDesc n k C bs (leftChild (i, j))).getD []
      let vR := (evalDesc n k C bs (rightChild (i, j))).getD []
      (C v == vL ++ vR) && (!wordLt x v || (C x != vL ++ vR))

/-- Explicit verification equation for `verifyHistory`. -/
theorem verifyHistory_eq (n k : ℕ) (C : List Bool → List Bool) (f : ℕ → List Bool)
    (bs w : List Bool) :
    verifyHistory n k C f bs w =
      if !isValidDescBits n k bs then false
      else
        let uStar := descTermVertex k bs
        let i := boundedBinaryValue k (w.take k).reverse
        let j := decodeNat ((w.drop k).take k)
        let x := ((w.drop (2 * k)) ++ List.replicate n false).take n
        if C x == descOutput n k bs then false
        else if !isTreeVertexBool k (i, j) then true
        else if !postOrderLt (i, j) uStar then
          (evalDesc n k C bs (i, j)).isNone
        else if i == k then
          evalDesc n k C bs (i, j) == some (f j)
        else
          let v := (evalDesc n k C bs (i, j)).getD []
          let vL := (evalDesc n k C bs (leftChild (i, j))).getD []
          let vR := (evalDesc n k C bs (rightChild (i, j))).getD []
          (C v == vL ++ vR) && (!wordLt x v || (C x != vL ++ vR)) :=
  rfl

/-- **Lemma `lem:verify_history`** (`ECCC_4_4_2024.tex:587-617`): for any length-doubling
map `C` and hard truth table `f ∉ Im(GGM[C])` on a tree of height `k ≥ 1`, `D_h` is the
unique bitstring accepted by `verifyHistory` across all witnesses `w` of length `2 * k + n`. -/
theorem verifyHistory_iff {n k : ℕ}
    {C : List Bool → List Bool} {f : ℕ → List Bool}
    (hC : ∀ x, x.length = n → (C x).length = 2 * n)
    (hf : ∀ j, (f j).length = n)
    (hHard : ∀ x : List Bool, x.length = n → ∃ j < 2 ^ k, ggmNodeVal n C x k j ≠ f j)
    (bs : List Bool) :
    (∀ w : List Bool, w.length = witnessBitLen n k → verifyHistory n k C f bs w = true) ↔
      bs = canonicalDescBits n k C f := by
  constructor
  · intro hall
    have hvalid : isValidDescBits n k bs = true := by
      have hw0 := hall (List.replicate (witnessBitLen n k) false) (List.length_replicate)
      unfold verifyHistory at hw0
      cases hv : isValidDescBits n k bs with
      | true => rfl
      | false => simp [hv] at hw0
    obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hvalid
    have mkWitness : ∀ (i j : ℕ) (x : List Bool), i ≤ k → j < 2 ^ k → x.length = n →
        ∃ w : List Bool, w.length = witnessBitLen n k ∧
          boundedBinaryValue k (w.take k).reverse = i ∧
          decodeNat ((w.drop k).take k) = j ∧
          ((w.drop (2 * k)) ++ List.replicate n false).take n = x := by
      intro i j x hi hj hx
      let w := encodeNat k i ++ encodeNat k j ++ x
      have hwlen : w.length = witnessBitLen n k := by
        simp [w, witnessBitLen, hx]; omega
      have htake1 : w.take k = encodeNat k i := by
        rw [show w = encodeNat k i ++ (encodeNat k j ++ x) by simp [w],
          List.take_left' (length_encodeNat k i)]
      have hdrop1 : w.drop k = encodeNat k j ++ x := by
        rw [show w = encodeNat k i ++ (encodeNat k j ++ x) by simp [w],
          List.drop_left' (length_encodeNat k i)]
      have htake2 : (w.drop k).take k = encodeNat k j := by
        rw [hdrop1, List.take_left' (length_encodeNat k j)]
      have hdrop2 : w.drop (2 * k) = x := by
        have : 2 * k = k + k := by omega
        rw [this, ← List.drop_drop, hdrop1, List.drop_left' (length_encodeNat k j)]
      have hiPow : i < 2 ^ k := by
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      refine ⟨w, hwlen, ?_, ?_, ?_⟩
      · rw [htake1, boundedBinaryValue_eq]
        change min k (decodeNat (encodeNat k i)) = i
        rw [decodeNat_encodeNat hiPow, Nat.min_eq_right hi]
      · rw [htake2, decodeNat_encodeNat hj]
      · rw [hdrop2, List.take_left' hx]
    have hnonImg : ∀ x : List Bool, x.length = n → C x ≠ descOutput n k bs := by
      intro x hx
      obtain ⟨w, hwlen, _, _, hwx⟩ := mkWitness 0 0 x (Nat.zero_le _) (Nat.two_pow_pos _) hx
      have hw := hall w hwlen
      unfold verifyHistory at hw
      dsimp only at hw
      simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwx] at hw
      intro hEq
      simp [hEq] at hw
    have hmatch : ∀ r, ∀ u : ℕ × ℕ, postOrderRank k u = r →
        IsTreeVertex k u → postOrderLt u (descTermVertex k bs) = true →
          evalDesc n k C bs u = rawHistreeVal n k C f u := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro u hr hu hlt
        by_cases hleaf : u.1 = k
        · obtain ⟨w, hwlen, hwi, hwj, _⟩ := mkWitness u.1 u.2 (List.replicate n false) hu.1
            (lt_of_lt_of_le hu.2 (Nat.pow_le_pow_right (by decide) hu.1)) List.length_replicate
          have hw := hall w hwlen
          unfold verifyHistory at hw
          dsimp only at hw
          have hnotOut : (C (((w.drop (2 * k)) ++ List.replicate n false).take n) ==
              descOutput n k bs) = false := by
            refine beq_false_of_ne (hnonImg _ ?_)
            simp only [List.length_take, List.length_append, List.length_replicate]
            omega
          have huBool : isTreeVertexBool k u = true :=
            (isTreeVertexBool_eq_true_iff k u).mpr hu
          simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotOut,
            hwi, hwj] at hw
          rw [Prod.mk.eta] at hw
          simp only [huBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hleaf,
            beq_self_eq_true, beq_iff_eq] at hw
          rw [hw]
          exact (rawHistreeVal_leaf n k C f hleaf).symm
        · have hi : u.1 < k := lt_of_le_of_ne hu.1 hleaf
          have hL_V := isTreeVertex_leftChild hu hi
          have hR_V := isTreeVertex_rightChild hu hi
          have hL_lt : postOrderLt (leftChild u) (descTermVertex k bs) = true :=
            postOrderLt_trans (postOrderLt_leftChild u) hlt
          have hR_lt : postOrderLt (rightChild u) (descTermVertex k bs) = true :=
            postOrderLt_trans (postOrderLt_rightChild u) hlt
          have hL_rank : postOrderRank k (leftChild u) < r := by
            rw [← hr]
            exact (postOrderLt_iff_rank_lt hL_V.1 hu.1).mp (postOrderLt_leftChild u)
          have hR_rank : postOrderRank k (rightChild u) < r := by
            rw [← hr]
            exact (postOrderLt_iff_rank_lt hR_V.1 hu.1).mp (postOrderLt_rightChild u)
          have hL_eq := ih _ hL_rank (leftChild u) rfl hL_V hL_lt
          have hR_eq := ih _ hR_rank (rightChild u) rfl hR_V hR_lt
          obtain ⟨v, hv, hvL, hvR⟩ := evalDesc_children (C := C) hvalid hu hi hlt
          have hvlen : v.length = n := length_of_evalDesc_eq_some hC hvalid hu hv
          have hCv : C v = (C v).take n ++ (C v).drop n := (List.take_append_drop n (C v)).symm
          have hmin : ∀ x : List Bool, x.length = n → wordLt x v = true →
              C x ≠ (C v).take n ++ (C v).drop n := by
            intro x hx hxl
            obtain ⟨w, hwlen, hwi, hwj, hwx⟩ := mkWitness u.1 u.2 x hu.1
              (lt_of_lt_of_le hu.2 (Nat.pow_le_pow_right (by decide) hu.1)) hx
            have hw := hall w hwlen
            unfold verifyHistory at hw
            dsimp only at hw
            have hnotOut : (C x == descOutput n k bs) = false := beq_false_of_ne (hnonImg x hx)
            have huBool : isTreeVertexBool k (u.1, u.2) = true :=
              (isTreeVertexBool_eq_true_iff k u).mpr hu
            have hnotLeaf : (u.1 == k) = false := beq_false_of_ne hleaf
            simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwx, hnotOut,
              hwi, hwj, huBool, hlt, hnotLeaf, hv, hvL, hvR, Option.getD_some,
              Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hw
            rcases hw.2 with hbad | hne
            · rw [hxl] at hbad; exact nomatch hbad
            · exact hne
          have hlex : lexMinPreimage n C ((C v).take n ++ (C v).drop n) = some v :=
            lexMinPreimage_eq_some_iff.mpr ⟨hvlen, hCv, hmin⟩
          rw [hv, rawHistreeVal_internal n k C f hi, hL_eq.symm.trans hvL, hR_eq.symm.trans hvR]
          exact hlex.symm
    have hfind := findFirstNoneAtHeight_root_eq_some hC hf hHard
    obtain ⟨hu0V, _, _, hu0None, _, _, hu0All⟩ :=
      findFirstNoneAtHeight_spec n C f k k le_rfl 0 (by simp) _ hfind
    simp only [Nat.sub_self] at hu0All
    have huEq : descTermVertex k bs = kortenTermVertex n k C f := by
      rcases postOrderLt_trichotomy (kortenTermVertex n k C f) (descTermVertex k bs) with
        h1 | hEq | h2
      · exfalso
        have hm := hmatch _ (kortenTermVertex n k C f) rfl hu0V h1
        rw [hu0None] at hm
        unfold evalDesc at hm
        dsimp only at hm
        simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1] at hm
        split at hm <;> exact nomatch hm
      · exact hEq.symm
      · exfalso
        have hL_V := isTreeVertex_leftChild huStarV huStarLt
        have hR_V := isTreeVertex_rightChild huStarV huStarLt
        have hL_eq := hmatch _ (leftChild (descTermVertex k bs)) rfl hL_V
          (postOrderLt_leftChild (descTermVertex k bs))
        have hR_eq := hmatch _ (rightChild (descTermVertex k bs)) rfl hR_V
          (postOrderLt_rightChild (descTermVertex k bs))
        rw [evalDesc_leftChild_termVertex hvalid] at hL_eq
        rw [evalDesc_rightChild_termVertex hvalid] at hR_eq
        have huStarNone : rawHistreeVal n k C f (descTermVertex k bs) = none := by
          rw [rawHistreeVal_internal n k C f huStarLt, hL_eq.symm, hR_eq.symm]
          exact lexMinPreimage_eq_none_iff.mpr hnonImg
        have hsome := hu0All (descTermVertex k bs) huStarV (isAncestor_root huStarV) h2
        simp [huStarNone] at hsome
    obtain ⟨hcanValid, hcanTerm, hcanSlots, hcanL, hcanR⟩ :=
      canonicalDescBits_valid_and_parts hC hf hHard
    refine eq_of_isValidDescBits_eq_evalDesc hvalid hcanValid (huEq.trans hcanTerm.symm)
      ?_ ?_ ?_
    · have hL1 := hmatch _ (leftChild (descTermVertex k bs)) rfl
        (isTreeVertex_leftChild huStarV huStarLt) (postOrderLt_leftChild (descTermVertex k bs))
      rw [evalDesc_leftChild_termVertex hvalid, huEq, ← hcanL] at hL1
      exact Option.some.inj hL1
    · have hR1 := hmatch _ (rightChild (descTermVertex k bs)) rfl
        (isTreeVertex_rightChild huStarV huStarLt) (postOrderLt_rightChild (descTermVertex k bs))
      rw [evalDesc_rightChild_termVertex hvalid, huEq, ← hcanR] at hR1
      exact Option.some.inj hR1
    · intro t ht hrt
      have hrt' : isRightTurn (kortenTermVertex n k C f).1 (kortenTermVertex n k C f).2 t = true :=
        by simpa [huEq] using hrt
      have hrt's := (isRightTurn_eq_true_iff _ _ _).mp hrt
      have hancR : IsAncestor (rightChild (ancestorAt (descTermVertex k bs) t))
          (descTermVertex k bs) := by
        refine ⟨by simp; omega, ?_⟩
        simp only [rightChild_fst, rightChild_snd, ancestorAt_fst, ancestorAt_snd]
        rw [div_pow_sub_succ (descTermVertex k bs).2 (descTermVertex k bs).1 t hrt's.1, hrt's.2]
        rfl
      have hwV : IsTreeVertex k (leftChild (ancestorAt (descTermVertex k bs) t)) := by
        refine ⟨by simp; omega, ?_⟩
        simp only [leftChild_fst, leftChild_snd, ancestorAt_fst, ancestorAt_snd, pow_succ']
        have : (descTermVertex k bs).2 / 2 ^ ((descTermVertex k bs).1 - t) < 2 ^ t := by
          have hpow : 2 ^ (descTermVertex k bs).1 =
              2 ^ t * 2 ^ ((descTermVertex k bs).1 - t) := by rw [← pow_add]; congr 1; omega
          have hlt2 := huStarV.2
          rw [hpow, Nat.mul_comm] at hlt2
          exact Nat.div_lt_of_lt_mul hlt2
        omega
      have hS1 := hmatch _ (leftChild (ancestorAt (descTermVertex k bs) t)) rfl hwV
        (postOrderLt_left_right (isAncestor_refl _) hancR)
      rw [evalDesc_properLeftChild hvalid hrt, huEq, ← hcanSlots t ht hrt'] at hS1
      exact Option.some.inj hS1
  · rintro rfl w _
    obtain ⟨hvalid, hterm, _, _, _⟩ := canonicalDescBits_valid_and_parts hC hf hHard
    have houtEq := descOutput_canonicalDescBits hC hf hHard
    have hnonImg := (kortenOutput_isNonImage hC hf hHard).2
    unfold verifyHistory
    dsimp only
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set x := ((w.drop (2 * k)) ++ List.replicate n false).take n
    have hxlen : x.length = n := by
      simp only [x, List.length_take, List.length_append, List.length_replicate]
      omega
    have hnotOut : (C x == descOutput n k (canonicalDescBits n k C f)) = false := by
      rw [houtEq]
      exact beq_false_of_ne (hnonImg x hxlen)
    simp only [hnotOut, Bool.false_eq_true, ↓reduceIte]
    set i := boundedBinaryValue k (w.take k).reverse
    set j := decodeNat ((w.drop k).take k)
    cases hV : isTreeVertexBool k (i, j) with
    | false => simp
    | true =>
      have hu : IsTreeVertex k (i, j) := (isTreeVertexBool_eq_true_iff k (i, j)).mp hV
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalDesc_canonicalDescBits hC hf hHard hu]
      cases hlt : postOrderLt (i, j) (descTermVertex k (canonicalDescBits n k C f)) with
      | false =>
        rw [hterm] at hlt
        simp [histree_eq_ite, hlt]
      | true =>
        have hlt' : postOrderLt (i, j) (kortenTermVertex n k C f) = true := hterm ▸ hlt
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hleaf : i = k
        · simp only [histree_eq_ite, hlt', ↓reduceIte]
          simp [hleaf, rawHistreeVal_leaf n k C f (u := (k, j)) rfl]
        · have hneLeaf : (i == k) = false := beq_false_of_ne hleaf
          have hi : i < k := lt_of_le_of_ne hu.1 hleaf
          have hL_V := isTreeVertex_leftChild hu hi
          have hR_V := isTreeVertex_rightChild hu hi
          rw [evalDesc_canonicalDescBits hC hf hHard hL_V,
            evalDesc_canonicalDescBits hC hf hHard hR_V]
          have hL_lt : postOrderLt (leftChild (i, j)) (kortenTermVertex n k C f) = true :=
            postOrderLt_trans (postOrderLt_leftChild (i, j)) hlt'
          have hR_lt : postOrderLt (rightChild (i, j)) (kortenTermVertex n k C f) = true :=
            postOrderLt_trans (postOrderLt_rightChild (i, j)) hlt'
          have hfind := findFirstNoneAtHeight_root_eq_some hC hf hHard
          obtain ⟨_, _, _, _, _, _, huAll⟩ :=
            findFirstNoneAtHeight_spec n C f k k le_rfl 0 (by simp) _ hfind
          simp only [Nat.sub_self] at huAll
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (huAll (i, j) hu (isAncestor_root hu) hlt')
          obtain ⟨vL, hvL⟩ := Option.isSome_iff_exists.mp
            (huAll (leftChild (i, j)) hL_V (isAncestor_root hL_V) hL_lt)
          obtain ⟨vR, hvR⟩ := Option.isSome_iff_exists.mp
            (huAll (rightChild (i, j)) hR_V (isAncestor_root hR_V) hR_lt)
          have hlex : lexMinPreimage n C (vL ++ vR) = some v := by
            rw [rawHistreeVal_internal n k C f hi, hvL, hvR] at hv
            exact hv
          obtain ⟨_, hCv, hmin⟩ := lexMinPreimage_eq_some_iff.mp hlex
          simp only [hneLeaf, Bool.false_eq_true, ↓reduceIte, histree_eq_ite, hlt', hL_lt, hR_lt,
            hv, hvL, hvR, Option.getD_some, hCv, beq_self_eq_true, Bool.true_and]
          cases hwl : wordLt x v with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_or, bne_iff_ne]
            exact hmin x hxlen hwl

end Papers.arxiv_2310_17762
