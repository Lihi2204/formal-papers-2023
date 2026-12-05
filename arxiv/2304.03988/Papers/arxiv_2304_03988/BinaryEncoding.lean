module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Binary List Encoding Bridges and Fixed-Width Bit Representations (`arXiv:2304.03988`)

This module provides bridge lemmas and fixed-width binary extraction primitives over the canonical
`PaperLib` polynomial-time binary carriers (`Computability.evalBits`, `Computability.normBits`,
`Computability.encodeBinaryNat`, `Computability.encodeBinaryNatList`) in Mathlib's multi-stack
Turing machine model (`Turing.FinTM2` via `Computability.ComputableInPolyTime`) for
Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`):

1. Bridge lemmas for little-endian bit evaluation (`evalBits_append`, `testBit_evalBits`) and
   exact bit-length of prefix-free list encodings (`length_encodeBinaryNatList`).
2. Fixed-width `r`-bit little-endian extraction `toBits`, its evaluation and idempotence lemmas
   (`evalBits_toBits`, `toBits_evalBits_eq`, `toBits_eq_map_getD`, `toBits_evalBits_map_getD`,
   `toBits_add_one_right`), and its `ComputableInPolyTime` witness (`computableInPolyTime_toBits`).
3. Normalization compatibility with `evalBits` and `toBits` (`evalBits_normBits`,
   `normBits_toBits_eq_bits`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

namespace Papers.arxiv_2304_03988

open Computability

/-! ### Local `ComputableInPolyTime` combinator helpers -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma preplicate {f : α → ℕ} {g : α → Bool} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate

private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

end LocalCombinators

/-! ### Bit-Evaluation and Prefix-Free List Length Bridges -/

/-- Concatenation of little-endian bit lists gives `evalBits L₁ + 2 ^ L₁.length * evalBits L₂`. -/
theorem evalBits_append (L₁ L₂ : List Bool) :
    evalBits (L₁ ++ L₂) = evalBits L₁ + 2 ^ L₁.length * evalBits L₂ := by
  induction L₁ with
  | nil => simp
  | cons b _ ih =>
    rw [List.cons_append, evalBits_cons, evalBits_cons, ih, List.length_cons, pow_succ']
    cases b <;> simp <;> ring

/-- The `i`-th binary bit of `evalBits L` equals `L.getD i false`. -/
@[simp, grind =] theorem testBit_evalBits (L : List Bool) (i : ℕ) :
    (evalBits L).testBit i = L.getD i false := by
  induction L generalizing i with
  | nil => simp
  | cons b L ih =>
    rw [evalBits_cons, show (if b then 1 else 0) + 2 * evalBits L = Nat.bit b (evalBits L) by
      rw [Nat.bit_val]; (cases b <;> simp); omega]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Exact bit-length of `encodeBinaryNatList L`. -/
theorem length_encodeBinaryNatList (L : List ℕ) :
    (encodeBinaryNatList L).length = 2 * L.length + 2 * (L.map fun m ↦ m.bits.length).sum := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  induction L with
  | nil => simp
  | cons m L ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm,
      encodeBinaryNat_def, List.length_cons, List.length_cons, List.length_nil, ih,
      List.length_cons, List.map_cons, List.sum_cons]
    omega

/-! ### Fixed-Width `r`-Bit Representation -/

/-- Fixed-width `r`-bit least-significant-bit-first binary representation of `x : ℕ`. -/
@[expose] def toBits (r x : ℕ) : List Bool :=
  (List.range r).map (Nat.testBit x)

/-- Definitional unfolding of `toBits`. -/
theorem toBits_def (r x : ℕ) : toBits r x = (List.range r).map (Nat.testBit x) := rfl

/-- `toBits r x` always has length `r`. -/
@[simp, grind =] theorem length_toBits (r x : ℕ) : (toBits r x).length = r := by
  simp [toBits]

/-- Zero-width `toBits 0 x` is the empty bit list. -/
@[simp, grind =] theorem toBits_zero (x : ℕ) : toBits 0 x = [] := by
  simp [toBits]

/-- Recursive decomposition of `toBits (r + 1) x` by peeling off the least-significant bit. -/
theorem toBits_succ (r x : ℕ) : toBits (r + 1) x = Nat.bodd x :: toBits r (x / 2) := by
  simp only [toBits, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.bodd]
  congr 1
  exact List.map_congr_left fun i _ ↦ by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul]

/-- Evaluating the `r`-bit truncation `toBits r x` under `evalBits` yields `x % 2 ^ r`. -/
@[simp, grind =] theorem evalBits_toBits (r x : ℕ) : evalBits (toBits r x) = x % 2 ^ r := by
  induction r generalizing x with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have h1 := (Nat.div_add_mod (x / 2) (2 ^ r)).symm
    have h2 := (Nat.div_add_mod x 2).symm
    have hlt1 := Nat.mod_lt (x / 2) (pow_pos (by decide : 0 < 2) r)
    have hlt2 := Nat.mod_lt x (by decide : 0 < 2)
    have hx : x = 2 ^ (r + 1) * ((x / 2) / 2 ^ r) + (2 * ((x / 2) % 2 ^ r) + x % 2) := by
      rw [pow_succ']
      linarith
    have hb : (if Nat.bodd x = true then 1 else 0) = x % 2 := by
      have hbt : (if Nat.bodd x = true then 1 else 0) = (Nat.bodd x).toNat := by
        cases Nat.bodd x <;> rfl
      rw [hbt, Nat.mod_two_of_bodd]
    rw [toBits_succ, evalBits_cons, ih (x / 2), hb]
    conv_rhs => rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `toBits L.length (evalBits L)` recovers any Boolean list `L`. -/
theorem toBits_evalBits_eq (L : List Bool) : toBits L.length (evalBits L) = L := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_toBits] at hi
  simp [toBits, testBit_evalBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Taking the low `r` bits of `evalBits L` pads or truncates `L` with `false` to length `r`. -/
theorem toBits_eq_map_getD (r : ℕ) (L : List Bool) :
    toBits r (evalBits L) = (List.range r).map (fun i ↦ L.getD i false) := by
  simp [toBits, testBit_evalBits]

/-- Idempotence of `toBits r ∘ evalBits` on length-`r` `getD` slices. -/
theorem toBits_evalBits_map_getD (r : ℕ) (L : List Bool) :
    toBits r (evalBits ((List.range r).map fun i ↦ L.getD i false)) =
      (List.range r).map fun i ↦ L.getD i false := by
  rw [toBits_eq_map_getD]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- Appending the `r`-th bit on the right advances `toBits r x` to `toBits (r + 1) x`. -/
theorem toBits_add_one_right (r x : ℕ) :
    toBits (r + 1) x = toBits r x ++ [x.testBit r] := by
  simp [toBits, List.range_succ]

private lemma map_getD_take_eq {α : Type*} (L₁ L₂ : List α) (d : α) (k : ℕ) (hk : L₁.length = k) :
    (List.range k).map (fun i ↦ (L₁ ++ L₂).getD i d) = L₁ := by
  refine List.ext_getElem (by simp [hk]) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]
  simp [show i < L₁.length by omega]

/-- Computing `(r, x) ↦ toBits r x` from unary `(r, x)` is polynomial-time computable. -/
theorem computableInPolyTime_toBits :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ toBits p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let cur := q.2.length - q.1.2
    ((List.range q.1.2).map fun i ↦ q.2.getD i false) ++ [decide (cur % 2 = 1)] ++
      List.replicate (cur / 2) true
  have hinv : ∀ (r x k : ℕ), iterUnary step (fun p ↦ List.replicate p.2 true) (r, x) k =
      toBits k x ++ List.replicate (x / 2 ^ k) true := fun r x k ↦ by
    induction k with
    | zero =>
      rw [iterUnary_zero]
      simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      have hlen : (toBits k x ++ List.replicate (x / 2 ^ k) true).length - k = x / 2 ^ k := by
        simp
      have hpre := map_getD_take_eq (toBits k x) (List.replicate (x / 2 ^ k) true) false k
        (length_toBits k x)
      have hbit : decide (x / 2 ^ k % 2 = 1) = x.testBit k := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        rcases show x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 by omega with h | h <;> simp [h]
      rw [hlen, hpre, hbit, Nat.div_div_eq_div_mul, ← pow_succ, toBits_add_one_right,
        List.append_assoc]
  have hpref : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (List.range q.1.2).map fun i ↦ q.2.getD i false) :=
    (pfst.comp psnd).build_bool_list (pgetD (pfst.comp psnd) psnd)
  have hcur : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.2.length - q.1.2) :=
    psub (plen psnd) (pfst.comp psnd)
  have hbit := ((hcur.prodMk (pconst 2)).comp computableInPolyTime_mod_unary |>.prodMk
    (pconst 1) |>.comp computableInPolyTime_eq_unary).comp
      computableInPolyTime_list_encodeBool_to_list
  have hrep := preplicate ((hcur.prodMk (pconst 2)).comp computableInPolyTime_div_unary)
    (pconst true)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (papp (papp hpref hbit) hrep).of_eq fun _ ↦ rfl
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ List.replicate p.2 true) :=
    (psnd.comp (preplicate (computableInPolyTime_id unaryUnit) (pconst true))).of_eq fun _ ↦ rfl
  have hiter := pfst.iterate_unary hinit hstep Polynomial.X fun ⟨r, x⟩ j _ ↦ by
    rw [hinv r x j, List.length_append, length_toBits, List.length_replicate,
      length_encodeProdList, length_unaryUnit, length_unaryUnit, Polynomial.eval_X]
    have := Nat.div_le_self x (2 ^ j)
    omega
  have hfin : ComputableInPolyTime (encodeProdList enc (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : (ℕ × ℕ) × List Bool ↦ (List.range q.1.1).map fun i ↦ q.2.getD i false) :=
    (pfst.comp pfst).build_bool_list (pgetD (pfst.comp psnd) psnd)
  refine (((computableInPolyTime_id enc).prodMk hiter).comp hfin).of_eq fun ⟨r, x⟩ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [hinv r x r]
  exact map_getD_take_eq (toBits r x) (List.replicate (x / 2 ^ r) true) false r
    (length_toBits r x)

/-! ### Normalization Compatibility Bridges -/

/-- Dropping trailing `false` bits preserves `evalBits`. -/
@[simp, grind =] theorem evalBits_normBits (L : List Bool) : evalBits (normBits L) =
  evalBits L := by
  rw [normBits_eq_encodeBinaryNat, evalBits_encodeBinaryNat]

/-- Normalizing `toBits W x` when `x < 2 ^ W` recovers the canonical `Nat.bits x`. -/
theorem normBits_toBits_eq_bits (W x : ℕ) (hx : x < 2 ^ W) : normBits (toBits W x) =
    Nat.bits x := by
  rw [normBits_eq_encodeBinaryNat, evalBits_toBits, Nat.mod_eq_of_lt hx, encodeBinaryNat_def]

end Papers.arxiv_2304_03988
