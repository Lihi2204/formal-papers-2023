module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2304_03988.BinaryEncoding

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
/-!
# Fixed-Width Binary Modular Arithmetic (`arXiv:2304.03988`)

This module formalizes fixed-width `r`-bit little-endian modular arithmetic primitives on
`Turing.FinTM2` (`Computability.ComputableInPolyTime`) used in Igor S. Sergeev,
*An explicit finite $B_k$-sequence* (`arXiv:2304.03988`):

1. `bitsAddMod`: `r`-bit ripple-carry addition `(evalBits a + evalBits b) % 2 ^ r`.
2. `bitsNegMod`: `r`-bit two's-complement negation `(2 ^ r - evalBits a % 2 ^ r) % 2 ^ r`.
3. `bitsMulMod`: `r`-bit shift-and-add multiplication `(evalBits a * evalBits b) % 2 ^ r`.
4. `bitsSqPowMod`: `r`-bit repeated squaring `(evalBits x) ^ (2 ^ t) % 2 ^ r`.
5. `bitsModEq`: `r`-bit modular equality `evalBits a % 2 ^ r = evalBits b % 2 ^ r`.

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

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma preplicate {f : α → ℕ} {g : α → Bool} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate

private lemma pheadD {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail

private lemma prev {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).reverse) :=
  hf.comp computableInPolyTime_list_reverse

end LocalCombinators

/-! ### Fixed-Width `r`-Bit Modular Addition -/

private lemma full_adder_nat (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      2 * ((a && b) || (a && c) || (b && c)).toNat + (!(a == (!(b == c)))).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Fixed-width `r`-bit modular addition `(evalBits a + evalBits b) % 2 ^ r`. -/
@[expose] def bitsAddMod (r : ℕ) (a b : List Bool) : List Bool :=
  (iterUnary
    (fun q ↦
      let c := q.2.headD false
      let ai := q.1.1.2.1.getD q.1.2 false
      let bi := q.1.1.2.2.getD q.1.2 false
      ((ai && bi) || (ai && c) || (bi && c)) :: (!(ai == (!(bi == c)))) :: q.2.tail)
    (fun _ ↦ [false]) (r, a, b) r).tail.reverse

private abbrev addModStep : (((ℕ × List Bool × List Bool) × ℕ) × List Bool) → List Bool :=
  fun q ↦
    let c := q.2.headD false
    let ai := q.1.1.2.1.getD q.1.2 false
    let bi := q.1.1.2.2.getD q.1.2 false
    ((ai && bi) || (ai && c) || (bi && c)) :: (!(ai == (!(bi == c)))) :: q.2.tail

private lemma bitsAddMod_inv (r : ℕ) (a b : List Bool) (k : ℕ) :
    ∃ (c : Bool) (rev : List Bool),
      iterUnary addModStep (fun _ ↦ [false]) (r, a, b) k = c :: rev ∧ rev.length = k ∧
      evalBits rev.reverse + 2 ^ k * c.toNat =
        evalBits (toBits k (evalBits a)) + evalBits (toBits k (evalBits b)) := by
  induction k with
  | zero =>
    rw [iterUnary_zero]
    exact ⟨false, [], rfl, rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, rev, hst, hlen, hval⟩
    rw [iterUnary_succ]
    dsimp only [addModStep]
    rw [hst]
    refine ⟨((a.getD k false && b.getD k false) || (a.getD k false && c) ||
        (b.getD k false && c)),
      (!(a.getD k false == (!(b.getD k false == c)))) :: rev, rfl, by simp [hlen], ?_⟩
    rw [List.reverse_cons, evalBits_append, List.length_reverse, hlen, toBits_add_one_right,
      toBits_add_one_right, evalBits_append, evalBits_append, length_toBits, length_toBits,
      testBit_evalBits, testBit_evalBits]
    have hbit : ∀ z : Bool, evalBits [z] = z.toNat := fun z ↦ by cases z <;> rfl
    have hfa := congrArg (2 ^ k * ·) (full_adder_nat (a.getD k false) (b.getD k false) c)
    simp only [hbit, pow_succ', Nat.mul_add] at hfa ⊢
    linarith

/-- `bitsAddMod r a b` always has bit-length `r`. -/
@[simp, grind =] theorem length_bitsAddMod (r : ℕ) (a b : List Bool) :
    (bitsAddMod r a b).length = r := by
  obtain ⟨_, rev, hst, hlen, _⟩ := bitsAddMod_inv r a b r
  change ((iterUnary addModStep (fun _ ↦ [false]) (r, a, b) r).tail.reverse).length = r
  rw [hst, List.tail_cons, List.length_reverse, hlen]

/-- `evalBits (bitsAddMod r a b) = (evalBits a + evalBits b) % 2 ^ r`. -/
@[simp, grind =] theorem evalBits_bitsAddMod (r : ℕ) (a b : List Bool) :
    evalBits (bitsAddMod r a b) = (evalBits a + evalBits b) % 2 ^ r := by
  obtain ⟨c, rev, hst, hlen, hval⟩ := bitsAddMod_inv r a b r
  have heq : bitsAddMod r a b = rev.reverse := by
    change (iterUnary addModStep (fun _ ↦ [false]) (r, a, b) r).tail.reverse = rev.reverse
    rw [hst, List.tail_cons]
  rw [heq]
  have hlt : evalBits rev.reverse < 2 ^ r := by
    have := evalBits_lt_two_pow rev.reverse
    rwa [List.length_reverse, hlen] at this
  rw [evalBits_toBits, evalBits_toBits] at hval
  have hmod := congrArg (· % 2 ^ r) hval
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mod] at hmod
  simpa [Nat.add_mod] using hmod

/-- `bitsAddMod` is computable in polynomial time. -/
theorem computableInPolyTime_bitsAddMod :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bitsAddMod p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList unaryUnit
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hc : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.2.headD false) :=
    pheadD psnd
  have hai : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.1.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp (psnd.comp pfst)) (pfst.comp psnd)
  have hbi : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.2.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp (psnd.comp psnd)) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) addModStep :=
    pcons (((hai.and hbi).or (hai.and hc)).or (hbi.and hc))
      (pcons (hai.beq_bool (hbi.beq_bool hc).not).not (ptail psnd))
  have hiter := pfst.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨r, a, b⟩ j _ ↦ by
      obtain ⟨_, rev, hst, hlen, _⟩ := bitsAddMod_inv r a b j
      rw [hst, List.length_cons, hlen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, length_unaryUnit]
      omega
  exact (prev (ptail hiter)).of_eq fun _ ↦ rfl

/-! ### Fixed-Width `r`-Bit Modular Negation -/

/-- Fixed-width `r`-bit modular negation `(2 ^ r - evalBits a % 2 ^ r) % 2 ^ r`. -/
@[expose] def bitsNegMod (r : ℕ) (a : List Bool) : List Bool :=
  bitsAddMod r ((List.range r).map fun i ↦ !(a.getD i false)) [true]

private lemma evalBits_map_not (r : ℕ) (a : List Bool) :
    evalBits ((List.range r).map fun i ↦ !(a.getD i false)) + evalBits (toBits r (evalBits a)) =
      2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, evalBits_append,
      List.length_map, List.length_range, toBits_add_one_right, evalBits_append, length_toBits,
      testBit_evalBits]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hbt : evalBits [true] = 1 := rfl
    have hbf : evalBits [false] = 0 := rfl
    cases a.getD r false
    · rw [Bool.not_false, hbt, hbf, pow_succ']
      omega
    · rw [Bool.not_true, hbt, hbf, pow_succ']
      omega

/-- `bitsNegMod r a` always has bit-length `r`. -/
@[simp, grind =] theorem length_bitsNegMod (r : ℕ) (a : List Bool) :
    (bitsNegMod r a).length = r := by
  simp [bitsNegMod]

/-- `evalBits (bitsNegMod r a) = (2 ^ r - evalBits a % 2 ^ r) % 2 ^ r`. -/
@[simp, grind =] theorem evalBits_bitsNegMod (r : ℕ) (a : List Bool) :
    evalBits (bitsNegMod r a) = (2 ^ r - evalBits a % 2 ^ r) % 2 ^ r := by
  rw [bitsNegMod, evalBits_bitsAddMod]
  have h1 := evalBits_map_not r a
  rw [evalBits_toBits] at h1
  have hlt := Nat.mod_lt (evalBits a) (pow_pos (by decide : 0 < 2) r)
  have hone : evalBits [true] = 1 := rfl
  rw [hone, show evalBits ((List.range r).map fun i ↦ !(a.getD i false)) + 1 =
      2 ^ r - evalBits a % 2 ^ r by omega]

/-- `bitsNegMod` is computable in polynomial time. -/
theorem computableInPolyTime_bitsNegMod :
    ComputableInPolyTime (encodeProdList unaryUnit id) (id : List Bool → List Bool)
      (fun p ↦ bitsNegMod p.1 p.2) :=
  ((pfst.prodMk ((pfst.build_bool_list (pgetD (pfst.comp psnd) psnd).not).prodMk
    (pconst [true]))).comp computableInPolyTime_bitsAddMod).of_eq fun _ ↦ rfl

/-! ### Fixed-Width `r`-Bit Modular Multiplication and Repeated Squaring -/

/-- Fixed-width `r`-bit modular multiplication `(evalBits a * evalBits b) % 2 ^ r`. -/
@[expose] def bitsMulMod (r : ℕ) (a b : List Bool) : List Bool :=
  iterUnary
    (fun q ↦
      if q.1.1.2.2.getD q.1.2 false then
        bitsAddMod q.1.1.1 q.2
          ((List.range q.1.1.1).map fun j ↦ decide (q.1.2 ≤ j) && q.1.1.2.1.getD (j - q.1.2) false)
      else q.2)
    (fun p ↦ List.replicate p.1 false) (r, a, b) r

private abbrev mulModStep : (((ℕ × List Bool × List Bool) × ℕ) × List Bool) → List Bool :=
  fun q ↦
    if q.1.1.2.2.getD q.1.2 false then
      bitsAddMod q.1.1.1 q.2
        ((List.range q.1.1.1).map fun j ↦ decide (q.1.2 ≤ j) && q.1.1.2.1.getD (j - q.1.2) false)
    else q.2

private lemma length_mulModIter (r : ℕ) (a b : List Bool) (k : ℕ) :
    (iterUnary mulModStep (fun p ↦ List.replicate p.1 false) (r, a, b) k).length = r := by
  induction k with
  | zero =>
    rw [iterUnary_zero]
    simp
  | succ _ ih =>
    rw [iterUnary_succ]
    dsimp only [mulModStep]
    split_ifs <;> simp [ih]

private lemma evalBits_shl (r i : ℕ) (a : List Bool) :
    evalBits ((List.range r).map fun j ↦ decide (i ≤ j) && a.getD (j - i) false) =
      (evalBits a * 2 ^ i) % 2 ^ r := by
  rw [← evalBits_toBits r (evalBits a * 2 ^ i)]
  congr 1
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  simp only [toBits_def, List.getElem_map, List.getElem_range]
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, testBit_evalBits]

private lemma evalBits_mulModIter (r : ℕ) (a b : List Bool) (k : ℕ) :
    evalBits (iterUnary mulModStep (fun p ↦ List.replicate p.1 false) (r, a, b) k) =
      (evalBits a * evalBits (toBits k (evalBits b))) % 2 ^ r := by
  induction k with
  | zero =>
    rw [iterUnary_zero]
    have hrep : evalBits (List.replicate r false) = 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [List.replicate_succ, evalBits_cons, ih]
        rfl
    simp [hrep]
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [mulModStep]
    rw [toBits_add_one_right, evalBits_append, length_toBits, testBit_evalBits, evalBits_cons,
      evalBits_nil]
    cases hb : b.getD k false
    · rw [ite_eq_right (by simp), ih]
      simp
    · rw [ite_eq_left (by simp), evalBits_bitsAddMod, ih, evalBits_shl, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod]
      simp [mul_add]

/-- `bitsMulMod r a b` always has bit-length `r`. -/
@[simp, grind =] theorem length_bitsMulMod (r : ℕ) (a b : List Bool) :
    (bitsMulMod r a b).length = r :=
  length_mulModIter r a b r

/-- `evalBits (bitsMulMod r a b) = (evalBits a * evalBits b) % 2 ^ r`. -/
@[simp, grind =] theorem evalBits_bitsMulMod (r : ℕ) (a b : List Bool) :
    evalBits (bitsMulMod r a b) = (evalBits a * evalBits b) % 2 ^ r := by
  change evalBits (iterUnary mulModStep (fun p ↦ List.replicate p.1 false) (r, a, b) r) = _
  rw [evalBits_mulModIter, evalBits_toBits, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- `bitsMulMod` is computable in polynomial time. -/
theorem computableInPolyTime_bitsMulMod :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bitsMulMod p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList unaryUnit
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hr : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hi : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.2) :=
    pfst.comp psnd
  have ha : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.1) :=
    ((pfst.comp pfst).comp psnd).comp pfst
  have hb : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((ℕ × List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.2) :=
    ((pfst.comp pfst).comp psnd).comp psnd
  have hshl := hr.build_bool_list
    ((ple (pfst.comp hi) psnd).and (pgetD (pfst.comp ha) (psub psnd (pfst.comp hi))))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) mulModStep :=
    ComputableInPolyTime.ite (pgetD hb hi) ((hr.prodMk (psnd.prodMk hshl)).comp
      computableInPolyTime_bitsAddMod) psnd
  refine (pfst.iterate_unary (preplicate pfst (pconst false)) hstep Polynomial.X
    fun ⟨r, a, b⟩ j _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [length_mulModIter, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
  omega

/-- Fixed-width `r`-bit repeated squaring `(evalBits x) ^ (2 ^ t) % 2 ^ r`. -/
@[expose] def bitsSqPowMod (r : ℕ) (x : List Bool) (t : ℕ) : List Bool :=
  iterUnary (fun q ↦ bitsMulMod q.1.1.1 q.2 q.2)
    (fun p ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false) (r, x, t) t

private abbrev sqPowStep : (((ℕ × List Bool × ℕ) × ℕ) × List Bool) → List Bool :=
  fun q ↦ bitsMulMod q.1.1.1 q.2 q.2

private lemma length_sqPowIter (r : ℕ) (x : List Bool) (t k : ℕ) :
    (iterUnary sqPowStep (fun p ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false)
      (r, x, t) k).length = r := by
  induction k with
  | zero =>
    rw [iterUnary_zero]
    simp
  | succ _ ih =>
    rw [iterUnary_succ]
    dsimp only [sqPowStep]
    simp

/-- `bitsSqPowMod r x t` always has bit-length `r`. -/
@[simp, grind =] theorem length_bitsSqPowMod (r : ℕ) (x : List Bool) (t : ℕ) :
    (bitsSqPowMod r x t).length = r :=
  length_sqPowIter r x t t

/-- `evalBits (bitsSqPowMod r x t) = evalBits x ^ (2 ^ t) % 2 ^ r`. -/
@[simp, grind =] theorem evalBits_bitsSqPowMod (r : ℕ) (x : List Bool) (t : ℕ) :
    evalBits (bitsSqPowMod r x t) = evalBits x ^ (2 ^ t) % 2 ^ r := by
  change evalBits (iterUnary sqPowStep (fun p ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false)
    (r, x, t) t) = _
  induction t with
  | zero =>
    rw [iterUnary_zero]
    dsimp only
    rw [← toBits_eq_map_getD, evalBits_toBits]
    simp
  | succ t ih =>
    have hstep : ∀ k, iterUnary sqPowStep
        (fun p ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false) (r, x, t + 1) k =
        iterUnary sqPowStep (fun p ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false)
          (r, x, t) k := fun k ↦ by
      induction k with
      | zero =>
        rw [iterUnary_zero, iterUnary_zero]
      | succ _ ihk =>
        rw [iterUnary_succ, iterUnary_succ]
        dsimp only [sqPowStep]
        rw [ihk]
    rw [iterUnary_succ]
    dsimp only [sqPowStep]
    rw [hstep t, evalBits_bitsMulMod, ih, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, ← two_mul,
      ← pow_succ']

/-- `bitsSqPowMod` is computable in polynomial time. -/
theorem computableInPolyTime_bitsSqPowMod :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id unaryUnit))
      (id : List Bool → List Bool) (fun p ↦ bitsSqPowMod p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × List Bool × ℕ ↦ (List.range p.1).map fun i ↦ p.2.1.getD i false) :=
    pfst.build_bool_list (pgetD (pfst.comp (psnd.comp pfst)) psnd)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      (id : List Bool → List Bool) sqPowStep :=
    (((pfst.comp pfst).comp pfst).prodMk (psnd.prodMk psnd)).comp computableInPolyTime_bitsMulMod
  refine ((psnd.comp psnd).iterate_unary hinit hstep Polynomial.X fun ⟨r, x, t⟩ j _ ↦ ?_).of_eq
    fun _ ↦ rfl
  rw [length_sqPowIter, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
  omega

/-! ### Fixed-Width `r`-Bit Modular Equality -/

/-- Fixed-width `r`-bit modular equality `evalBits a % 2 ^ r = evalBits b % 2 ^ r`. -/
@[expose] def bitsModEq (r : ℕ) (a b : List Bool) : Bool :=
  (List.range r).all fun i ↦ a.getD i false == b.getD i false

/-- `bitsModEq r a b = true` iff `evalBits a % 2 ^ r = evalBits b % 2 ^ r`. -/
@[simp, grind =] theorem bitsModEq_iff (r : ℕ) (a b : List Bool) :
    bitsModEq r a b = true ↔ evalBits a % 2 ^ r = evalBits b % 2 ^ r := by
  rw [bitsModEq, List.all_eq_true, ← evalBits_toBits r (evalBits a),
    ← evalBits_toBits r (evalBits b),
    toBits_eq_map_getD, toBits_eq_map_getD]
  constructor
  · intro h
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simpa using h i (List.mem_range.mpr hi)
  · intro h i hi
    rw [List.mem_range] at hi
    have hmap := congrArg (toBits r) h
    rw [toBits_evalBits_map_getD, toBits_evalBits_map_getD] at hmap
    have hget := congrArg (fun L : List Bool ↦ L.getD i false) hmap
    simp [List.getD_eq_getElem?_getD, hi] at hget
    simp [hget]

/-- `bitsModEq` is computable in polynomial time. -/
theorem computableInPolyTime_bitsModEq :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id)) encodeBool
      (fun p ↦ bitsModEq p.1 p.2.1 p.2.2) :=
  pfst.forall_lt
    ((pgetD (pfst.comp (psnd.comp pfst)) psnd).beq_bool (pgetD (pfst.comp (psnd.comp psnd)) psnd))

end Papers.arxiv_2304_03988
