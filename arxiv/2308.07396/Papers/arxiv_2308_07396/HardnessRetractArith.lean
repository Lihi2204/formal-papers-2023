module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessVerifier

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Subtraction, Bit Slicing, and Euclidean Coprimality

Supporting fixed-width polynomial-time binary arithmetic primitives over LSB-first `List Bool` for
the Section 4.2 (`thm:rep_prop_hard`) retraction of Brandenberg and Stursberg, *Extremal solutions
for Network Flow with Differential Constraints -- A Generalization of Spanning Trees*
(`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.subStep`, `Papers.arxiv_2308_07396.subBits`,
  `Papers.arxiv_2308_07396.evalBits_subBits_of_le`,
  `Papers.arxiv_2308_07396.computableInPolyTime_subBits`: polynomial-time ripple-borrow binary
  subtraction.
- `Papers.arxiv_2308_07396.sliceBits`, `Papers.arxiv_2308_07396.sliceBits_def`,
  `Papers.arxiv_2308_07396.length_sliceBits`, `Papers.arxiv_2308_07396.getD_sliceBits`,
  `Papers.arxiv_2308_07396.evalBits_sliceBits_zero_of_le`,
  `Papers.arxiv_2308_07396.sliceBits_append_left`,
  `Papers.arxiv_2308_07396.sliceBits_append_right`: fixed-width zero-padded bit slicing.
- `Papers.arxiv_2308_07396.gcdStep`, `Papers.arxiv_2308_07396.coprimeBits`,
  `Papers.arxiv_2308_07396.coprimeBits_def`,
  `Papers.arxiv_2308_07396.coprimeBits_eq_decide`,
  `Papers.arxiv_2308_07396.computableInPolyTime_coprimeBits`: fixed-width polynomial-time binary
  Euclidean coprimality test.

## Source correspondence

Computational encoding arithmetic supporting Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

/-! ### 1. Polynomial-Time Combinator Helpers -/

section PolyHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple_u {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {f : α → Bool} {g : α → List Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma pheadD {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail

private lemma prev {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).reverse) :=
  hf.comp computableInPolyTime_list_reverse

private lemma pxor {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  ((hf.and hg.not).or (hf.not.and hg)).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

private lemma pcmp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ cmpBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_cmpBits

private lemma peqB {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ eqBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eqBits

end PolyHelpers

/-! ### 2. Polynomial-Time Binary Subtraction, Bit Slicing, and Coprimality -/

section SubAndCoprime

/-- Step function for LSB-first ripple-borrow subtraction. -/
def subStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := q.1.1.1.getD q.1.2 false
  let bk := q.1.1.2.getD q.1.2 false
  let br := q.2.headD false
  let d := xor (xor ak bk) br
  let br' := (!ak && (bk || br)) || (bk && br)
  br' :: d :: q.2.tail

lemma subStep_def (q : ((List Bool × List Bool) × ℕ) × List Bool) :
    subStep q =
      let ak := q.1.1.1.getD q.1.2 false
      let bk := q.1.1.2.getD q.1.2 false
      let br := q.2.headD false
      ((!ak && (bk || br)) || (bk && br)) :: (xor (xor ak bk) br) :: q.2.tail := rfl

/-- Binary subtraction on LSB-first `List Bool`, returning `evalBits a - evalBits b` whenever
`evalBits b ≤ evalBits a`, with length `max a.length b.length`. -/
def subBits (a b : List Bool) : List Bool :=
  (iterUnary subStep (fun _ ↦ [false]) (a, b) (max a.length b.length)).tail.reverse

lemma subBits_def (a b : List Bool) :
    subBits a b =
      (iterUnary subStep (fun _ ↦ [false]) (a, b) (max a.length b.length)).tail.reverse := rfl

private lemma evalBits_take_succ (a : List Bool) (k : ℕ) :
    evalBits (a.take (k + 1)) = evalBits (a.take k) + 2 ^ k * (a.getD k false).toNat := by
  induction a generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, evalBits_cons, List.getD_cons_succ, pow_succ', ih k']
      ring

private lemma subStep_inv (a b : List Bool) (k : ℕ) :
    (iterUnary subStep (fun _ ↦ [false]) (a, b) k).length = k + 1 ∧
    evalBits (iterUnary subStep (fun _ ↦ [false]) (a, b) k).tail.reverse + evalBits (b.take k) =
      evalBits (a.take k) +
        2 ^ k * ((iterUnary subStep (fun _ ↦ [false]) (a, b) k).headD false).toNat := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    set st := iterUnary subStep (fun _ ↦ [false]) (a, b) k
    have htail_len : st.tail.length = k := by simp [List.length_tail, ih.1]
    dsimp only [subStep]
    refine ⟨by simp [htail_len], ?_⟩
    simp only [List.tail_cons, List.headD_cons, List.reverse_cons, evalBits_append,
      List.length_reverse, htail_len, evalBits_cons, evalBits_nil, mul_zero, add_zero,
      evalBits_take_succ, pow_succ']
    have hbit : (xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
        (b.getD k false).toNat + (st.headD false).toNat =
        (a.getD k false).toNat +
          2 * ((!a.getD k false && (b.getD k false || st.headD false)) ||
            (b.getD k false && st.headD false)).toNat := by
      cases a.getD k false <;> cases b.getD k false <;> cases st.headD false <;> decide
    have hmul : 2 ^ k * (xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
        2 ^ k * (b.getD k false).toNat + 2 ^ k * (st.headD false).toNat =
        2 ^ k * (a.getD k false).toNat +
          2 ^ k * 2 * ((!a.getD k false && (b.getD k false || st.headD false)) ||
            (b.getD k false && st.headD false)).toNat := by
      calc _ = 2 ^ k * ((xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
            (b.getD k false).toNat + (st.headD false).toNat) := by ring
        _ = 2 ^ k * ((a.getD k false).toNat +
            2 * ((!a.getD k false && (b.getD k false || st.headD false)) ||
              (b.getD k false && st.headD false)).toNat) := by rw [hbit]
        _ = _ := by ring
    linarith [ih.2]

lemma length_subBits (a b : List Bool) : (subBits a b).length = max a.length b.length := by
  have h := (subStep_inv a b (max a.length b.length)).1
  rw [subBits_def, List.length_reverse, List.length_tail, h, Nat.add_sub_cancel]

lemma evalBits_subBits_of_le {a b : List Bool} (hle : evalBits b ≤ evalBits a) :
    evalBits (subBits a b) = evalBits a - evalBits b := by
  set k := max a.length b.length
  have h := (subStep_inv a b k).2
  set st := iterUnary subStep (fun _ ↦ [false]) (a, b) k
  rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)] at h
  change evalBits (subBits a b) + evalBits b = evalBits a + 2 ^ k * (st.headD false).toNat at h
  have hlt : evalBits (subBits a b) < 2 ^ k := by
    dsimp only [k]; rw [← length_subBits a b]; exact evalBits_lt_pow _
  cases hbr : st.headD false
  · simp only [hbr, Bool.toNat_false, mul_zero, add_zero] at h; omega
  · simp only [hbr, Bool.toNat_true, mul_one] at h; omega

theorem computableInPolyTime_subBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id
      (fun p ↦ subBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hlen1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  let hlen2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  let hbound : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (ple_u hlen1 hlen2) hlen2 hlen1).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only; by_cases h : a.length ≤ b.length <;> simp [h, max_def]
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hak : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)
  have hbk : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)
  have hbr : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.2.headD false) :=
    pheadD psnd
  have hd := pxor (pxor hak hbk) hbr
  have hbr' := (hak.not.and (hbk.or hbr)).or (hbk.and hbr)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) subStep :=
    pcons hbr' (pcons hd (ptail psnd))
  have hlen : ∀ (x : List Bool × List Bool) (j : ℕ), j ≤ max x.1.length x.2.length →
      (iterUnary subStep (fun _ ↦ [false]) x j).length ≤
        (Polynomial.X + Polynomial.C 1).eval (enc x).length := by
    intro x j hj
    rw [(subStep_inv x.1 x.2 j).1]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, enc,
      length_encodeProdList, id_eq]
    omega
  exact prev (ptail (hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    hlen))

private lemma psubB {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ subBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_subBits

/-- Extracts a fixed-width `n`-bit slice from `xs` starting at offset `off`, zero-padding past
the end of `xs`. -/
def sliceBits (xs : List Bool) (off n : ℕ) : List Bool :=
  (List.range n).map fun i ↦ xs.getD (off + i) false

lemma sliceBits_def (xs : List Bool) (off n : ℕ) :
    sliceBits xs off n = (List.range n).map fun i ↦ xs.getD (off + i) false := rfl

@[simp]
lemma length_sliceBits (xs : List Bool) (off n : ℕ) : (sliceBits xs off n).length = n := by
  simp [sliceBits]

lemma getD_sliceBits (xs : List Bool) (off n i : ℕ) :
    (sliceBits xs off n).getD i false = if i < n then xs.getD (off + i) false else false := by
  by_cases hi : i < n
  · rw [ite_eq_left hi, sliceBits_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hi])]
    simp
  · rw [ite_eq_right hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega)]
    rfl

lemma evalBits_sliceBits_zero_of_le {xs : List Bool} {n : ℕ} (h : xs.length ≤ n) :
    evalBits (sliceBits xs 0 n) = evalBits xs := by
  have heq : sliceBits xs 0 n = xs ++ List.replicate (n - xs.length) false := by
    refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
    simp only [length_sliceBits] at hi
    simp only [sliceBits, List.getElem_map, List.getElem_range, zero_add]
    by_cases hix : i < xs.length
    · rw [List.getElem_append_left hix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]
      rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  rw [heq, evalBits_append]
  have hrep : ∀ k, evalBits (List.replicate k false) = 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
  rw [hrep, mul_zero, add_zero]

lemma sliceBits_append_left {u v : List Bool} {m : ℕ} (hu : u.length = m) :
    sliceBits (u ++ v) 0 m = u := by
  refine List.ext_getElem (by simp [hu]) fun i hi _ ↦ ?_
  simp only [length_sliceBits] at hi
  simp only [sliceBits, List.getElem_map, List.getElem_range, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < u.length),
    List.getElem?_eq_getElem (by omega : i < u.length), Option.getD_some]

lemma sliceBits_append_right {u v : List Bool} {m : ℕ} (hu : u.length = m)
    (hv : v.length = m) : sliceBits (u ++ v) m m = v := by
  refine List.ext_getElem (by simp [hv]) fun i hi _ ↦ ?_
  simp only [length_sliceBits] at hi
  have him : m + i - u.length = i := by omega
  simp only [sliceBits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : u.length ≤ m + i), him,
    List.getElem?_eq_getElem (by omega : i < v.length), Option.getD_some]

private lemma pslice {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fxs : α → List Bool} {foff fn : α → ℕ}
    (hxs : ComputableInPolyTime ea id fxs) (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ sliceBits (fxs x) (foff x) (fn x)) :=
  hn.build_bool_list (pgetD (pfst.comp hxs) (padd (pfst.comp hoff) psnd))

/-- Step function for fixed-width binary Euclidean GCD over `2 * m`-bit packed `(u, v)`. -/
def gcdStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let m := max q.1.1.1.length q.1.1.2.length
  let u := sliceBits q.2 0 m
  let v := sliceBits q.2 m m
  if eqBits u v then q.2
  else if !u.headD false then sliceBits u.tail 0 m ++ v
  else if !v.headD false then u ++ sliceBits v.tail 0 m
  else if cmpBits u v then u ++ sliceBits (subBits v u).tail 0 m
  else sliceBits (subBits u v).tail 0 m ++ v

lemma gcdStep_def (q : ((List Bool × List Bool) × ℕ) × List Bool) :
    gcdStep q =
      let m := max q.1.1.1.length q.1.1.2.length
      let u := sliceBits q.2 0 m
      let v := sliceBits q.2 m m
      if eqBits u v then q.2
      else if !u.headD false then sliceBits u.tail 0 m ++ v
      else if !v.headD false then u ++ sliceBits v.tail 0 m
      else if cmpBits u v then u ++ sliceBits (subBits v u).tail 0 m
      else sliceBits (subBits u v).tail 0 m ++ v := rfl

/-- Fixed-width polynomial-time binary Euclidean coprimality check on LSB-first bitlists. -/
def coprimeBits (a b : List Bool) : Bool :=
  if eqBits a [] then eqBits b [true]
  else if eqBits b [] then eqBits a [true]
  else if !(a.headD false || b.headD false) then false
  else
    let m := max a.length b.length
    let st := iterUnary gcdStep
      (fun p ↦ sliceBits p.1 0 (max p.1.length p.2.length) ++
        sliceBits p.2 0 (max p.1.length p.2.length)) (a, b) (2 * m)
    eqBits (sliceBits st 0 m) [true]

lemma coprimeBits_def (a b : List Bool) :
    coprimeBits a b =
      if eqBits a [] then eqBits b [true]
      else if eqBits b [] then eqBits a [true]
      else if !(a.headD false || b.headD false) then false
      else
        let m := max a.length b.length
        let st := iterUnary gcdStep
          (fun p ↦ sliceBits p.1 0 (max p.1.length p.2.length) ++
            sliceBits p.2 0 (max p.1.length p.2.length)) (a, b) (2 * m)
        eqBits (sliceBits st 0 m) [true] := rfl

private lemma evalBits_headD (xs : List Bool) : (xs.headD false).toNat = evalBits xs % 2 := by
  cases xs with
  | nil => simp
  | cons b bs => cases b <;> simp [Bool.toNat]

private lemma evalBits_tail (xs : List Bool) : evalBits xs.tail = evalBits xs / 2 := by
  cases xs with
  | nil => simp
  | cons b bs => cases b <;> simp [Bool.toNat]; omega

private lemma gcd_two_mul_of_odd {x y : ℕ} (hy : y % 2 = 1) :
    Nat.gcd (2 * x) y = Nat.gcd x y :=
  Nat.Coprime.gcd_mul_left_cancel x (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hy))

private lemma gcd_self_two_mul_of_odd {x y : ℕ} (hx : x % 2 = 1) :
    Nat.gcd x (2 * y) = Nat.gcd x y := by
  rw [Nat.gcd_comm, gcd_two_mul_of_odd hx, Nat.gcd_comm]

private lemma gcd_inv_step {a b : List Bool}
    (ha : 1 ≤ evalBits a) (hb : 1 ≤ evalBits b) (hodd : evalBits a % 2 = 1 ∨ evalBits b % 2 = 1) :
    let m := max a.length b.length
    let init : List Bool × List Bool → List Bool :=
      fun p ↦ sliceBits p.1 0 (max p.1.length p.2.length) ++
        sliceBits p.2 0 (max p.1.length p.2.length)
    ∀ k : ℕ,
      let st := iterUnary gcdStep init (a, b) k
      let u := sliceBits st 0 m
      let v := sliceBits st m m
      st.length = 2 * m ∧
      1 ≤ evalBits u ∧ 1 ≤ evalBits v ∧
      (evalBits u % 2 = 1 ∨ evalBits v % 2 = 1) ∧
      Nat.gcd (evalBits u) (evalBits v) = Nat.gcd (evalBits a) (evalBits b) ∧
      (evalBits u ≠ evalBits v →
        2 ^ k * (evalBits u * evalBits v) ≤ evalBits a * evalBits b) := by
  intro m init k
  induction k with
  | zero =>
    rw [iterUnary_zero]
    have hu : sliceBits (init (a, b)) 0 m = sliceBits a 0 m :=
      sliceBits_append_left (length_sliceBits a 0 m)
    have hv : sliceBits (init (a, b)) m m = sliceBits b 0 m :=
      sliceBits_append_right (length_sliceBits a 0 m) (length_sliceBits b 0 m)
    have heu : evalBits (sliceBits (init (a, b)) 0 m) = evalBits a := by
      rw [hu, evalBits_sliceBits_zero_of_le (le_max_left _ _)]
    have hev : evalBits (sliceBits (init (a, b)) m m) = evalBits b := by
      rw [hv, evalBits_sliceBits_zero_of_le (le_max_right _ _)]
    refine ⟨by dsimp only [init, m]; simp [two_mul], ?_, ?_, ?_, ?_, ?_⟩
    · rw [heu]; exact ha
    · rw [hev]; exact hb
    · rw [heu, hev]; exact hodd
    · rw [heu, hev]
    · intro _; rw [heu, hev]; simp
  | succ k ih =>
    rcases ih with ⟨hlen, hu1, hv1, hodd', hgcd, hmul⟩
    rw [iterUnary_succ]
    set st := iterUnary gcdStep init (a, b) k
    set u := sliceBits st 0 m
    set v := sliceBits st m m
    have hu_len : u.length = m := length_sliceBits _ _ _
    have hv_len : v.length = m := length_sliceBits _ _ _
    have hu_tail_len : u.tail.length ≤ m := by rw [List.length_tail]; omega
    have hv_tail_len : v.tail.length ≤ m := by rw [List.length_tail]; omega
    have hstep_eq : gcdStep (((a, b), k), st) =
        if eqBits u v then st
        else if !u.headD false then sliceBits u.tail 0 m ++ v
        else if !v.headD false then u ++ sliceBits v.tail 0 m
        else if cmpBits u v then u ++ sliceBits (subBits v u).tail 0 m
        else sliceBits (subBits u v).tail 0 m ++ v := rfl
    rw [hstep_eq]
    by_cases heq : eqBits u v = true
    · rw [ite_eq_left heq]
      have heqv : evalBits u = evalBits v := by
        simpa [eqBits_eq_decide] using heq
      exact ⟨hlen, hu1, hv1, hodd', hgcd, fun hne ↦ absurd heqv hne⟩
    · have hne : evalBits u ≠ evalBits v := by
        simpa [eqBits_eq_decide] using heq
      have hne_mul := hmul hne
      rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr heq]; decide)]
      by_cases hu_even : (!u.headD false) = true
      · rw [ite_eq_left hu_even]
        have hu_mod : evalBits u % 2 = 0 := by
          have := evalBits_headD u
          simp only [Bool.not_eq_true'] at hu_even
          rw [hu_even, Bool.toNat_false] at this
          omega
        have hv_mod : evalBits v % 2 = 1 := by rcases hodd' with h | h <;> omega
        set u' := sliceBits u.tail 0 m
        have hu'_len : u'.length = m := length_sliceBits _ _ _
        have heu' : evalBits u' = evalBits u / 2 := by
          rw [evalBits_sliceBits_zero_of_le hu_tail_len, evalBits_tail]
        have heu'_mul : 2 * evalBits u' = evalBits u := by omega
        have hu'1 : 1 ≤ evalBits u' := by omega
        have hres_u : sliceBits (u' ++ v) 0 m = u' := sliceBits_append_left hu'_len
        have hres_v : sliceBits (u' ++ v) m m = v := sliceBits_append_right hu'_len hv_len
        refine ⟨by simp [hu'_len, hv_len, two_mul], ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
        · rw [hres_u]; exact hu'1
        · rw [hres_v]; exact hv1
        · rw [hres_v]; exact Or.inr hv_mod
        · rw [hres_u, hres_v, ← hgcd, ← heu'_mul, gcd_two_mul_of_odd hv_mod]
        · rw [hres_u, hres_v]
          calc 2 ^ (k + 1) * (evalBits u' * evalBits v) =
                2 ^ k * (2 * evalBits u' * evalBits v) := by ring
            _ = 2 ^ k * (evalBits u * evalBits v) := by rw [heu'_mul]
            _ ≤ evalBits a * evalBits b := hne_mul
      · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hu_even]; decide)]
        have hu_mod : evalBits u % 2 = 1 := by
          have := evalBits_headD u
          have hu_t : u.headD false = true := by
            cases h : u.headD false <;> simp_all
          rw [hu_t, Bool.toNat_true] at this
          omega
        by_cases hv_even : (!v.headD false) = true
        · rw [ite_eq_left hv_even]
          have hv_mod : evalBits v % 2 = 0 := by
            have := evalBits_headD v
            simp only [Bool.not_eq_true'] at hv_even
            rw [hv_even, Bool.toNat_false] at this
            omega
          set v' := sliceBits v.tail 0 m
          have hv'_len : v'.length = m := length_sliceBits _ _ _
          have hev' : evalBits v' = evalBits v / 2 := by
            rw [evalBits_sliceBits_zero_of_le hv_tail_len, evalBits_tail]
          have hev'_mul : 2 * evalBits v' = evalBits v := by omega
          have hv'1 : 1 ≤ evalBits v' := by omega
          have hres_u : sliceBits (u ++ v') 0 m = u := sliceBits_append_left hu_len
          have hres_v : sliceBits (u ++ v') m m = v' := sliceBits_append_right hu_len hv'_len
          refine ⟨by simp [hu_len, hv'_len, two_mul], ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
          · rw [hres_u]; exact hu1
          · rw [hres_v]; exact hv'1
          · rw [hres_u]; exact Or.inl hu_mod
          · rw [hres_u, hres_v, ← hgcd, ← hev'_mul, gcd_self_two_mul_of_odd hu_mod]
          · rw [hres_u, hres_v]
            calc 2 ^ (k + 1) * (evalBits u * evalBits v') =
                  2 ^ k * (evalBits u * (2 * evalBits v')) := by ring
              _ = 2 ^ k * (evalBits u * evalBits v) := by rw [hev'_mul]
              _ ≤ evalBits a * evalBits b := hne_mul
        · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hv_even]; decide)]
          have hv_mod : evalBits v % 2 = 1 := by
            have := evalBits_headD v
            have hv_t : v.headD false = true := by
              cases h : v.headD false <;> simp_all
            rw [hv_t, Bool.toNat_true] at this
            omega
          by_cases hcmp : cmpBits u v = true
          · rw [ite_eq_left hcmp]
            have huv : evalBits u ≤ evalBits v := by simpa [cmpBits_eq_decide] using hcmp
            have hsub_tail_len : (subBits v u).tail.length ≤ m := by
              have hlen_sub : (subBits v u).length = m := by
                rw [length_subBits, hv_len, hu_len, max_self]
              rw [List.length_tail, hlen_sub]; omega
            set v' := sliceBits (subBits v u).tail 0 m
            have hv'_len : v'.length = m := length_sliceBits _ _ _
            have hev' : evalBits v' = (evalBits v - evalBits u) / 2 := by
              rw [evalBits_sliceBits_zero_of_le hsub_tail_len, evalBits_tail,
                evalBits_subBits_of_le huv]
            have hev'_mul : 2 * evalBits v' = evalBits v - evalBits u := by omega
            have hv'1 : 1 ≤ evalBits v' := by omega
            have hres_u : sliceBits (u ++ v') 0 m = u := sliceBits_append_left hu_len
            have hres_v : sliceBits (u ++ v') m m = v' :=
              sliceBits_append_right hu_len hv'_len
            refine ⟨by simp [hu_len, hv'_len, two_mul], ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
            · rw [hres_u]; exact hu1
            · rw [hres_v]; exact hv'1
            · rw [hres_u]; exact Or.inl hu_mod
            · rw [hres_u, hres_v, ← hgcd, ← Nat.gcd_sub_self_right huv, ← hev'_mul,
                gcd_self_two_mul_of_odd hu_mod]
            · rw [hres_u, hres_v]
              have hlt_mul : 2 * (evalBits u * evalBits v') ≤ evalBits u * evalBits v := by
                rw [show 2 * (evalBits u * evalBits v') = evalBits u * (2 * evalBits v') by ring,
                  hev'_mul]
                exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              calc 2 ^ (k + 1) * (evalBits u * evalBits v') =
                    2 ^ k * (2 * (evalBits u * evalBits v')) := by ring
                _ ≤ 2 ^ k * (evalBits u * evalBits v) := Nat.mul_le_mul_left _ hlt_mul
                _ ≤ evalBits a * evalBits b := hne_mul
          · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hcmp]; decide)]
            have hvu : evalBits v ≤ evalBits u := by
              have hnot : ¬ evalBits u ≤ evalBits v := by simpa [cmpBits_eq_decide] using hcmp
              omega
            have hsub_tail_len : (subBits u v).tail.length ≤ m := by
              have hlen_sub : (subBits u v).length = m := by
                rw [length_subBits, hu_len, hv_len, max_self]
              rw [List.length_tail, hlen_sub]; omega
            set u' := sliceBits (subBits u v).tail 0 m
            have hu'_len : u'.length = m := length_sliceBits _ _ _
            have heu' : evalBits u' = (evalBits u - evalBits v) / 2 := by
              rw [evalBits_sliceBits_zero_of_le hsub_tail_len, evalBits_tail,
                evalBits_subBits_of_le hvu]
            have heu'_mul : 2 * evalBits u' = evalBits u - evalBits v := by omega
            have hu'1 : 1 ≤ evalBits u' := by omega
            have hres_u : sliceBits (u' ++ v) 0 m = u' := sliceBits_append_left hu'_len
            have hres_v : sliceBits (u' ++ v) m m = v :=
              sliceBits_append_right hu'_len hv_len
            refine ⟨by simp [hu'_len, hv_len, two_mul], ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
            · rw [hres_u]; exact hu'1
            · rw [hres_v]; exact hv1
            · rw [hres_v]; exact Or.inr hv_mod
            · rw [hres_u, hres_v, ← hgcd, ← Nat.gcd_sub_self_left hvu, ← heu'_mul,
                gcd_two_mul_of_odd hv_mod]
            · rw [hres_u, hres_v]
              have hlt_mul : 2 * (evalBits u' * evalBits v) ≤ evalBits u * evalBits v := by
                rw [show 2 * (evalBits u' * evalBits v) = (2 * evalBits u') * evalBits v by ring,
                  heu'_mul]
                exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              calc 2 ^ (k + 1) * (evalBits u' * evalBits v) =
                    2 ^ k * (2 * (evalBits u' * evalBits v)) := by ring
                _ ≤ 2 ^ k * (evalBits u * evalBits v) := Nat.mul_le_mul_left _ hlt_mul
                _ ≤ evalBits a * evalBits b := hne_mul

lemma coprimeBits_eq_decide (a b : List Bool) :
    coprimeBits a b = decide (Nat.Coprime (evalBits a) (evalBits b)) := by
  rw [coprimeBits_def]
  by_cases ha0 : eqBits a [] = true
  · rw [ite_eq_left ha0]
    have hea : evalBits a = 0 := by
      rw [eqBits_eq_decide, evalBits_nil, decide_eq_true_eq] at ha0; exact ha0
    rw [hea, eqBits_eq_decide]
    simp [Nat.Coprime, Nat.gcd_zero_left]
  · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr ha0]; decide)]
    have ha : 1 ≤ evalBits a := by
      have : evalBits a ≠ 0 := by
        rw [eqBits_eq_decide, evalBits_nil, decide_eq_true_eq] at ha0; exact ha0
      omega
    by_cases hb0 : eqBits b [] = true
    · rw [ite_eq_left hb0]
      have heb : evalBits b = 0 := by
        rw [eqBits_eq_decide, evalBits_nil, decide_eq_true_eq] at hb0; exact hb0
      rw [heb, eqBits_eq_decide]
      simp [Nat.Coprime, Nat.gcd_zero_right]
    · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hb0]; decide)]
      have hb : 1 ≤ evalBits b := by
        have : evalBits b ≠ 0 := by
          rw [eqBits_eq_decide, evalBits_nil, decide_eq_true_eq] at hb0; exact hb0
        omega
      by_cases hoddB : (a.headD false || b.headD false) = true
      · have hnot : (!(a.headD false || b.headD false)) = false := by rw [hoddB]; rfl
        rw [ite_eq_right (by rw [hnot]; decide)]
        have hodd : evalBits a % 2 = 1 ∨ evalBits b % 2 = 1 := by
          have h1 := evalBits_headD a
          have h2 := evalBits_headD b
          rcases Bool.or_eq_true_iff.mp hoddB with h | h
          · left; rw [h, Bool.toNat_true] at h1; omega
          · right; rw [h, Bool.toNat_true] at h2; omega
        set m := max a.length b.length
        have hinv := gcd_inv_step ha hb hodd (2 * m)
        rcases hinv with ⟨_, hu1, hv1, _, hgcd, hmul⟩
        set st := iterUnary gcdStep
          (fun p ↦ sliceBits p.1 0 (max p.1.length p.2.length) ++
            sliceBits p.2 0 (max p.1.length p.2.length)) (a, b) (2 * m)
        set u := sliceBits st 0 m
        set v := sliceBits st m m
        have heq_uv : evalBits u = evalBits v := by
          by_contra hne
          have hprod := hmul hne
          have ha_lt : evalBits a < 2 ^ m :=
            (evalBits_lt_pow a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          have hb_lt : evalBits b < 2 ^ m :=
            (evalBits_lt_pow b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          have hpow : evalBits a * evalBits b < 2 ^ (2 * m) := by
            rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
          have hge : 2 ^ (2 * m) ≤ 2 ^ (2 * m) * (evalBits u * evalBits v) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos hu1 hv1)
          omega
        rw [heq_uv, Nat.gcd_self] at hgcd
        rw [eqBits_eq_decide]
        change decide (evalBits u = 1) = decide (Nat.Coprime (evalBits a) (evalBits b))
        rw [heq_uv, hgcd]
      · have htrue : (!(a.headD false || b.headD false)) = true := by
          cases h1 : a.headD false <;> cases h2 : b.headD false <;> simp_all
        rw [ite_eq_left htrue]
        have ha_even : 2 ∣ evalBits a := by
          have := evalBits_headD a
          have h1 : a.headD false = false := by
            cases h : a.headD false <;> simp_all
          rw [h1, Bool.toNat_false] at this
          omega
        have hb_even : 2 ∣ evalBits b := by
          have := evalBits_headD b
          have h2 : b.headD false = false := by
            cases h : b.headD false <;> simp_all
          rw [h2, Bool.toNat_false] at this
          omega
        have hdvd : 2 ∣ Nat.gcd (evalBits a) (evalBits b) := Nat.dvd_gcd ha_even hb_even
        have hncop : ¬ Nat.Coprime (evalBits a) (evalBits b) := fun hcop ↦ by
          rw [Nat.Coprime] at hcop
          rw [hcop] at hdvd
          omega
        simp [hncop]

theorem computableInPolyTime_coprimeBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (fun p ↦ coprimeBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hlen1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  let hlen2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  let hmax : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (ple_u hlen1 hlen2) hlen2 hlen1).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only; by_cases h : a.length ≤ b.length <;> simp [h, max_def]
  let hbound := pmul (pconst 2) hmax
  let hinit := papp (pslice pfst (pconst 0) hmax) (pslice psnd (pconst 0) hmax)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hmS : ComputableInPolyTime encS unaryUnit
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ max q.1.1.1.length q.1.1.2.length) :=
    (pfst.comp pfst).comp hmax
  have huS := pslice psnd (pconst 0) hmS
  have hvS := pslice psnd hmS hmS
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) gcdStep :=
    ComputableInPolyTime.ite (peqB huS hvS) psnd
      (ComputableInPolyTime.ite (pheadD huS).not (papp (pslice (ptail huS) (pconst 0) hmS) hvS)
        (ComputableInPolyTime.ite (pheadD hvS).not (papp huS (pslice (ptail hvS) (pconst 0) hmS))
          (ComputableInPolyTime.ite (pcmp huS hvS)
            (papp huS (pslice (ptail (psubB hvS huS)) (pconst 0) hmS))
            (papp (pslice (ptail (psubB huS hvS)) (pconst 0) hmS) hvS))))
  let init : List Bool × List Bool → List Bool :=
    fun p ↦ sliceBits p.1 0 (max p.1.length p.2.length) ++
      sliceBits p.2 0 (max p.1.length p.2.length)
  have hlen : ∀ (x : List Bool × List Bool) (j : ℕ),
      j ≤ 2 * max x.1.length x.2.length →
      (iterUnary gcdStep init x j).length ≤
        (Polynomial.C 2 * Polynomial.X).eval (enc x).length := by
    intro ⟨a, b⟩ j _
    have hstep_len : ∀ k,
        (iterUnary gcdStep init (a, b) k).length = 2 * max a.length b.length := fun k ↦ by
      induction k with
      | zero => simp [init, two_mul]
      | succ k ih =>
        rw [iterUnary_succ]
        dsimp only [gcdStep]
        split_ifs <;> simp [ih, two_mul]
    rw [hstep_len j]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, enc,
      length_encodeProdList, id_eq]
    omega
  have hiter := hbound.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X) hlen
  have hloop := peqB (pslice hiter (pconst 0) hmax) (pconst [true])
  refine (ComputableInPolyTime.ite (peqB pfst (pconst [])) (peqB psnd (pconst [true]))
    (ComputableInPolyTime.ite (peqB psnd (pconst [])) (peqB pfst (pconst [true]))
      (ComputableInPolyTime.ite ((pheadD pfst).or (pheadD psnd)).not (pconst false)
        hloop))).of_eq fun ⟨a, b⟩ ↦ rfl

end SubAndCoprime

end Papers.arxiv_2308_07396
