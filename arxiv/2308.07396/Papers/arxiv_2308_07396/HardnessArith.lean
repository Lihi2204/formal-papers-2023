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

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PairSubsetSum

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Arithmetic and Token Extraction Helpers

Supporting binary arithmetic primitives over LSB-first `List Bool` in `ComputableInPolyTime` for
the Section 4.2 $\mathrm{NP}$-completeness proof of Brandenberg and Stursberg, *Extremal solutions
for Network Flow with Differential Constraints -- A Generalization of Spanning Trees*
(`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.evalBits`: LSB-first natural-number evaluation of `List Bool`.
- `Papers.arxiv_2308_07396.cmpBits`, `Papers.arxiv_2308_07396.eqBits`,
  `Papers.arxiv_2308_07396.addBits`, `Papers.arxiv_2308_07396.mulBits`,
  `Papers.arxiv_2308_07396.stripBits`: polynomial-time binary comparator, equality, addition,
  multiplication, trailing-zero stripping, and unary-to-binary conversion
  (`computableInPolyTime_encodeBinaryNat_unary`).
- `Papers.arxiv_2308_07396.prodBitsRec`, `Papers.arxiv_2308_07396.sumBitsRec`,
  `Computability.ComputableInPolyTime.prodBits` (via `prodBits_poly`),
  `Computability.ComputableInPolyTime.sumBits` (via `sumBits_poly`): bounded iterated binary
  products and sums.
- `Papers.arxiv_2308_07396.nthBinTokenBits`, `Papers.arxiv_2308_07396.binTokenCount`:
  polynomial-time extraction and counting of tokens in 2-bit-delimited `encodeBinaryNatList`.

## Source correspondence

Computational binary arithmetic helpers supporting Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma prepl {f : α → ℕ} {g : α → Bool}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate
private lemma plist (f : α → Bool) (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ [f x]) :=
  hf.comp computableInPolyTime_list_encodeBool_to_list
private lemma pxor {f g : α → Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  ((hf.and hg.not).or (hf.not.and hg)).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

end PolyHelpers

/-- Value of an LSB-first bit list `bs : List Bool` as a natural number. -/
def evalBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * evalBits bs

lemma evalBits_def (bs : List Bool) :
    evalBits bs = match bs with | [] => 0 | b :: bs => b.toNat + 2 * evalBits bs := by
  cases bs <;> rfl

@[simp, grind =] lemma evalBits_nil : evalBits [] = 0 := rfl
@[simp, grind =] lemma evalBits_cons (b : Bool) (bs : List Bool) :
    evalBits (b :: bs) = b.toNat + 2 * evalBits bs := rfl

lemma evalBits_append (a b : List Bool) :
    evalBits (a ++ b) = evalBits a + 2 ^ a.length * evalBits b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, evalBits_cons, List.length_cons, pow_succ', ih]
    ring

lemma evalBits_replicate_false (k : ℕ) (b : List Bool) :
    evalBits (List.replicate k false ++ b) = 2 ^ k * evalBits b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, evalBits_cons, Bool.toNat_false, zero_add, ih,
      pow_succ']
    ring

lemma evalBits_lt_pow (a : List Bool) : evalBits a < 2 ^ a.length := by
  induction a with
  | nil => simp
  | cons b bs ih =>
    simp only [evalBits_cons, List.length_cons, pow_succ']
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega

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

private lemma evalBits_take_eq_self {a : List Bool} {k : ℕ} (hk : a.length ≤ k) :
    evalBits (a.take k) = evalBits a := by
  rw [List.take_of_length_le hk]

/-- Evaluates `encodeBinaryNat n` back to `n`. -/
@[simp]
lemma evalBits_encodeBinaryNat (n : ℕ) : evalBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hcons : encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
            Nat.bit0_bits k (by omega)]
          rfl
        · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
            Nat.bit1_bits k]
          rfl
      rw [hcons, evalBits_cons, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

lemma encodeBinaryNat_eq_of_getLast? {L : List Bool} (h : L = [] ∨ L.getLast? = some true) :
    encodeBinaryNat (evalBits L) = L := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    cases bs with
    | nil =>
      rcases h with h0 | h1
      · cases h0
      · simp only [List.getLast?_singleton, Option.some.injEq] at h1
        subst h1
        rw [evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true,
          encodeBinaryNat_def, Nat.one_bits]
    | cons b' bs' =>
      have hbs : (b' :: bs') = [] ∨ (b' :: bs').getLast? = some true := by
        rcases h with h0 | h1
        · cases h0
        · right; simpa using h1
      have ih' := ih hbs
      rw [encodeBinaryNat_def] at ih'
      have hne : evalBits (b' :: bs') ≠ 0 := by
        intro hz
        have hnil : (evalBits (b' :: bs')).bits = [] := by simp [hz]
        rw [ih'] at hnil; cases hnil
      rw [evalBits_cons, encodeBinaryNat_def]
      cases b with
      | false =>
        rw [Bool.toNat_false, zero_add, Nat.bit0_bits _ hne]
        exact congrArg (false :: ·) ih'
      | true =>
        rw [Bool.toNat_true, add_comm, Nat.bit1_bits _]
        exact congrArg (true :: ·) ih'

lemma lt_two_pow_length_encodeBinaryNat (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  conv_lhs => rw [← evalBits_encodeBinaryNat n]
  exact evalBits_lt_pow _

/-- Step function tracking strict `evalBits b < evalBits a` from LSB to MSB. -/
def cmpGtStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := q.1.1.1.getD q.1.2 false
  let bk := q.1.1.2.getD q.1.2 false
  [if ak == bk then q.2.headD false else ak && !bk]

/-- Binary `≤` comparison on LSB-first `List Bool`. -/
def cmpBits (a b : List Bool) : Bool :=
  !(iterUnary cmpGtStep (fun _ ↦ [false]) (a, b) (max a.length b.length)).headD false

lemma cmpBits_def (a b : List Bool) :
    cmpBits a b =
      !(iterUnary cmpGtStep (fun _ ↦ [false]) (a, b) (max a.length b.length)).headD false := rfl

lemma cmpBits_eq_decide (a b : List Bool) :
    cmpBits a b = decide (evalBits a ≤ evalBits b) := by
  have hinv : ∀ k, iterUnary cmpGtStep (fun _ ↦ [false]) (a, b) k =
      [decide (evalBits (b.take k) < evalBits (a.take k))] := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [cmpGtStep, List.headD_cons]
      rw [evalBits_take_succ, evalBits_take_succ]
      have ha : evalBits (a.take k) < 2 ^ k :=
        (evalBits_lt_pow _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      have hb : evalBits (b.take k) < 2 ^ k :=
        (evalBits_lt_pow _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      cases ha_bit : a.getD k false <;> cases hb_bit : b.getD k false <;>
        simp [Bool.toNat] <;> omega
  rw [cmpBits_def, hinv, List.headD_cons, evalBits_take_eq_self (le_max_left _ _),
    evalBits_take_eq_self (le_max_right _ _)]
  by_cases h : evalBits a ≤ evalBits b <;> simp [h]; omega

theorem computableInPolyTime_cmpBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (fun p ↦ cmpBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hlen1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  let hlen2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  let hbound : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (ple hlen1 hlen2) hlen2 hlen1).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only; by_cases h : a.length ≤ b.length <;> simp [h, max_def]
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hak : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)
  have hbk : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) cmpGtStep :=
    plist _ (ComputableInPolyTime.ite (hak.beq_bool hbk)
      (psnd.comp computableInPolyTime_list_headD) (hak.and hbk.not))
  have hlen : ∀ (x : List Bool × List Bool) (j : ℕ),
      j ≤ max x.1.length x.2.length →
      (iterUnary cmpGtStep (fun _ ↦ [false]) x j).length ≤
        (Polynomial.C 1).eval (enc x).length := by
    intro x j _
    have h1 : ∀ k, (iterUnary cmpGtStep (fun _ ↦ [false]) x k).length = 1 := fun k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; rfl
      | succ k ih => rw [iterUnary_succ]; simp [cmpGtStep]
    rw [h1 j]; simp
  exact ((hbound.iterate_unary (pconst [false]) hstep (Polynomial.C 1) hlen).comp
    computableInPolyTime_list_headD).not

/-- Binary equality comparison on LSB-first `List Bool`. -/
def eqBits (a b : List Bool) : Bool := cmpBits a b && cmpBits b a

lemma eqBits_def (a b : List Bool) : eqBits a b = (cmpBits a b && cmpBits b a) := rfl

lemma eqBits_eq_decide (a b : List Bool) :
    eqBits a b = decide (evalBits a = evalBits b) := by
  rw [eqBits_def, cmpBits_eq_decide, cmpBits_eq_decide]
  by_cases h : evalBits a = evalBits b
  · simp [h]
  · simp [h]; omega

theorem computableInPolyTime_eqBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      (fun p ↦ eqBits p.1 p.2) :=
  computableInPolyTime_cmpBits.and ((psnd.prodMk pfst).comp computableInPolyTime_cmpBits)

/-- Step function for LSB-first ripple-carry addition. -/
def addStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := q.1.1.1.getD q.1.2 false
  let bk := q.1.1.2.getD q.1.2 false
  let c := q.2.headD false
  let s := xor (xor ak bk) c
  let c' := (ak && bk) || (c && (ak || bk))
  c' :: s :: q.2.tail

/-- Binary addition on LSB-first `List Bool` (output length `max a.length b.length + 1`). -/
def addBits (a b : List Bool) : List Bool :=
  let st := iterUnary addStep (fun _ ↦ [false]) (a, b) (max a.length b.length)
  st.tail.reverse ++ [st.headD false]

lemma addBits_def (a b : List Bool) :
    addBits a b =
      let st := iterUnary addStep (fun _ ↦ [false]) (a, b) (max a.length b.length)
      st.tail.reverse ++ [st.headD false] := rfl

private lemma addStep_inv (a b : List Bool) (k : ℕ) :
    (iterUnary addStep (fun _ ↦ [false]) (a, b) k).length = k + 1 ∧
    evalBits (iterUnary addStep (fun _ ↦ [false]) (a, b) k).tail.reverse +
      2 ^ k * ((iterUnary addStep (fun _ ↦ [false]) (a, b) k).headD false).toNat =
      evalBits (a.take k) + evalBits (b.take k) := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    set st := iterUnary addStep (fun _ ↦ [false]) (a, b) k
    have hlen : st.length = k + 1 := ih.1
    have hev : evalBits st.tail.reverse + 2 ^ k * (st.headD false).toNat =
        evalBits (a.take k) + evalBits (b.take k) := ih.2
    have htail_len : st.tail.length = k := by simp [List.length_tail, hlen]
    dsimp only [addStep]
    refine ⟨by simp [htail_len], ?_⟩
    simp only [List.tail_cons, List.headD_cons, List.reverse_cons, evalBits_append,
      List.length_reverse, htail_len, evalBits_cons, evalBits_nil, mul_zero, add_zero,
      evalBits_take_succ, pow_succ']
    have hbit : (xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
        2 * ((a.getD k false && b.getD k false) ||
          (st.headD false && (a.getD k false || b.getD k false))).toNat =
        (a.getD k false).toNat + (b.getD k false).toNat + (st.headD false).toNat := by
      cases a.getD k false <;> cases b.getD k false <;> cases st.headD false <;> decide
    have hmul : 2 ^ k * (xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
        2 ^ k * 2 * ((a.getD k false && b.getD k false) ||
          (st.headD false && (a.getD k false || b.getD k false))).toNat =
        2 ^ k * ((a.getD k false).toNat + (b.getD k false).toNat + (st.headD false).toNat) := by
      calc _ = 2 ^ k * ((xor (xor (a.getD k false) (b.getD k false)) (st.headD false)).toNat +
            2 * ((a.getD k false && b.getD k false) ||
              (st.headD false && (a.getD k false || b.getD k false))).toNat) := by ring
        _ = _ := by rw [hbit]
    linarith

lemma length_addBits (a b : List Bool) :
    (addBits a b).length = max a.length b.length + 1 := by
  have h := (addStep_inv a b (max a.length b.length)).1
  rw [addBits_def]; dsimp only
  simp only [List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, zero_add, List.length_tail, h, Nat.add_sub_cancel]

lemma evalBits_addBits (a b : List Bool) :
    evalBits (addBits a b) = evalBits a + evalBits b := by
  have h := addStep_inv a b (max a.length b.length)
  set st := iterUnary addStep (fun _ ↦ [false]) (a, b) (max a.length b.length)
  have hlen : st.tail.length = max a.length b.length := by simp [List.length_tail, h.1]
  rw [addBits_def]; dsimp only
  rw [evalBits_append, List.length_reverse, hlen]
  simpa [evalBits_take_eq_self (le_max_left _ _),
    evalBits_take_eq_self (le_max_right _ _)] using h.2

theorem computableInPolyTime_addBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id
      (fun p ↦ addBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hlen1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  let hlen2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  let hbound : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (ple hlen1 hlen2) hlen2 hlen1).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only; by_cases h : a.length ≤ b.length <;> simp [h, max_def]
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hak : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)
  have hbk : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)
  have hc : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hs := pxor (pxor hak hbk) hc
  have hc' := (hak.and hbk).or (hc.and (hak.or hbk))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) addStep :=
    pcons hc' (pcons hs (psnd.comp computableInPolyTime_list_tail))
  have hlen : ∀ (x : List Bool × List Bool) (j : ℕ), j ≤ max x.1.length x.2.length →
      (iterUnary addStep (fun _ ↦ [false]) x j).length ≤
        (Polynomial.X + Polynomial.C 1).eval (enc x).length := by
    intro x j hj
    rw [(addStep_inv x.1 x.2 j).1]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, enc,
      length_encodeProdList, id_eq]
    omega
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) hlen
  exact papp ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse)
    (plist _ (hiter.comp computableInPolyTime_list_headD))

/-- Step function for binary shift-and-add multiplication. -/
def mulStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  if q.1.1.1.getD q.1.2 false then addBits q.2 (List.replicate q.1.2 false ++ q.1.1.2) else q.2

/-- Binary multiplication on LSB-first `List Bool`. -/
def mulBits (a b : List Bool) : List Bool :=
  iterUnary mulStep (fun _ ↦ []) (a, b) a.length

lemma mulBits_def (a b : List Bool) :
    mulBits a b = iterUnary mulStep (fun _ ↦ []) (a, b) a.length := rfl

private lemma mulStep_inv (a b : List Bool) (k : ℕ) :
    (iterUnary mulStep (fun _ ↦ []) (a, b) k).length ≤ k + b.length ∧
    evalBits (iterUnary mulStep (fun _ ↦ []) (a, b) k) = evalBits (a.take k) * evalBits b := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    dsimp only [mulStep]
    by_cases hk : a.getD k false = true
    · rw [ite_eq_left hk, length_addBits, evalBits_addBits, evalBits_replicate_false,
        List.length_append, List.length_replicate, evalBits_take_succ, hk, Bool.toNat_true,
        ih.2]
      refine ⟨by have := ih.1; omega, by ring⟩
    · have hbf : a.getD k false = false := Bool.eq_false_iff.mpr hk
      rw [ite_eq_right (by rw [hbf]; decide), evalBits_take_succ, hbf, Bool.toNat_false, ih.2]
      refine ⟨by have := ih.1; omega, by ring⟩

lemma length_mulBits_le (a b : List Bool) : (mulBits a b).length ≤ a.length + b.length :=
  (mulStep_inv a b a.length).1

lemma evalBits_mulBits (a b : List Bool) : evalBits (mulBits a b) = evalBits a * evalBits b := by
  rw [mulBits_def, (mulStep_inv a b a.length).2, evalBits_take_eq_self le_rfl]

theorem computableInPolyTime_mulBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id
      (fun p ↦ mulBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hcond : ComputableInPolyTime encS encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)
  have hshift : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
        List.replicate q.1.2 false ++ q.1.1.2) :=
    papp (prepl (pfst.comp psnd) (pconst false)) (pfst.comp (pfst.comp psnd))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) mulStep :=
    ComputableInPolyTime.ite hcond ((psnd.prodMk hshift).comp computableInPolyTime_addBits) psnd
  have hlen : ∀ (x : List Bool × List Bool) (j : ℕ), j ≤ x.1.length →
      (iterUnary mulStep (fun _ ↦ []) x j).length ≤ Polynomial.X.eval (enc x).length := by
    rintro ⟨a, b⟩ j hj
    have h1 := (mulStep_inv a b j).1
    simp only [Polynomial.eval_X, enc, length_encodeProdList, id_eq] at *
    omega
  exact hbound.iterate_unary (pconst []) hstep Polynomial.X hlen

/-- Strips trailing `false` bits from `bs`, yielding canonical `encodeBinaryNat (evalBits bs)`. -/
def stripBits (bs : List Bool) : List Bool :=
  let len := ((List.range bs.length).filter fun j ↦
    (List.range bs.length).any fun r ↦ decide (j ≤ r) && bs.getD r false).length
  (List.range len).map fun j ↦ bs.getD j false

lemma stripBits_eq_encodeBinaryNat (bs : List Bool) :
    stripBits bs = encodeBinaryNat (evalBits bs) := by
  let hasT (j : ℕ) : Bool := (List.range bs.length).any fun r ↦ decide (j ≤ r) && bs.getD r false
  by_cases hnone : ∀ r < bs.length, bs.getD r false = false
  · have hfilt : (List.range bs.length).filter hasT = [] := by
      rw [List.filter_eq_nil_iff]
      intro j _
      simp only [hasT, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        not_exists, not_and]
      intro r hr _
      rw [hnone r hr]; decide
    have hev : evalBits bs = 0 := by
      clear hfilt; induction bs using List.reverseRecOn with
      | nil => simp
      | append_singleton xs x ih =>
        have hx : x = false := by simpa using hnone xs.length (by simp)
        subst hx
        have hxs : ∀ r < xs.length, xs.getD r false = false := fun r hr ↦ by
          have h1 := hnone r (by simp; omega)
          rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr,
            ← List.getD_eq_getElem?_getD] at h1
        rw [evalBits_append, ih hxs]
        simp
    dsimp only [stripBits]
    change ((List.range (((List.range bs.length).filter hasT).length)).map
      fun j ↦ bs.getD j false) = _
    rw [hfilt, hev]
    simp
  · push Not at hnone
    obtain ⟨r₀, hr₀_lt, hr₀_ne⟩ := hnone
    have hr₀_t : bs.getD r₀ false = true := Bool.eq_true_of_not_eq_false hr₀_ne
    let S := (Finset.range bs.length).filter fun r ↦ bs.getD r false = true
    have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀_lt, hr₀_t⟩⟩
    let M := S.max' hS
    have hM_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hM_lt : M < bs.length := Finset.mem_range.mp hM_mem.1
    have hM_t : bs.getD M false = true := hM_mem.2
    have hM_max : ∀ r < bs.length, bs.getD r false = true → r ≤ M := fun r hr hrt ↦
      Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hrt⟩)
    have hhasT : ∀ j < bs.length, hasT j = decide (j ≤ M) := fun j _ ↦ by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [hasT, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨r, hr, hjr, hrt⟩ ↦ hjr.trans (hM_max r hr hrt),
        fun hjM ↦ ⟨M, hM_lt, hjM, hM_t⟩⟩
    have hcnt : ∀ n v, v ≤ n → ((List.range n).filter fun j ↦ decide (j < v)).length = v := by
      intro n; induction n with
      | zero => intro v hv; simp [show v = 0 by omega]
      | succ n ihn =>
        intro v hv
        by_cases hvn : v = n + 1
        · subst hvn
          rw [List.filter_eq_self.mpr fun r hr ↦ decide_eq_true (List.mem_range.mp hr)]
          simp
        · rw [List.range_succ, List.filter_append, List.length_append]
          simp [ihn v (by omega), show ¬ n < v by omega]
    have hlen_eq : ((List.range bs.length).filter hasT).length = M + 1 := by
      rw [List.filter_congr fun j hj ↦ hhasT j (List.mem_range.mp hj)]
      exact hcnt bs.length (M + 1) (by omega)
    let L := (List.range (M + 1)).map fun j ↦ bs.getD j false
    have hL_take : L = bs.take (M + 1) := by
      refine List.ext_getElem (by simp [L]; omega) fun j hj _ ↦ ?_
      simp only [L, List.length_map, List.length_range] at hj
      simp [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < bs.length)]
    have hL_last : L.getLast? = some true := by
      rw [List.getLast?_eq_getElem?, show L.length - 1 = M by simp [L],
        List.getElem?_eq_getElem (by simp [L])]
      simp only [L, List.getElem_map, List.getElem_range, Option.some.injEq]
      exact hM_t
    have hdrop : bs.drop (M + 1) = List.replicate (bs.length - (M + 1)) false := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp only [List.length_drop] at hj
      simp only [List.getElem_drop, List.getElem_replicate]
      by_contra hnt
      have ht : bs.getD (M + 1 + j) false = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact Bool.eq_true_of_not_eq_false (by simpa using hnt)
      have hle := hM_max (M + 1 + j) (by omega) ht
      omega
    have hev_eq : evalBits L = evalBits bs := by
      have hsplit : bs = bs.take (M + 1) ++ bs.drop (M + 1) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hsplit, evalBits_append, hdrop]
      have hrep : ∀ k, evalBits (List.replicate k false) = 0 := fun k ↦ by
        induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
      rw [hL_take, hrep, mul_zero, add_zero]
    change ((List.range (((List.range bs.length).filter hasT).length)).map
      fun j ↦ bs.getD j false) = _
    rw [hlen_eq]
    change L = encodeBinaryNat (evalBits bs)
    rw [← hev_eq, encodeBinaryNat_eq_of_getLast? (Or.inr hL_last)]

theorem computableInPolyTime_stripBits :
    ComputableInPolyTime (id : List Bool → List Bool) id stripBits := by
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  let hasT : List Bool × ℕ → Bool := fun q ↦
    (List.range q.1.length).any fun r ↦ decide (q.2 ≤ r) && q.1.getD r false
  have hhasT : ComputableInPolyTime enc1 encodeBool hasT :=
    (pfst.comp (computableInPolyTime_length id)).exists_lt
      ((ple (pfst.comp psnd) psnd).and (pgetD (pfst.comp pfst) psnd))
  have hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun bs ↦ ((List.range bs.length).filter fun j ↦ hasT (bs, j)).length) :=
    (computableInPolyTime_length id).count_lt hhasT
  exact hlen.build_bool_list (pgetD pfst psnd)

/-- Converts a unary natural number `k` to canonical `encodeBinaryNat k` in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNat_unary :
    ComputableInPolyTime unaryUnit id encodeBinaryNat := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ addBits p.2 [true]
  let raw : ℕ → List Bool := fun k ↦ iterUnary step (fun _ ↦ []) k k
  have hinv : ∀ (n k : ℕ), (iterUnary step (fun _ ↦ []) n k).length ≤ k + 1 ∧
      evalBits (iterUnary step (fun _ ↦ []) n k) = k := fun n k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]
      have hlen1 : (addBits (iterUnary step (fun _ ↦ []) n k) [true]).length =
          max (iterUnary step (fun _ ↦ []) n k).length 1 + 1 := length_addBits _ _
      have hev1 : evalBits (addBits (iterUnary step (fun _ ↦ []) n k) [true]) =
          evalBits (iterUnary step (fun _ ↦ []) n k) + 1 := by
        rw [evalBits_addBits, show evalBits [true] = 1 by decide]
      have hmax : max (iterUnary step (fun _ ↦ []) n k).length 1 ≤ k + 1 := max_le ih.1 (by omega)
      exact ⟨by rw [hlen1]; omega, by rw [hev1, ih.2]⟩
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pconst [true])).comp computableInPolyTime_addBits
  have hraw : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) raw :=
    (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
      (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
        dsimp only [id_eq] at hj
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit]
        exact (hinv x j).1.trans (by omega)
  exact (hraw.comp computableInPolyTime_stripBits).of_eq fun k ↦ by
    dsimp only [Function.comp_apply, raw]
    rw [stripBits_eq_encodeBinaryNat, (hinv k k).2]

/-- Recursive binary product over `0, ..., k - 1`. -/
def prodBitsRec (f : ℕ → List Bool) : ℕ → List Bool
  | 0 => [true]
  | k + 1 => mulBits (prodBitsRec f k) (f k)

lemma evalBits_prodBitsRec (f : ℕ → List Bool) (k : ℕ) :
    evalBits (prodBitsRec f k) = ∏ j ∈ Finset.range k, evalBits (f j) := by
  induction k with
  | zero => simp [prodBitsRec]
  | succ k ih =>
    rw [prodBitsRec, evalBits_mulBits, ih, Finset.prod_range_succ]

lemma length_prodBitsRec_le (f : ℕ → List Bool) (k M : ℕ)
    (hM : ∀ j < k, (f j).length ≤ M) : (prodBitsRec f k).length ≤ 1 + k * M := by
  induction k with
  | zero => simp [prodBitsRec]
  | succ k ih =>
    rw [prodBitsRec]
    have h1 := ih fun j hj ↦ hM j (by omega)
    have h2 := hM k (Nat.lt_succ_self k)
    have hmul := length_mulBits_le (prodBitsRec f k) (f k)
    rw [Nat.succ_mul]; omega

/-- Bounded binary product `prodBitsRec (fun j ↦ f (x, j)) (bound x)` is poly-time computable. -/
theorem prodBits_poly {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ prodBitsRec (fun j ↦ f (x, j)) (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦ mulBits q.2 (f q.1)
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [true]) x k = prodBitsRec (fun j ↦ f (x, j)) k :=
    fun x k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; rfl
      | succ k ih => rw [iterUnary_succ, ih]; rfl
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x → (iterUnary step (fun _ ↦ [true]) x j).length ≤
      (Polynomial.C 1 + Bb * C).eval (ea x).length := fun x j hj ↦ by
    rw [hinv x j]
    have hjB : j ≤ Bb.eval (ea x).length :=
      hj.trans (by simpa [length_unaryUnit] using hBb x)
    have hle := length_prodBitsRec_le (fun i ↦ f (x, i)) j (C.eval (ea x).length) fun i hi ↦ by
      have hbf := hBf (x, i)
      simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hiB : i ≤ Bb.eval (ea x).length := (by omega : i ≤ j).trans hjB
      exact hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
    exact hle.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hjB) 1)
  exact (hbound.iterate_unary (pconst [true]) (step := step)
    ((psnd.prodMk (pfst.comp hf)).comp computableInPolyTime_mulBits)
    (Polynomial.C 1 + Bb * C) hlen).of_eq fun x ↦ hinv x (bound x)

/-- Recursive binary sum over `0, ..., k - 1`. -/
def sumBitsRec (f : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => addBits (sumBitsRec f k) (f k)

lemma evalBits_sumBitsRec (f : ℕ → List Bool) (k : ℕ) :
    evalBits (sumBitsRec f k) = ∑ j ∈ Finset.range k, evalBits (f j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumBitsRec, evalBits_addBits, ih, Finset.sum_range_succ]

lemma length_sumBitsRec_le (f : ℕ → List Bool) (k M : ℕ)
    (hM : ∀ j < k, (f j).length ≤ M) : (sumBitsRec f k).length ≤ k * (M + 1) := by
  induction k with
  | zero => simp [sumBitsRec]
  | succ k ih =>
    rw [sumBitsRec, length_addBits]
    have h1 := ih fun j hj ↦ hM j (by omega)
    have h2 := hM k (Nat.lt_succ_self k)
    have hm : max (sumBitsRec f k).length (f k).length ≤ k * (M + 1) + M := by
      apply max_le
      · omega
      · exact h2.trans (Nat.le_add_left _ _)
    rw [Nat.succ_mul]; omega

/-- Bounded binary sum `sumBitsRec (fun j ↦ f (x, j)) (bound x)` is poly-time computable. -/
theorem sumBits_poly {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ sumBitsRec (fun j ↦ f (x, j)) (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦ addBits q.2 (f q.1)
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k = sumBitsRec (fun j ↦ f (x, j)) k :=
    fun x k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; rfl
      | succ k ih => rw [iterUnary_succ, ih]; rfl
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x → (iterUnary step (fun _ ↦ []) x j).length ≤
      (Bb * (C + Polynomial.C 1)).eval (ea x).length := fun x j hj ↦ by
    rw [hinv x j]
    have hjB : j ≤ Bb.eval (ea x).length :=
      hj.trans (by simpa [length_unaryUnit] using hBb x)
    have hle := length_sumBitsRec_le (fun i ↦ f (x, i)) j (C.eval (ea x).length) fun i hi ↦ by
      have hbf := hBf (x, i)
      simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hiB : i ≤ Bb.eval (ea x).length := (by omega : i ≤ j).trans hjB
      exact hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact hle.trans (Nat.mul_le_mul_right _ hjB)
  exact (hbound.iterate_unary (pconst []) (step := step)
    ((psnd.prodMk (pfst.comp hf)).comp computableInPolyTime_addBits)
    (Bb * (C + Polynomial.C 1)) hlen).of_eq fun x ↦ hinv x (bound x)

/-- Number of delimiter pairs `[false, false]` before pair index `p` in a 2-bit-delimited list. -/
def binTokIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Extracts the binary bit-list of the `k`-th token in a 2-bit-delimited `List Bool`. -/
def nthBinTokenBits (L : List Bool) (k : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (binTokIdx L p = k) then [L.getD (2 * p + 1) false] else []

/-- Number of tokens in a 2-bit-delimited `List Bool`. -/
def binTokenCount (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun q ↦ !(L.getD (2 * q) false)).length

private lemma enc_len_props_loc (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => rw [encodeBinaryNatList_nil]; decide
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons_loc (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma list_range_add_loc (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma binTokIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, binTokIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, binTokIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      binTokIdx (encodeBinaryNatList ds) q + 1) := by
  let m := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  have h1 : ∀ p ≤ m, binTokIdx L p = 0 := fun p hp ↦ by
    rw [binTokIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    have hqm : q < m := lt_of_lt_of_le (List.mem_range.mp hq) hp
    have hget := ((getD_enc_cons_loc d ds q).1 hqm).1
    change ¬ (!L.getD (2 * q) false = true)
    dsimp only [L]; rw [hget]; decide
  refine ⟨h1, fun q ↦ ?_⟩
  rw [binTokIdx, list_range_add_loc (m + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have hpre : ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 :=
    h1 m le_rfl
  have hmid : ([m].filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, L, m, (getD_enc_cons_loc d ds 0).2.1,
      Bool.not_false]
    rfl
  have hpost : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
      binTokIdx (encodeBinaryNatList ds) q := by
    rw [binTokIdx, List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun r _ ↦ by
      simp only [Function.comp_def, L, m, (getD_enc_cons_loc d ds r).2.2.2.1]
  rw [hpre, hmid, hpost, zero_add, add_comm]

lemma nthBinTokenBits_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    nthBinTokenBits (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
  induction ds generalizing k with
  | nil => simp [nthBinTokenBits]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let B := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds)
    let f (p : ℕ) : List Bool :=
      if L.getD (2 * p) false && decide (binTokIdx L p = k) then [L.getD (2 * p + 1) false] else []
    have hsplit : nthBinTokenBits L k = (List.range m).flatMap f ++ f m ++
        ((List.range B).map (m + 1 + ·)).flatMap f := by
      change (List.range (L.length / 2)).flatMap f = _
      rw [(enc_len_props_loc ds).2 d, list_range_add_loc (m + 1) B, List.range_succ,
        List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hmid : f m = [] := by
      have hm0 := (getD_enc_cons_loc d ds 0).2.1
      simp only [f, L, m]; rw [hm0]; simp
    cases k with
    | zero =>
      have hpre : (List.range m).flatMap f = encodeBinaryNat d := by
        have hrb : encodeBinaryNat d =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have hfl : ∀ l : List Bool, (l.flatMap fun b ↦ [b]) = l := fun l ↦ by
          induction l with | nil => rfl | cons b bs ihb => simp [ihb]
        have hcongr : (List.range m).flatMap f =
            (List.range m).flatMap fun p ↦ [(encodeBinaryNat d).getD p false] := by
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpm : p < m := List.mem_range.mp hp
          have hg1 := ((getD_enc_cons_loc d ds p).1 hpm).1
          have hg2 := ((getD_enc_cons_loc d ds p).1 hpm).2
          have hb := (binTokIdx_cons d ds).1 p (by omega)
          simp only [f, L]; rw [hg1, hg2, hb]; rfl
        rw [hcongr]
        calc (List.range m).flatMap (fun p ↦ [(encodeBinaryNat d).getD p false])
            = ((List.range m).map (fun p ↦ (encodeBinaryNat d).getD p false)).flatMap
                (fun b ↦ [b]) := by rw [List.flatMap_map]
          _ = encodeBinaryNat d := by rw [← hrb, hfl]
      have hpost0 : ((List.range B).map (m + 1 + ·)).flatMap f = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _
        have hb := (binTokIdx_cons d ds).2 q
        simp only [f, L, m]; rw [hb]; simp
      rw [hsplit, hpre, hmid, hpost0]
      simp
    | succ k' =>
      have hpre : (List.range m).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        have hpm : p < m := List.mem_range.mp hp
        have hb := (binTokIdx_cons d ds).1 p (by omega)
        simp only [f, L]; rw [hb]; simp
      have hpostS : ((List.range B).map (m + 1 + ·)).flatMap f =
          nthBinTokenBits (encodeBinaryNatList ds) k' := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun q _ ↦ ?_
        have hg1 := (getD_enc_cons_loc d ds q).2.2.2.1
        have hg2 := (getD_enc_cons_loc d ds q).2.2.2.2
        have hb := (binTokIdx_cons d ds).2 q
        simp only [f, L, m]
        rw [hg1, hg2, hb]
        simp only [decide_eq_decide.mpr (Nat.add_right_cancel_iff)]
      rw [hsplit, hpre, hmid, hpostS, List.nil_append, List.nil_append, ih k']
      rfl

lemma binTokenCount_encodeBinaryNatList (ds : List ℕ) :
    binTokenCount (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [binTokenCount]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hget := ((getD_enc_cons_loc d ds p).1 (List.mem_range.mp hp)).1
      change ¬ (f p = true)
      dsimp only [f]; rw [hget]; decide
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons_loc d ds 0).2.1,
        Bool.not_false]
      rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      refine List.filter_congr fun q _ ↦ ?_
      simp only [Function.comp_apply, f]
      rw [(getD_enc_cons_loc d ds q).2.2.2.1]
    change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
    rw [(enc_len_props_loc ds).2 d, list_range_add_loc (m + 1), List.range_succ,
      List.filter_append, List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]; omega

theorem computableInPolyTime_nthBinTokenBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p ↦ nthBinTokenBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length id)) (pconst 2)
  have hIdx : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ binTokIdx q.1.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp (pfst.comp pfst)) (pmul (pconst 2) psnd)).not
  have hL1 : ComputableInPolyTime enc1 id (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hp1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2) := psnd
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hcond := (pgetD hL1 (pmul (pconst 2) hp1)).and (peq hIdx hk1)
  have hbit := plist _ (pgetD hL1 (padd (pmul (pconst 2) hp1) (pconst 1)))
  exact hB.build_flatMap_bool (ComputableInPolyTime.ite hcond hbit (pconst []))

theorem computableInPolyTime_binTokenCount :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit binTokenCount :=
  (pdiv (computableInPolyTime_length id) (pconst 2)).count_lt
    (pgetD pfst (pmul (pconst 2) psnd)).not

lemma length_nthBinTokenBits_le (L : List Bool) (k : ℕ) :
    (nthBinTokenBits L k).length ≤ L.length := by
  have hsub : ∀ n (f : ℕ → List Bool), (∀ p, (f p).length ≤ 1) →
      ((List.range n).flatMap f).length ≤ n := fun n f hf ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]
      have := hf n; omega
  have h1 := hsub (L.length / 2) (fun p ↦
    if L.getD (2 * p) false && decide (binTokIdx L p = k) then [L.getD (2 * p + 1) false] else [])
    fun p ↦ by split_ifs <;> simp
  exact h1.trans (Nat.div_le_self _ 2)

lemma encodeBinaryNat_append_two_mul {a : ℕ} (ha : 1 ≤ a) :
    encodeBinaryNat (2 * a) = false :: encodeBinaryNat a := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def, Nat.bit0_bits a (by omega)]

end Papers.arxiv_2308_07396
