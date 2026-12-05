module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2303_04565.ComplexityEncoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_04565.ComplexityScanners

/-!
# Polynomial-Time Fixed-Width LSB-First Binary Arithmetic

This module constructs polynomial-time multi-stack Turing machine (`FinTM2` via
`ComputableInPolyTime`) routines for fixed-width LSB-first binary addition (`binAdd`),
subtraction (`binSub`), comparison (`binLe`, `binEq`), and minimum (`binMin`) on `List Bool`,
used by the polynomial-time witness verifier for $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$.

## Main declarations

- `Papers.«arxiv-2303.04565».bitsToNat`, `Papers.«arxiv-2303.04565».natToBits`: conversion between
  LSB-first bit-lists and natural numbers.
- `Papers.«arxiv-2303.04565».binAdd`, `Papers.«arxiv-2303.04565».binSub`,
  `Papers.«arxiv-2303.04565».binLe`, `Papers.«arxiv-2303.04565».binEq`,
  `Papers.«arxiv-2303.04565».binMin`: fixed-width binary arithmetic operations and their
  `ComputableInPolyTime` theorems.

## Source correspondence

Supporting arithmetic primitives for the $\mathrm{NP}$ witness verifier in Theorem 5
(`\label{theorem:npcompleteness}`, `main.tex` lines 486–492).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

section BoolHelpers
variable {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}

omit [Finite αΓ] in
lemma pite {f g : α → β} {b : α → Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if b x then f x else g x) :=
  (ComputableInPolyTime.ite hb hf hg).of_eq fun x ↦ by cases b x <;> rfl

lemma pand {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (pite hf hg (pconst false)).of_eq fun x ↦ by cases f x <;> rfl

lemma por {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (pite hf (pconst true) hg).of_eq fun x ↦ by cases f x <;> rfl

lemma pnot {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) :=
  (pite hf (pconst false) (pconst true)).of_eq fun x ↦ by cases f x <;> rfl

lemma pbeq {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) :=
  (pite hf hg (pnot hg)).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

end BoolHelpers

/-! ### Section 1: Fixed-Width LSB-First Binary Arithmetic (`B` bits) -/

/-- Decode an LSB-first bit-string as a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Encode `n : ℕ` as a `B`-bit LSB-first bit-string (modulo `2 ^ B`). -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | B + 1, n => decide (n % 2 = 1) :: natToBits B (n / 2)

lemma length_natToBits (B n : ℕ) : (natToBits B n).length = B := by
  induction B generalizing n with
  | zero => rfl
  | succ B ih => simp [natToBits, ih]

lemma bitsToNat_lt_two_pow : ∀ xs : List Bool, bitsToNat xs < 2 ^ xs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt_two_pow bs
      simp only [bitsToNat, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

lemma bitsToNat_append : ∀ (xs ys : List Bool),
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys
  | [], ys => by simp [bitsToNat]
  | b :: xs, ys => by
      rw [List.cons_append, bitsToNat, bitsToNat_append xs ys, List.length_cons, pow_succ']
      cases b <;> simp [bitsToNat] <;> ring

lemma bitsToNat_natToBits (B n : ℕ) : bitsToNat (natToBits B n) = n % 2 ^ B := by
  induction B generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ B ih =>
      simp only [natToBits, bitsToNat, ih, pow_succ']
      have hlt : (n / 2) % 2 ^ B < 2 ^ B := Nat.mod_lt _ (by positivity)
      have hdivB := Nat.div_add_mod (n / 2) (2 ^ B)
      have hdiv2 := Nat.div_add_mod n 2
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hd : decide (n % 2 = 1) = false := by simp [h0]
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hn : n = 2 * (n / 2) := by omega
        conv_rhs => rw [hn]
        rw [Nat.mul_mod_mul_left]
      · have hd : decide (n % 2 = 1) = true := by simp [h1]
        rw [hd]; simp only [↓reduceIte]
        have hn : n = (2 * 2 ^ B) * (n / 2 / 2 ^ B) + (1 + 2 * ((n / 2) % 2 ^ B)) := by
          linarith [hdivB, hdiv2]
        conv_rhs => rw [hn]
        rw [Nat.mul_add_mod_self_left]
        exact (Nat.mod_eq_of_lt (by omega)).symm

lemma natToBits_zero (B : ℕ) : natToBits B 0 = List.replicate B false := by
  induction B with
  | zero => rfl
  | succ B ih => simp [natToBits, List.replicate_succ, ih]

lemma computableInPolyTime_natToBits_zero :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun B ↦ natToBits B 0) :=
  ((computableInPolyTime_id unaryUnit).prodMk (pconst false)).comp
    computableInPolyTime_list_replicate |>.of_eq fun B ↦ (natToBits_zero B).symm

lemma natToBits_one (B : ℕ) :
    natToBits (B + 1) 1 = true :: List.replicate B false := by
  simp [natToBits, natToBits_zero]

lemma natToBits_two_pow (e : ℕ) :
    natToBits (e + 2) (2 ^ e) = List.replicate e false ++ [true, false] := by
  induction e with
  | zero => decide
  | succ e ih =>
      have hmod : 2 ^ (e + 1) % 2 = 0 := by simp [pow_succ']
      have hdiv : 2 ^ (e + 1) / 2 = 2 ^ e := by simp [pow_succ']
      rw [natToBits, hmod, hdiv, ih, List.replicate_succ]; simp

private def bitPrefix (z : List Bool) (j : ℕ) : List Bool :=
  (List.range j).map fun i ↦ z.getD i false

private lemma bitPrefix_length (z : List Bool) (j : ℕ) : (bitPrefix z j).length = j := by
  simp [bitPrefix]

private lemma bitPrefix_succ (z : List Bool) (j : ℕ) :
    bitPrefix z (j + 1) = bitPrefix z j ++ [z.getD j false] := by
  simp [bitPrefix, List.range_succ]

private lemma bitPrefix_full {B : ℕ} (z : List Bool) (hz : z.length = B) :
    bitPrefix z B = z := by
  refine List.ext_getElem (by simp [bitPrefix, hz]) fun i hi _ ↦ ?_
  simp only [bitPrefix, List.length_map, List.length_range] at hi
  simp [bitPrefix, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < z.length)]

/-- Single step of ripple-carry binary addition on LSB-first bit-strings. -/
def binAddStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let s := q.2
  let c := s.headD false
  let a := q.1.1.1.getD q.1.2 false
  let b := q.1.1.2.getD q.1.2 false
  let sum := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
  decide (2 ≤ sum) :: (s.tail ++ [decide (sum % 2 = 1)])

lemma binAddStep_def (q : ((List Bool × List Bool) × ℕ) × List Bool) :
    binAddStep q =
      let s := q.2
      let c := s.headD false
      let a := q.1.1.1.getD q.1.2 false
      let b := q.1.1.2.getD q.1.2 false
      let sum := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
      decide (2 ≤ sum) :: (s.tail ++ [decide (sum % 2 = 1)]) := rfl

/-- Ripple-carry addition of two equal-width LSB-first bit-strings. -/
def binAdd (x y : List Bool) : List Bool :=
  (iterUnary binAddStep (fun _ ↦ [false]) (x, y) x.length).tail

lemma binAdd_def (x y : List Bool) :
    binAdd x y = (iterUnary binAddStep (fun _ ↦ [false]) (x, y) x.length).tail := rfl

lemma length_binAdd (x y : List Bool) : (binAdd x y).length = x.length := by
  dsimp only [binAdd]
  have h1 : ∀ k : ℕ, (iterUnary binAddStep (fun _ ↦ [false]) (x, y) k).length = k + 1 := by
    intro k; induction k with
    | zero => simp [iterUnary_zero]
    | succ k ihk =>
      rw [iterUnary_succ]; dsimp only [binAddStep]
      simp [List.length_tail, ihk]
  simp [List.length_tail, h1]

lemma binAdd_spec {B : ℕ} (x y : List Bool) (hx : x.length = B) (hy : y.length = B) :
    (binAdd x y).length = B ∧
      bitsToNat (binAdd x y) + (if 2 ^ B ≤ bitsToNat x + bitsToNat y then 2 ^ B else 0) =
        bitsToNat x + bitsToNat y := by
  have hinv : ∀ j ≤ B, ∃ (c : Bool) (acc : List Bool),
      iterUnary binAddStep (fun _ ↦ [false]) (x, y) j = c :: acc ∧
      acc.length = j ∧
      bitsToNat acc + (if c then 2 ^ j else 0) =
        bitsToNat (bitPrefix x j) + bitsToNat (bitPrefix y j) := by
    intro j; induction j with
    | zero => intro _; exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp [bitPrefix, bitsToNat]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, acc, hst, hlen, hval⟩ := ih (by omega)
      rw [iterUnary_succ, hst]; dsimp only [binAddStep]
      simp only [List.headD_cons, List.tail_cons]
      refine ⟨decide (2 ≤ (if x.getD j false then 1 else 0) +
          (if y.getD j false then 1 else 0) + (if c then 1 else 0)),
        acc ++ [decide (((if x.getD j false then 1 else 0) +
          (if y.getD j false then 1 else 0) + (if c then 1 else 0)) % 2 = 1)],
        rfl, by simp [hlen], ?_⟩
      rw [bitsToNat_append, hlen, bitPrefix_succ x j, bitPrefix_succ y j, bitsToNat_append,
        bitsToNat_append, bitPrefix_length, bitPrefix_length]
      simp only [bitsToNat, Nat.mul_zero, Nat.add_zero]
      cases x.getD j false <;> cases y.getD j false <;> cases c <;>
        simp [pow_succ'] at hval ⊢ <;> omega
  obtain ⟨c, acc, hst, hlen, hval⟩ := hinv B le_rfl
  dsimp only [binAdd]; rw [hx, hst, List.tail_cons]
  rw [bitPrefix_full x hx, bitPrefix_full y hy] at hval
  refine ⟨hlen, ?_⟩
  have hlt1 := bitsToNat_lt_two_pow acc; rw [hlen] at hlt1
  by_cases hov : 2 ^ B ≤ bitsToNat x + bitsToNat y <;> cases hc : c <;>
    simp [hov, hc] at hval ⊢ <;> omega

private abbrev BinStepArg := ((List Bool × List Bool) × ℕ) × List Bool

private abbrev encBinPair :=
  encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)

private abbrev encBinStep :=
  encodeProdList (encodeProdList encBinPair unaryUnit) (id : List Bool → List Bool)

private lemma poly_binStep_a :
    ComputableInPolyTime encBinStep encodeBool (fun q : BinStepArg ↦ q.1.1.1.getD q.1.2 false) :=
  pgetD (pfst.comp (pfst.comp pfst)) (pfst.comp psnd)

private lemma poly_binStep_b :
    ComputableInPolyTime encBinStep encodeBool (fun q : BinStepArg ↦ q.1.1.2.getD q.1.2 false) :=
  pgetD (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)

private lemma poly_binStep_bit (f : BinStepArg → Bool)
    (hf : ComputableInPolyTime encBinStep encodeBool f) :
    ComputableInPolyTime encBinStep unaryUnit (fun q ↦ if f q then 1 else 0) :=
  pite hf (pconst 1) (pconst 0)

lemma computableInPolyTime_binAdd :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binAdd p.1 p.2) := by
  have hc : ComputableInPolyTime encBinStep encodeBool (fun q : BinStepArg ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hsum : ComputableInPolyTime encBinStep unaryUnit
      (fun q ↦ (if q.1.1.1.getD q.1.2 false then 1 else 0) +
        (if q.1.1.2.getD q.1.2 false then 1 else 0) + (if q.2.headD false then 1 else 0)) :=
    padd (padd (poly_binStep_bit _ poly_binStep_a) (poly_binStep_bit _ poly_binStep_b))
      (poly_binStep_bit _ hc)
  have hmod : ComputableInPolyTime encBinStep unaryUnit
      (fun q ↦ ((if q.1.1.1.getD q.1.2 false then 1 else 0) +
        (if q.1.1.2.getD q.1.2 false then 1 else 0) + (if q.2.headD false then 1 else 0)) % 2) :=
    (hsum.prodMk (pconst 2)).comp computableInPolyTime_mod_unary
  have htail : ComputableInPolyTime encBinStep (id : List Bool → List Bool)
      (fun q : BinStepArg ↦ q.2.tail) :=
    psnd.comp computableInPolyTime_list_tail
  have hstep : ComputableInPolyTime encBinStep (id : List Bool → List Bool) binAddStep :=
    pcons (ple (pconst 2) hsum)
      (papp htail (pcons (peq hmod (pconst 1)) (pconst [])))
  have hlenBound : ∀ (p : List Bool × List Bool) (j : ℕ), j ≤ p.1.length →
      (iterUnary binAddStep (fun _ ↦ [false]) p j).length ≤
        (Polynomial.C 1 * Polynomial.X + Polynomial.C 1).eval (encBinPair p).length := by
    intro p j hj
    have h1 : (iterUnary binAddStep (fun _ ↦ [false]) p j).length = j + 1 := by
      induction j with
      | zero => simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [binAddStep]
        simp [List.length_tail, ih (by omega)]
    have hp1 : p.1.length ≤ (encBinPair p).length := by
      dsimp only [encBinPair]; simp only [length_encodeProdList, id_eq]; omega
    rw [h1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ((plen pfst).iterate_unary (pconst [false]) hstep _ hlenBound).comp
    computableInPolyTime_list_tail

/-- Single step of borrow-chain binary subtraction on LSB-first bit-strings. -/
def binSubStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let s := q.2
  let b0 := s.headD false
  let a := q.1.1.1.getD q.1.2 false
  let b := q.1.1.2.getD q.1.2 false
  let ai := if a then 1 else 0
  let bi := (if b then 1 else 0) + (if b0 then 1 else 0)
  decide (ai < bi) :: (s.tail ++ [decide ((ai + 2 - bi) % 2 = 1)])

lemma binSubStep_def (q : ((List Bool × List Bool) × ℕ) × List Bool) :
    binSubStep q =
      let s := q.2
      let b0 := s.headD false
      let a := q.1.1.1.getD q.1.2 false
      let b := q.1.1.2.getD q.1.2 false
      let ai := if a then 1 else 0
      let bi := (if b then 1 else 0) + (if b0 then 1 else 0)
      decide (ai < bi) :: (s.tail ++ [decide ((ai + 2 - bi) % 2 = 1)]) := rfl

/-- Borrow-chain subtraction of two equal-width LSB-first bit-strings. -/
def binSub (x y : List Bool) : List Bool :=
  (iterUnary binSubStep (fun _ ↦ [false]) (x, y) x.length).tail

lemma binSub_def (x y : List Bool) :
    binSub x y = (iterUnary binSubStep (fun _ ↦ [false]) (x, y) x.length).tail := rfl

lemma length_binSub (x y : List Bool) : (binSub x y).length = x.length := by
  dsimp only [binSub]
  have h1 : ∀ k : ℕ, (iterUnary binSubStep (fun _ ↦ [false]) (x, y) k).length = k + 1 := by
    intro k; induction k with
    | zero => simp [iterUnary_zero]
    | succ k ihk =>
      rw [iterUnary_succ]; dsimp only [binSubStep]
      simp [List.length_tail, ihk]
  simp [List.length_tail, h1]

lemma binSub_spec {B : ℕ} (x y : List Bool) (hx : x.length = B) (hy : y.length = B)
    (hle : bitsToNat y ≤ bitsToNat x) :
    (binSub x y).length = B ∧ bitsToNat (binSub x y) = bitsToNat x - bitsToNat y := by
  have hinv : ∀ j ≤ B, ∃ (b0 : Bool) (acc : List Bool),
      iterUnary binSubStep (fun _ ↦ [false]) (x, y) j = b0 :: acc ∧
      acc.length = j ∧
      bitsToNat acc + bitsToNat (bitPrefix y j) =
        bitsToNat (bitPrefix x j) + (if b0 then 2 ^ j else 0) := by
    intro j; induction j with
    | zero => intro _; exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp [bitPrefix, bitsToNat]⟩
    | succ j ih =>
      intro hj
      obtain ⟨b0, acc, hst, hlen, hval⟩ := ih (by omega)
      rw [iterUnary_succ, hst]; dsimp only [binSubStep]
      simp only [List.headD_cons, List.tail_cons]
      refine ⟨decide ((if x.getD j false then 1 else 0) <
          (if y.getD j false then 1 else 0) + (if b0 then 1 else 0)),
        acc ++ [decide (((if x.getD j false then 1 else 0) + 2 -
          ((if y.getD j false then 1 else 0) + (if b0 then 1 else 0))) % 2 = 1)],
        rfl, by simp [hlen], ?_⟩
      rw [bitsToNat_append, hlen, bitPrefix_succ x j, bitPrefix_succ y j, bitsToNat_append,
        bitsToNat_append, bitPrefix_length, bitPrefix_length]
      simp only [bitsToNat, Nat.mul_zero, Nat.add_zero]
      cases x.getD j false <;> cases y.getD j false <;> cases b0 <;>
        simp [pow_succ'] at hval ⊢ <;> omega
  obtain ⟨b0, acc, hst, hlen, hval⟩ := hinv B le_rfl
  dsimp only [binSub]; rw [hx, hst, List.tail_cons]
  rw [bitPrefix_full x hx, bitPrefix_full y hy] at hval
  refine ⟨hlen, ?_⟩
  have hltAcc := bitsToNat_lt_two_pow acc; rw [hlen] at hltAcc
  cases hb0 : b0
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hval
    exact Nat.eq_sub_of_add_eq hval
  · simp only [hb0, ↓reduceIte] at hval
    omega

lemma computableInPolyTime_binSub :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binSub p.1 p.2) := by
  have hb0 : ComputableInPolyTime encBinStep encodeBool (fun q : BinStepArg ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hai := poly_binStep_bit _ poly_binStep_a
  have hbi := padd (poly_binStep_bit _ poly_binStep_b) (poly_binStep_bit _ hb0)
  have hmod : ComputableInPolyTime encBinStep unaryUnit
      (fun q ↦ (((if q.1.1.1.getD q.1.2 false then 1 else 0) + 2) -
        ((if q.1.1.2.getD q.1.2 false then 1 else 0) + (if q.2.headD false then 1 else 0))) % 2) :=
    ((psub (padd hai (pconst 2)) hbi).prodMk (pconst 2)).comp computableInPolyTime_mod_unary
  have htail : ComputableInPolyTime encBinStep (id : List Bool → List Bool)
      (fun q : BinStepArg ↦ q.2.tail) :=
    psnd.comp computableInPolyTime_list_tail
  have hstep : ComputableInPolyTime encBinStep (id : List Bool → List Bool) binSubStep :=
    pcons (plt hai hbi) (papp htail (pcons (peq hmod (pconst 1)) (pconst [])))
  have hlenBound : ∀ (p : List Bool × List Bool) (j : ℕ), j ≤ p.1.length →
      (iterUnary binSubStep (fun _ ↦ [false]) p j).length ≤
        (Polynomial.C 1 * Polynomial.X + Polynomial.C 1).eval (encBinPair p).length := by
    intro p j hj
    have h1 : (iterUnary binSubStep (fun _ ↦ [false]) p j).length = j + 1 := by
      induction j with
      | zero => simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [binSubStep]
        simp [List.length_tail, ih (by omega)]
    have hp1 : p.1.length ≤ (encBinPair p).length := by
      dsimp only [encBinPair]; simp only [length_encodeProdList, id_eq]; omega
    rw [h1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ((plen pfst).iterate_unary (pconst [false]) hstep _ hlenBound).comp
    computableInPolyTime_list_tail

/-- Single step of LSB-first lexicographic comparison on equal-width bit-strings. -/
def binLeStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let acc := q.2.headD true
  let a := q.1.1.1.getD q.1.2 false
  let b := q.1.1.2.getD q.1.2 false
  [if a == b then acc else b]

/-- Less-than-or-equal comparison on equal-width LSB-first bit-strings. -/
def binLe (x y : List Bool) : Bool :=
  (iterUnary binLeStep (fun _ ↦ [true]) (x, y) x.length).headD true

lemma binLe_spec {B : ℕ} (x y : List Bool) (hx : x.length = B) (hy : y.length = B) :
    binLe x y = decide (bitsToNat x ≤ bitsToNat y) := by
  have hinv : ∀ j ≤ B, iterUnary binLeStep (fun _ ↦ [true]) (x, y) j =
      [decide (bitsToNat (bitPrefix x j) ≤ bitsToNat (bitPrefix y j))] := by
    intro j; induction j with
    | zero => intro _; simp [bitPrefix, bitsToNat]
    | succ j ih =>
      intro hj
      rw [iterUnary_succ, ih (by omega)]; dsimp only [binLeStep]
      simp only [List.headD_cons]
      rw [bitPrefix_succ x j, bitPrefix_succ y j, bitsToNat_append, bitsToNat_append,
        bitPrefix_length, bitPrefix_length]
      have hlt1 := bitsToNat_lt_two_pow (bitPrefix x j); rw [bitPrefix_length] at hlt1
      have hlt2 := bitsToNat_lt_two_pow (bitPrefix y j); rw [bitPrefix_length] at hlt2
      simp only [bitsToNat, Nat.mul_zero, Nat.add_zero]
      cases x.getD j false <;> cases y.getD j false <;> simp <;> omega
  dsimp only [binLe]; rw [hx, hinv B le_rfl, bitPrefix_full x hx, bitPrefix_full y hy]; rfl

lemma computableInPolyTime_binLe :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ binLe p.1 p.2) := by
  have hacc : ComputableInPolyTime encBinStep encodeBool (fun q : BinStepArg ↦ q.2.headD true) :=
    (pite (peq (plen psnd) (pconst 0)) (pconst true)
      (psnd.comp computableInPolyTime_list_headD)).of_eq fun q ↦ by
      cases hq2 : q.2 <;> simp [hq2]
  have hstep : ComputableInPolyTime encBinStep (id : List Bool → List Bool) binLeStep :=
    pcons (pite (pbeq poly_binStep_a poly_binStep_b) hacc poly_binStep_b) (pconst [])
  have hlenBound : ∀ (p : List Bool × List Bool) (j : ℕ), j ≤ p.1.length →
      (iterUnary binLeStep (fun _ ↦ [true]) p j).length ≤
        (Polynomial.C 1).eval (encBinPair p).length := by
    intro p j _; cases j <;> simp [binLeStep]
  refine (((plen pfst).iterate_unary (pconst [true]) hstep _ hlenBound).comp
    computableInPolyTime_list_headD).of_eq fun p ↦ ?_
  have h1 : ∀ k : ℕ, ∃ b : Bool, iterUnary binLeStep (fun _ ↦ [true]) p k = [b] := by
    intro k; induction k with
    | zero => exact ⟨true, iterUnary_zero _ _ _⟩
    | succ k ihk =>
      obtain ⟨b, hb⟩ := ihk
      rw [iterUnary_succ, hb]; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := h1 p.1.length
  dsimp only [Function.comp_apply, binLe]; rw [hb]; rfl

/-- Equality test on equal-width LSB-first bit-strings. -/
def binEq (x y : List Bool) : Bool := binLe x y && binLe y x

lemma binEq_def (x y : List Bool) : binEq x y = (binLe x y && binLe y x) := rfl

lemma binEq_spec {B : ℕ} (x y : List Bool) (hx : x.length = B) (hy : y.length = B) :
    binEq x y = decide (bitsToNat x = bitsToNat y) := by
  dsimp only [binEq]; rw [binLe_spec x y hx hy, binLe_spec y x hy hx]
  cases le_total (bitsToNat x) (bitsToNat y) with
  | inl h1 => by_cases h2 : bitsToNat y ≤ bitsToNat x <;> simp [h1, h2] <;> omega
  | inr h1 => by_cases h2 : bitsToNat x ≤ bitsToNat y <;> simp [h1, h2] <;> omega

/-- Minimum of two equal-width LSB-first bit-strings. -/
def binMin (x y : List Bool) : List Bool := if binLe x y then x else y

lemma binMin_def (x y : List Bool) : binMin x y = if binLe x y then x else y := rfl

lemma binMin_spec {B : ℕ} (x y : List Bool) (hx : x.length = B) (hy : y.length = B) :
    (binMin x y).length = B ∧ bitsToNat (binMin x y) = min (bitsToNat x) (bitsToNat y) := by
  dsimp only [binMin]; rw [binLe_spec x y hx hy]
  by_cases h : bitsToNat x ≤ bitsToNat y
  · simp [h, hx]
  · simp [h, hy, min_eq_right (Nat.le_of_not_le h)]

end Papers.arxiv_2303_04565
