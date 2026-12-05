module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import PaperLib.Optimization.Scheduling.StepEncoding
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-List Encodings and Polynomial-Time Rational Fraction Arithmetic

Provides canonical LSB-first binary encodings (`natBits`, `sgnBits`), delimited token-list
encodings (`encodeListBits`, `extractTok`), linear-time 2-bit pair stream codecs (`symToRevPair`,
`revPairDecode`, `encTokPair`), and exact polynomial-time rational fraction arithmetic (`packFrac`,
`fracZero`, `fracOfRat`, `fracNeg`, `fracAbs`, `fracMul`, `fracAdd`, `fracLe`, `fracIterAdd`,
`tokFrac`, `dotCol`, `ValidFrac`) over `Computability.ComputableInPolyTime` for Section 3 of
`arXiv:2305.09901v1` under standard Lean axioms.

## Main declarations

- `natBits`, `binVal_natBits`, `natBits_injective`.
- `sgnBits`, `sgnBits_injective`, `headD_sgnBits`.
- `encodeListBits`, `encodeListBits_injective`, `extractTok`, `extractTok_encodeListBits`,
  `length_extractTok_le`, `computableInPolyTime_extractTok`.
- `symToRevPair`, `revPairDecode`, `revPairDecode_flatMap_reverse`,
  `computableInPolyTime_revPairDecode`, `encTokPair`, `flatMap_encTokPair_eq`,
  `computableInPolyTime_encTokPair`.
- `packFrac`, `fracZero`, `fracOfRat`, `fracNeg`, `fracAbs`, `fracMul`, `fracAdd`, `fracLe`,
  `fracBound`, `fracIterAdd`, `tokFrac`, `dotCol`, `ValidFrac` and their soundness, bound, and
  polynomial-time computability theorems.

## Source correspondence

- `problem_formulation.tex` (Section 3, `arXiv:2305.09901v1`):
  polynomial-time arithmetic and token encoding supporting Theorem 1 and Corollary 1.
-/

@[expose] public section

namespace Papers.arxiv_2305_09901

open Computability Turing

/-! ### Section 1: Binary Natural, Integer, and Delimited Token-List Encodings -/

/-- Canonical LSB-first binary bit-list encoding of a natural number `n : ℕ`. -/
def natBits (n : ℕ) : List Bool := (Nat.digits 2 n).map (fun d ↦ decide (d = 1))

lemma natBits_def (n : ℕ) :
    natBits n = (Nat.digits 2 n).map (fun d ↦ decide (d = 1)) := rfl

@[simp, grind =] theorem natBits_zero : natBits 0 = [] := by decide
@[simp, grind =] theorem natBits_one : natBits 1 = [true] := by decide
@[simp, grind =] theorem natBits_two : natBits 2 = [false, true] := by decide

private lemma binVal_map_decide_of_lt_two (ds : List ℕ) (h : ∀ d ∈ ds, d < 2) :
    Scheduling.binVal (ds.map fun d ↦ decide (d = 1)) = Nat.ofDigits 2 ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 2 := h d List.mem_cons_self
    rw [List.map_cons, Scheduling.binVal_cons,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem d hx)), Nat.ofDigits_cons]
    interval_cases d <;> rfl

/-- Evaluating `Scheduling.binVal` on `natBits n` recovers `n`. -/
@[simp, grind =]
theorem binVal_natBits (n : ℕ) : Scheduling.binVal (natBits n) = n := by
  rw [natBits, binVal_map_decide_of_lt_two _ fun _ hd ↦ Nat.digits_lt_base (by decide) hd,
    Nat.ofDigits_digits]

/-- `natBits` is injective on `ℕ`. -/
theorem natBits_injective : Function.Injective natBits := fun m n h ↦ by
  simpa only [binVal_natBits] using congrArg Scheduling.binVal h

/-- Sign-and-magnitude LSB-first binary encoding of `z : ℤ`. -/
def sgnBits : ℤ → List Bool
  | Int.ofNat n => false :: natBits n
  | Int.negSucc n => true :: natBits (n + 1)

lemma sgnBits_def (z : ℤ) :
    sgnBits z = match z with
      | Int.ofNat n => false :: natBits n
      | Int.negSucc n => true :: natBits (n + 1) := by
  cases z <;> rfl

@[simp, grind =]
theorem sgnBits_ofNat (n : ℕ) : sgnBits (Int.ofNat n) = false :: natBits n := rfl

@[simp, grind =]
theorem sgnBits_natCast (n : ℕ) : sgnBits (n : ℤ) = false :: natBits n := rfl

@[simp, grind =]
theorem sgnBits_negSucc (n : ℕ) : sgnBits (Int.negSucc n) = true :: natBits (n + 1) := rfl

@[simp, grind =] theorem sgnBits_zero : sgnBits 0 = [false] := by decide
@[simp, grind =] theorem sgnBits_one : sgnBits 1 = [false, true] := by decide

private def sgnListVal (s : List Bool) : ℤ :=
  if s.headD false then -(Scheduling.binVal s.tail : ℤ) else (Scheduling.binVal s.tail : ℤ)

private lemma sgnListVal_sgnBits (z : ℤ) : sgnListVal (sgnBits z) = z := by
  cases z with
  | ofNat n => rw [sgnBits_ofNat, sgnListVal]; simp
  | negSucc n => rw [sgnBits_negSucc, sgnListVal]; simp [Int.negSucc_eq]

/-- `sgnBits` is injective on `ℤ`. -/
theorem sgnBits_injective : Function.Injective sgnBits := fun z₁ z₂ h ↦ by
  simpa only [sgnListVal_sgnBits] using congrArg sgnListVal h

/-- The leading sign bit `(sgnBits z).headD false` equals `decide (z < 0)`. -/
@[grind =]
theorem headD_sgnBits (z : ℤ) : (sgnBits z).headD false = decide (z < 0) := by
  cases z with
  | ofNat n => rw [sgnBits_ofNat]; simp
  | negSucc n => rw [sgnBits_negSucc]; simp [Int.negSucc_lt_zero]

/-- Delimited encoding of a list of bitstrings over `Bool ⊕ Unit`, separating items with
`Sum.inr ()`. -/
def encodeListBits (L : List (List Bool)) : List (Bool ⊕ Unit) :=
  L.flatMap fun bs ↦ bs.map Sum.inl ++ [Sum.inr ()]

lemma encodeListBits_def (L : List (List Bool)) :
    encodeListBits L = L.flatMap fun bs ↦ bs.map Sum.inl ++ [Sum.inr ()] := rfl

private lemma split_before_inr {A₁ A₂ R₁ R₂ : List (Bool ⊕ Unit)}
    (h1 : Sum.inr () ∉ A₁) (h2 : Sum.inr () ∉ A₂)
    (heq : A₁ ++ Sum.inr () :: R₁ = A₂ ++ Sum.inr () :: R₂) : A₁ = A₂ ∧ R₁ = R₂ := by
  induction A₁ generalizing A₂ with
  | nil => cases A₂ with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons x xs => exfalso; exact h2 ((List.cons.inj heq).1 ▸ List.mem_cons_self)
  | cons x xs ih => cases A₂ with
    | nil => exfalso; exact h1 ((List.cons.inj heq).1.symm ▸ List.mem_cons_self)
    | cons y ys =>
      have hxy := List.cons.inj heq
      obtain ⟨hxs, hR⟩ := ih (fun h ↦ h1 (List.mem_cons_of_mem x h))
        (fun h ↦ h2 (List.mem_cons_of_mem y h)) hxy.2
      exact ⟨congrArg₂ List.cons hxy.1 hxs, hR⟩

/-- `encodeListBits` is injective on `List (List Bool)`. -/
theorem encodeListBits_injective : Function.Injective encodeListBits := by
  intro L₁; induction L₁ with
  | nil => intro L₂ h; cases L₂ with
    | nil => rfl
    | cons bs L₂' =>
      exfalso; have hm : Sum.inr () ∈ encodeListBits (bs :: L₂') := by simp [encodeListBits]
      rw [← h] at hm; simp [encodeListBits] at hm
  | cons bs₁ L₁' ih => intro L₂ h; cases L₂ with
    | nil =>
      exfalso; have hm : Sum.inr () ∈ encodeListBits (bs₁ :: L₁') := by simp [encodeListBits]
      rw [h] at hm; simp [encodeListBits] at hm
    | cons bs₂ L₂' =>
      simp only [encodeListBits, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨hm, hr⟩ := split_before_inr (by simp) (by simp) h
      exact congrArg₂ List.cons (List.map_injective_iff.mpr Sum.inl_injective hm) (ih hr)

/-! ### Section 2: `ArrayMachine` Token Extraction and 2-Bit Pair Stream Codecs -/

private abbrev idB : List Bool → List Bool := id
private abbrev idSU : List (Bool ⊕ Unit) → List (Bool ⊕ Unit) := id
private abbrev Poly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :=
  ComputableInPolyTime ea eb f
private abbrev PolyN {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) := Poly ea unaryUnit f
private abbrev PolyB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) := Poly ea encodeBool f

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : Poly ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma peq {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : Poly ea idB f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : PolyB ea b) (hf : Poly ea idB f) :
    Poly ea idB (fun x ↦ b x :: f x) := (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pappend {f g : α → List Bool} (hf : Poly ea idB f) (hg : Poly ea idB g) :
    Poly ea idB (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma plenB {f : α → List Bool} (hf : Poly ea idB f) :
    PolyN ea (fun x ↦ (f x).length) := hf.comp (computableInPolyTime_length idB)
private lemma pxor {x y : α → Bool} (hx : PolyB ea x) (hy : PolyB ea y) :
    PolyB ea (fun z ↦ xor (x z) (y z)) :=
  (hx.beq_bool hy).not.of_eq fun z ↦ by cases x z <;> cases y z <;> rfl
end PolyCombinators

/-- Returns `true` iff a symbol in `Bool ⊕ Unit` is the token separator `Sum.inr ()`. -/
def symIsSep : Bool ⊕ Unit → Bool | Sum.inl _ => false | Sum.inr () => true

/-- Extracts the Boolean payload of a symbol in `Bool ⊕ Unit` (`false` on `Sum.inr ()`). -/
def symBit : Bool ⊕ Unit → Bool | Sum.inl b => b | Sum.inr () => false

/-- Counts the number of `Sum.inr ()` separators strictly before index `p` in `xs`. -/
def sepCountBefore (xs : List (Bool ⊕ Unit)) (p : ℕ) : ℕ :=
  ((List.range p).filter fun j ↦ (xs.map symIsSep).getD j false).length

/-- Extracts the `k`-th `Sum.inr ()`-delimited `List Bool` token from `xs`. -/
def extractTok (xs : List (Bool ⊕ Unit)) (k : ℕ) : List Bool :=
  (List.range xs.length).flatMap fun p ↦
    if decide (sepCountBefore xs p = k) && !((xs.map symIsSep).getD p false) then
      [(xs.map symBit).getD p false] else []

private def extractTokRec : List (Bool ⊕ Unit) → ℕ → List Bool
  | [], _ => [] | Sum.inl b :: xs, 0 => b :: extractTokRec xs 0 | Sum.inr () :: _, 0 => []
  | Sum.inl _ :: xs, k + 1 => extractTokRec xs (k + 1)
  | Sum.inr () :: xs, k + 1 => extractTokRec xs k

private lemma sepCountBefore_cons_succ (x : Bool ⊕ Unit) (xs : List (Bool ⊕ Unit)) (p : ℕ) :
    sepCountBefore (x :: xs) (p + 1) = (if symIsSep x then 1 else 0) + sepCountBefore xs p := by
  simp only [sepCountBefore, List.range_succ_eq_map, List.map_cons, List.filter_cons,
    List.getD_cons_zero, List.filter_map]
  have hfg : ((fun j ↦ (symIsSep x :: xs.map symIsSep).getD j false) ∘ Nat.succ) =
      fun j ↦ (xs.map symIsSep).getD j false := funext fun _ ↦ rfl
  rw [hfg]; cases symIsSep x <;> simp [Nat.add_comm]

private lemma extractTok_eq_rec (xs : List (Bool ⊕ Unit)) (k : ℕ) :
    extractTok xs k = extractTokRec xs k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [extractTok, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.map_cons, List.getD_cons_zero]
    have h0 : sepCountBefore (x :: xs) 0 = 0 := rfl
    have hfg : (fun p ↦ if (decide (sepCountBefore (x :: xs) (p + 1) = k) &&
          !((symIsSep x :: xs.map symIsSep).getD (p + 1) false)) = true then
        [(symBit x :: xs.map symBit).getD (p + 1) false] else []) = fun p ↦
        if (decide ((if symIsSep x then 1 else 0) + sepCountBefore xs p = k) &&
          !((xs.map symIsSep).getD p false)) = true then
        [(xs.map symBit).getD p false] else [] := funext fun p ↦ by simp [sepCountBefore_cons_succ]
    rw [h0, hfg]; rcases x with b | ⟨⟩ <;> cases k
    · simpa [extractTokRec, symIsSep, symBit, extractTok] using ih 0
    · simpa [extractTokRec, symIsSep, extractTok] using ih (_ + 1)
    · simp [extractTokRec, symIsSep]
    · rename_i k'
      have hdec : ∀ p, decide (1 + sepCountBefore xs p = k' + 1) =
          decide (sepCountBefore xs p = k') :=
        fun p ↦ decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      simp only [extractTokRec, symIsSep, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, List.nil_append, hdec]
      exact ih k'

/-- Extracting token `k` from `encodeListBits L` returns `L.getD k []`. -/
@[simp, grind =]
theorem extractTok_encodeListBits (L : List (List Bool)) (k : ℕ) :
    extractTok (encodeListBits L) k = L.getD k [] := by
  rw [extractTok_eq_rec]
  induction L generalizing k with
  | nil => simp [encodeListBits, extractTokRec]
  | cons bs L' ih =>
    have h0 : ∀ (u : List Bool) (R : List (Bool ⊕ Unit)),
        extractTokRec (u.map Sum.inl ++ Sum.inr () :: R) 0 = u := fun u R ↦ by
      induction u with | nil => rfl | cons _ _ ihu => simp [extractTokRec, ihu]
    have hs : ∀ (u : List Bool) (R : List (Bool ⊕ Unit)) (m : ℕ),
        extractTokRec (u.map Sum.inl ++ Sum.inr () :: R) (m + 1) = extractTokRec R m :=
      fun u R m ↦ by induction u with | nil => rfl | cons _ _ ihu => simp [extractTokRec, ihu]
    cases k with
    | zero =>
      rw [encodeListBits, List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact h0 bs (encodeListBits L')
    | succ k' =>
      rw [encodeListBits, List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact (hs bs (encodeListBits L') k').trans (ih k')

/-- Length of `extractTok xs k` is bounded by `xs.length`. -/
theorem length_extractTok_le (xs : List (Bool ⊕ Unit)) (k : ℕ) :
    (extractTok xs k).length ≤ xs.length := by
  have haux : ∀ r : List ℕ, (r.flatMap fun p ↦
      if decide (sepCountBefore xs p = k) && !((xs.map symIsSep).getD p false) then
        [(xs.map symBit).getD p false] else []).length ≤ r.length := fun r ↦ by
    induction r with
    | nil => simp
    | cons _ _ ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> (simp only [List.length_cons, List.length_nil]; omega)
  exact (haux (List.range xs.length)).trans (List.length_range).le

/-- `extractTok` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_extractTok :
    ComputableInPolyTime (encodeProdList id unaryUnit) id (fun p ↦ extractTok p.1 p.2) := by
  let enc1 := encodeProdList (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit)) unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hxs1 : Poly enc1 id Prod.fst := pfst
  have hxs2 : Poly enc2 id (fun q ↦ q.1.1) := (pfst : Poly enc2 enc1 Prod.fst).comp hxs1
  have hsepMap : Poly enc2 id (fun q ↦ q.1.1.map symIsSep) :=
    hxs2.comp ((computableInPolyTime_map symIsSep).reencode fun _ ↦ rfl)
  have hsepAt : PolyB enc2 (fun q ↦ (q.1.1.map symIsSep).getD q.2 false) :=
    (hsepMap.prodMk psnd).comp computableInPolyTime_list_getD
  have hsepCnt : PolyN enc1 (fun p ↦ sepCountBefore p.1 p.2) :=
    ((psnd : PolyN enc1 Prod.snd).count_lt hsepAt).of_eq fun _ ↦ rfl
  have hcond := (peq ((hxs2.prodMk psnd).comp hsepCnt) (pfst.comp psnd)).and hsepAt.not
  have hbitMap : Poly enc2 id (fun q ↦ q.1.1.map symBit) :=
    hxs2.comp ((computableInPolyTime_map symBit).reencode fun _ ↦ rfl)
  have hbit := ((hbitMap.prodMk psnd).comp computableInPolyTime_list_getD).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (((pfst : Poly enc1 id Prod.fst).comp
    (computableInPolyTime_length id)).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun _ ↦ rfl

/-- Polynomial-time combinator for extracting the `fk x`-th token from `fxs x`. -/
theorem computableInPolyTime_tokOf {α αΓ : Type} {ea : α → List αΓ}
    {fxs : α → List (Bool ⊕ Unit)} {fk : α → ℕ}
    (hfxs : ComputableInPolyTime ea id fxs) (hfk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea id (fun x ↦ extractTok (fxs x) (fk x)) :=
  (hfxs.prodMk hfk).comp computableInPolyTime_extractTok

/-- Reversed 2-bit symbol encoding of `Bool ⊕ Unit` tokens for stack-based decoding. -/
def symToRevPair : Bool ⊕ Unit → List Bool
  | Sum.inl false => [false, false] | Sum.inl true => [true, false] | Sum.inr () => [false, true]

lemma symToRevPair_def (s : Bool ⊕ Unit) :
    symToRevPair s = match s with
      | Sum.inl false => [false, false]
      | Sum.inl true => [true, false]
      | Sum.inr () => [false, true] := by
  cases s with | inl b => cases b <;> rfl | inr u => cases u; rfl

private def symToPair : Bool ⊕ Unit → List Bool
  | Sum.inl false => [false, false] | Sum.inl true => [false, true] | Sum.inr () => [true, false]

/-- Decodes a 2-bit pair `(b₀, b₁)` back into `Bool ⊕ Unit`. -/
def pairToSym : Bool → Bool → Bool ⊕ Unit
  | false, false => Sum.inl false | false, true => Sum.inl true | true, _ => Sum.inr ()

/-- Tail-recursive accumulator helper for `revPairDecode`. -/
def revPairDecodeAux : List Bool → List (Bool ⊕ Unit) → List (Bool ⊕ Unit)
  | b₀ :: b₁ :: rest, acc => revPairDecodeAux rest (pairToSym b₀ b₁ :: acc)
  | _, acc => acc

/-- Linear-time 2-bit pair stream decoder from `List Bool` to `List (Bool ⊕ Unit)`. -/
def revPairDecode (bs : List Bool) : List (Bool ⊕ Unit) := revPairDecodeAux bs []

lemma revPairDecode_def (bs : List Bool) :
    revPairDecode bs = revPairDecodeAux bs [] := rfl

/-- Decoding the reversed `symToRevPair` stream recovers the original symbol list. -/
theorem revPairDecode_flatMap_reverse (L : List (Bool ⊕ Unit)) :
    revPairDecode (L.flatMap symToRevPair).reverse = L := by
  have haux : ∀ (M acc : List (Bool ⊕ Unit)),
      revPairDecodeAux (M.flatMap symToPair) acc = M.reverse ++ acc := fun M ↦ by
    induction M with
    | nil => intro _; rfl
    | cons s _ ih =>
      intro acc
      have hs : ∀ rest, revPairDecodeAux (symToPair s ++ rest) acc =
          revPairDecodeAux rest (s :: acc) := by rcases s with ⟨_ | _⟩ | ⟨⟩ <;> intro _ <;> rfl
      rw [List.flatMap_cons, hs, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hrev : ∀ M : List (Bool ⊕ Unit),
      (M.flatMap symToRevPair).reverse = M.reverse.flatMap symToPair := fun M ↦ by
    induction M with
    | nil => rfl
    | cons s _ ih =>
      rw [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton]; rcases s with ⟨_ | _⟩ | ⟨⟩ <;> rfl
  rw [revPairDecode, hrev, haux, List.reverse_reverse, List.append_nil]

private abbrev pairDecΓ : Bool → Type | false => Bool | true => Bool ⊕ Unit
private instance : ∀ k, Fintype (pairDecΓ k)
  | false => inferInstanceAs (Fintype Bool) | true => inferInstanceAs (Fintype (Bool ⊕ Unit))
private def pairDecStmt : Unit → TM2.Stmt pairDecΓ Unit (Option Bool × Option Bool)
  | () => .pop false (fun _ x ↦ (x, none)) <| .pop false (fun s x ↦ (s.1, x)) <|
    .branch (fun s ↦ s.2.isSome)
      (.push true (fun s ↦ pairToSym (s.1.getD false) (s.2.getD false)) <|
        .load (fun _ ↦ (none, none)) <| .goto fun _ ↦ ())
      (.load (fun _ ↦ (none, none)) .halt)
private def pairDecTM : FinTM2 :=
  { K := Bool, k₀ := false, k₁ := true, Γ := pairDecΓ, Λ := Unit, main := (),
    σ := Option Bool × Option Bool, initialState := (none, none), m := pairDecStmt }
private def pairDecSteps : List Bool → ℕ | _ :: _ :: rest => pairDecSteps rest + 1 | _ => 1

/-- `revPairDecode` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_revPairDecode : ComputableInPolyTime id id revPairDecode := by
  let cfg (l : Option Unit) (u : List Bool) (v : List (Bool ⊕ Unit)) :
      TM2.Cfg pairDecΓ Unit (Option Bool × Option Bool) :=
    ⟨l, (none, none), fun | false => u | true => v⟩
  have hcfg : ∀ {c : TM2.Cfg pairDecΓ Unit (Option Bool × Option Bool)} {l u v},
      c.l = l → c.var = (none, none) → c.stk false = u → c.stk true = v → c = cfg l u v := by
    rintro ⟨l', v', stk'⟩ l u v rfl rfl hf ht
    simp only [cfg, TM2.Cfg.mk.injEq, true_and]; funext k; cases k <;> assumption
  have hev : ∀ u acc,
      (flip bind (TM2.step pairDecStmt))^[pairDecSteps u] (some (cfg (some ()) u acc)) =
        some (cfg none [] (revPairDecodeAux u acc)) := fun u ↦ by
    induction u using pairDecSteps.induct with
    | case1 b₀ b₁ rest ih =>
      intro acc
      have hstep : flip bind (TM2.step pairDecStmt) (some (cfg (some ()) (b₀ :: b₁ :: rest) acc)) =
          some (cfg (some ()) rest (pairToSym b₀ b₁ :: acc)) :=
        congrArg some (hcfg rfl rfl rfl rfl)
      rw [pairDecSteps, revPairDecodeAux, Function.iterate_succ_apply, hstep, ih]
    | case2 xs hnot =>
      intro acc; rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact congrArg some (hcfg rfl rfl rfl rfl)
      · exact congrArg some (hcfg rfl rfl rfl rfl)
      · exact (hnot a b rest rfl).elim
  have hle : ∀ bs : List Bool, pairDecSteps bs ≤ bs.length + 1 := fun bs ↦ by
    induction bs using pairDecSteps.induct with
    | case1 _ _ rest ih => simp only [pairDecSteps, List.length_cons]; omega
    | case2 _ _ => simp [pairDecSteps]
  refine computableInPolyTime_iff.mpr ⟨{
    tm := pairDecTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl (Bool ⊕ Unit),
    time := Polynomial.X + Polynomial.C 1, outputsFun := fun bs ↦ ?_ }⟩
  dsimp only [id_eq]
  have hinit : initList pairDecTM (bs.map (Equiv.refl Bool).invFun) = cfg (some ()) bs [] :=
    hcfg rfl rfl (List.map_id bs) rfl
  have hhalt : haltList pairDecTM ((revPairDecode bs).map (Equiv.refl (Bool ⊕ Unit)).invFun) =
      cfg none [] (revPairDecode bs) := hcfg rfl rfl rfl (List.map_id _)
  refine ⟨⟨pairDecSteps bs, ?_⟩, ?_⟩
  · change (flip bind (TM2.step pairDecStmt))^[pairDecSteps bs]
        (some (initList pairDecTM (bs.map (Equiv.refl Bool).invFun))) =
      some (haltList pairDecTM ((revPairDecode bs).map (Equiv.refl (Bool ⊕ Unit)).invFun))
    rw [hinit, hhalt, revPairDecode, hev bs []]; rfl
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; exact hle bs

/-- Encodes a single `List Bool` token plus separator into 2-bit pairs for `revPairDecode`. -/
def encTokPair (bs : List Bool) : List Bool :=
  (List.range bs.length).flatMap
    (fun i ↦ if bs.getD i false then [true, false] else [false, false]) ++ [false, true]

lemma encTokPair_def (bs : List Bool) :
    encTokPair bs = (List.range bs.length).flatMap
      (fun i ↦ if bs.getD i false then [true, false] else [false, false]) ++ [false, true] := rfl

private lemma list_range_flatMap_eq {α : Type*} (L : List Bool) (g : Bool → List α) :
    (List.range L.length).flatMap (fun i ↦ g (L.getD i false)) = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.getD_cons_zero,
      List.flatMap_map, List.flatMap_cons, ← ih]; rfl

private lemma encTokPair_eq (bs : List Bool) :
    encTokPair bs = (bs.map Sum.inl ++ [Sum.inr ()]).flatMap symToRevPair := by
  rw [encTokPair, list_range_flatMap_eq bs fun b ↦ if b then [true, false] else [false, false],
    List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  congr 1; refine List.flatMap_congr fun b _ ↦ ?_; cases b <;> rfl

/-- Concatenating `encTokPair` over `L` equals mapping `symToRevPair` over `encodeListBits L`. -/
theorem flatMap_encTokPair_eq (L : List (List Bool)) :
    L.flatMap encTokPair = (encodeListBits L).flatMap symToRevPair := by
  induction L with
  | nil => rfl
  | cons bs L' ih =>
    rw [List.flatMap_cons, encTokPair_eq, encodeListBits, List.flatMap_cons, ← encodeListBits, ih]
    simp only [List.flatMap_append, List.append_assoc]

/-- `encTokPair` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_encTokPair : ComputableInPolyTime id id encTokPair :=
  pappend (plenB (computableInPolyTime_id idB) |>.build_flatMap_bool
    (ComputableInPolyTime.ite (pgetD pfst psnd) (pconst [true, false]) (pconst [false, false])))
    (pconst [false, true])

/-! ### Section 3: Exact Polynomial-Time Rational Fraction Arithmetic -/

/-- Packs two `List Bool` tokens into a single bitstring via `encTokPair`. -/
def packFrac (a b : List Bool) : List Bool := (encTokPair a ++ encTokPair b).reverse

/-- Extracts the first packed `List Bool` token from `L`. -/
def unpackFst (L : List Bool) : List Bool := extractTok (revPairDecode L) 0

/-- Extracts the second packed `List Bool` token from `L`. -/
def unpackSnd (L : List Bool) : List Bool := extractTok (revPairDecode L) 1

private lemma length_encTokPair (a : List Bool) : (encTokPair a).length = 2 * a.length + 2 := by
  rw [encTokPair, list_range_flatMap_eq a fun b ↦ if b then [true, false] else [false, false],
    List.length_append]
  have h : (a.flatMap fun b ↦ if b then [true, false] else [false, false]).length =
      2 * a.length := by
    induction a with | nil => rfl | cons b _ ih => cases b <;> simp [ih] <;> omega
  simp [h]

private lemma revPairDecode_packFrac (a b : List Bool) :
    revPairDecode (packFrac a b) = encodeListBits [a, b] := by
  have hcat : encTokPair a ++ encTokPair b = ([a, b] : List (List Bool)).flatMap encTokPair := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [packFrac, hcat, flatMap_encTokPair_eq, revPairDecode_flatMap_reverse]

/-- Unpacking the first token of `packFrac a b` returns `a`. -/
@[simp, grind =]
theorem unpackFst_packFrac (a b : List Bool) : unpackFst (packFrac a b) = a := by
  rw [unpackFst, revPairDecode_packFrac, extractTok_encodeListBits]; rfl

/-- Unpacking the second token of `packFrac a b` returns `b`. -/
@[simp, grind =]
theorem unpackSnd_packFrac (a b : List Bool) : unpackSnd (packFrac a b) = b := by
  rw [unpackSnd, revPairDecode_packFrac, extractTok_encodeListBits]; rfl

private lemma computableInPolyTime_packFrac :
    Poly (encodeProdList idB idB) idB (fun p ↦ packFrac p.1 p.2) :=
  (pappend (pfst.comp computableInPolyTime_encTokPair)
    (psnd.comp computableInPolyTime_encTokPair)).comp computableInPolyTime_list_reverse
private lemma computableInPolyTime_unpackFst : Poly idB idB unpackFst :=
  (computableInPolyTime_revPairDecode.prodMk (pconst 0)).comp computableInPolyTime_extractTok
private lemma computableInPolyTime_unpackSnd : Poly idB idB unpackSnd :=
  (computableInPolyTime_revPairDecode.prodMk (pconst 1)).comp computableInPolyTime_extractTok

/-- Packed rational zero `0 / 1`. -/
def fracZero : List Bool := packFrac [false] [true]

/-- Packs a sign-prefixed numerator bitstring and unsigned denominator bitstring into a fraction. -/
def fracOfRat (numSgn denBin : List Bool) : List Bool :=
  packFrac (numSgn.headD false :: numSgn.tail) denBin

/-- Exact rational negation on packed fractions. -/
def fracNeg (p : List Bool) : List Bool :=
  packFrac ((!(unpackFst p).headD false) :: (unpackFst p).tail) (unpackSnd p)

/-- Exact rational absolute value on packed fractions. -/
def fracAbs (p : List Bool) : List Bool :=
  packFrac (false :: (unpackFst p).tail) (unpackSnd p)

/-- Exact rational multiplication on packed fractions. -/
def fracMul (p₁ p₂ : List Bool) : List Bool :=
  packFrac
    (xor ((unpackFst p₁).headD false) ((unpackFst p₂).headD false) ::
      Scheduling.binMul (unpackFst p₁).tail (unpackFst p₂).tail)
    (Scheduling.binMul (unpackSnd p₁) (unpackSnd p₂))

/-- Exact rational addition on packed fractions. -/
def fracAdd (p₁ p₂ : List Bool) : List Bool :=
  let s₁ := (unpackFst p₁).headD false
  let a₁ := (unpackFst p₁).tail
  let b₁ := unpackSnd p₁
  let s₂ := (unpackFst p₂).headD false
  let a₂ := (unpackFst p₂).tail
  let b₂ := unpackSnd p₂
  let t₁ := Scheduling.binMul a₁ b₂
  let t₂ := Scheduling.binMul b₁ a₂
  let num :=
    if s₁ == s₂ then s₁ :: Scheduling.binAdd t₁ t₂
    else if Scheduling.binLe t₂ t₁ then s₁ :: Scheduling.binSub t₁ t₂
    else s₂ :: Scheduling.binSub t₂ t₁
  packFrac num (Scheduling.binMul b₁ b₂)

/-- Exact rational comparison `q₁ ≤ q₂` on packed fractions. -/
def fracLe (p₁ p₂ : List Bool) : Bool :=
  let a₁ := unpackFst p₁; let b₁ := unpackSnd p₁
  let a₂ := unpackFst p₂; let b₂ := unpackSnd p₂
  Scheduling.sgnLe
    (Scheduling.sgnMk (a₁.headD false) (Scheduling.binMul a₁.tail b₂))
    (Scheduling.sgnMk (a₂.headD false) (Scheduling.binMul a₂.tail b₁))

/-- Maximum component bit-length bound for a packed fraction `p`. -/
def fracBound (p : List Bool) : ℕ := max (unpackFst p).length (unpackSnd p).length

/-- Packed representation witness and bound for `fracZero`. -/
theorem exists_packFrac_fracZero :
    ∃ u v, fracZero = packFrac u v ∧ fracBound fracZero ≤ 2 :=
  ⟨[false], [true], rfl, by simp [fracBound, fracZero]⟩

private lemma length_packFrac_le_fracBound (u v : List Bool) :
    (packFrac u v).length ≤ 4 * fracBound (packFrac u v) + 4 := by
  have h1 := length_encTokPair u; have h2 := length_encTokPair v
  have hlen : (packFrac u v).length = (encTokPair u).length + (encTokPair v).length := by
    rw [packFrac, List.length_reverse, List.length_append]
  have hb1 : u.length ≤ fracBound (packFrac u v) := by simp [fracBound]
  have hb2 : v.length ≤ fracBound (packFrac u v) := by simp [fracBound]
  omega

/-- Component length bound under `fracNeg`. -/
theorem fracBound_fracNeg (p : List Bool) : fracBound (fracNeg p) ≤ fracBound p + 1 := by
  simp only [fracBound, fracNeg, unpackFst_packFrac, unpackSnd_packFrac, List.length_cons]
  have h : (unpackFst p).tail.length ≤ (unpackFst p).length := by simp
  omega

/-- Component length bound under `fracAbs`. -/
theorem fracBound_fracAbs (p : List Bool) : fracBound (fracAbs p) ≤ fracBound p + 1 := by
  simp only [fracBound, fracAbs, unpackFst_packFrac, unpackSnd_packFrac, List.length_cons]
  have h : (unpackFst p).tail.length ≤ (unpackFst p).length := by simp
  omega

private lemma fracBound_fracMul (p₁ p₂ : List Bool) :
    fracBound (fracMul p₁ p₂) ≤ fracBound p₁ + 2 * fracBound p₂ + 1 := by
  simp only [fracBound, fracMul, unpackFst_packFrac, unpackSnd_packFrac, List.length_cons]
  have h1 := Scheduling.length_binMul_le (unpackFst p₁).tail (unpackFst p₂).tail
  have h2 := Scheduling.length_binMul_le (unpackSnd p₁) (unpackSnd p₂)
  have ht1 : (unpackFst p₁).tail.length ≤ (unpackFst p₁).length := by simp
  have ht2 : (unpackFst p₂).tail.length ≤ (unpackFst p₂).length := by simp
  omega

private lemma fracBound_fracAdd (p₁ p₂ : List Bool) :
    fracBound (fracAdd p₁ p₂) ≤ fracBound p₁ + 2 * fracBound p₂ + 2 := by
  dsimp only [fracAdd, fracBound]
  rw [unpackFst_packFrac, unpackSnd_packFrac]
  have ha1 : (unpackFst p₁).tail.length ≤ (unpackFst p₁).length := by simp
  have ha2 : (unpackFst p₂).tail.length ≤ (unpackFst p₂).length := by simp
  have ht1 := Scheduling.length_binMul_le (unpackFst p₁).tail (unpackSnd p₂)
  have ht2 := Scheduling.length_binMul_le (unpackSnd p₁) (unpackFst p₂).tail
  have hden := Scheduling.length_binMul_le (unpackSnd p₁) (unpackSnd p₂)
  split_ifs
  · have hadd := Scheduling.length_binAdd
      (Scheduling.binMul (unpackFst p₁).tail (unpackSnd p₂))
      (Scheduling.binMul (unpackSnd p₁) (unpackFst p₂).tail)
    simp only [List.length_cons]; omega
  · have hsub := Scheduling.length_binSub_le
      (Scheduling.binMul (unpackFst p₁).tail (unpackSnd p₂))
      (Scheduling.binMul (unpackSnd p₁) (unpackFst p₂).tail)
    simp only [List.length_cons]; omega
  · have hsub := Scheduling.length_binSub_le
      (Scheduling.binMul (unpackSnd p₁) (unpackFst p₂).tail)
      (Scheduling.binMul (unpackFst p₁).tail (unpackSnd p₂))
    simp only [List.length_cons]; omega

/-- Predicate asserting that packed bitstring `p` faithfully represents rational `q : ℚ`. -/
def ValidFrac (p : List Bool) (q : ℚ) : Prop :=
  ∃ (neg : Bool) (numMag denMag : List Bool),
    p = packFrac (neg :: numMag) denMag ∧
    0 < Scheduling.binVal denMag ∧
    (if neg then -(Scheduling.binVal numMag : ℚ) else (Scheduling.binVal numMag : ℚ)) =
      q * (Scheduling.binVal denMag : ℚ)

/-- `fracZero` represents `0 : ℚ`. -/
theorem validFrac_zero : ValidFrac fracZero 0 :=
  ⟨false, [], [true], rfl, by simp, by simp⟩

private lemma validFrac_ofRat (x : ℚ) :
    ValidFrac (fracOfRat (sgnBits x.num) (natBits x.den)) x := by
  refine ⟨(sgnBits x.num).headD false, (sgnBits x.num).tail, natBits x.den, rfl,
    by rw [binVal_natBits]; exact x.pos, ?_⟩
  have hnum : (if (sgnBits x.num).headD false then
      -(Scheduling.binVal (sgnBits x.num).tail : ℚ)
      else (Scheduling.binVal (sgnBits x.num).tail : ℚ)) = (x.num : ℚ) := by
    cases hx : x.num with
    | ofNat n => rw [sgnBits_ofNat]; simp
    | negSucc n => rw [sgnBits_negSucc]; simp [Int.negSucc_eq]
  rw [hnum, binVal_natBits, ← Rat.mul_den_eq_num x]

/-- `fracNeg` preserves `ValidFrac` while negating the represented rational. -/
theorem validFrac_neg {p : List Bool} {q : ℚ} (h : ValidFrac p q) :
    ValidFrac (fracNeg p) (-q) := by
  rcases h with ⟨neg, numMag, denMag, rfl, hpos, heq⟩
  rw [fracNeg, unpackFst_packFrac, unpackSnd_packFrac]
  refine ⟨!neg, numMag, denMag, rfl, hpos, ?_⟩
  cases neg <;> simp at heq ⊢ <;> linarith

/-- `fracAbs` preserves `ValidFrac` while taking the absolute value. -/
theorem validFrac_abs {p : List Bool} {q : ℚ} (h : ValidFrac p q) :
    ValidFrac (fracAbs p) |q| := by
  rcases h with ⟨neg, numMag, denMag, rfl, hpos, heq⟩
  rw [fracAbs, unpackFst_packFrac, unpackSnd_packFrac]
  refine ⟨false, numMag, denMag, rfl, hpos, ?_⟩
  have hden : (0 : ℚ) ≤ (Scheduling.binVal denMag : ℚ) := Nat.cast_nonneg _
  have habs : (Scheduling.binVal numMag : ℚ) = |q * (Scheduling.binVal denMag : ℚ)| := by
    rw [← heq]; cases neg <;> simp
  simpa [abs_mul, abs_of_nonneg hden] using habs

private lemma validFrac_mul {p₁ p₂ : List Bool} {q₁ q₂ : ℚ}
    (h₁ : ValidFrac p₁ q₁) (h₂ : ValidFrac p₂ q₂) : ValidFrac (fracMul p₁ p₂) (q₁ * q₂) := by
  rcases h₁ with ⟨s₁, a₁, b₁, rfl, hp₁, heq₁⟩
  rcases h₂ with ⟨s₂, a₂, b₂, rfl, hp₂, heq₂⟩
  rw [fracMul, unpackFst_packFrac, unpackSnd_packFrac, unpackFst_packFrac, unpackSnd_packFrac]
  refine ⟨xor s₁ s₂, Scheduling.binMul a₁ a₂, Scheduling.binMul b₁ b₂, rfl,
    by rw [Scheduling.binVal_binMul]; exact Nat.mul_pos hp₁ hp₂, ?_⟩
  simp only [Scheduling.binVal_binMul, Nat.cast_mul]
  have hmul := congrArg₂ (· * ·) heq₁ heq₂
  cases s₁ <;> cases s₂ <;> simp at hmul ⊢ <;> linarith

private lemma validFrac_add {p₁ p₂ : List Bool} {q₁ q₂ : ℚ}
    (h₁ : ValidFrac p₁ q₁) (h₂ : ValidFrac p₂ q₂) : ValidFrac (fracAdd p₁ p₂) (q₁ + q₂) := by
  rcases h₁ with ⟨s₁, a₁, b₁, rfl, hp₁, heq₁⟩
  rcases h₂ with ⟨s₂, a₂, b₂, rfl, hp₂, heq₂⟩
  simp only [fracAdd, unpackFst_packFrac, unpackSnd_packFrac, List.headD_cons, List.tail_cons]
  have hden : 0 < Scheduling.binVal (Scheduling.binMul b₁ b₂) := by
    rw [Scheduling.binVal_binMul]; exact Nat.mul_pos hp₁ hp₂
  split_ifs with hs hle
  · refine ⟨s₁, Scheduling.binAdd (Scheduling.binMul a₁ b₂) (Scheduling.binMul b₁ a₂),
      Scheduling.binMul b₁ b₂, rfl, hden, ?_⟩
    simp only [Scheduling.binVal_binAdd, Scheduling.binVal_binMul, Nat.cast_add, Nat.cast_mul]
    cases s₁ <;> cases s₂ <;> simp at hs heq₁ heq₂ ⊢ <;>
      linear_combination (Scheduling.binVal b₂ : ℚ) * heq₁ + (Scheduling.binVal b₁ : ℚ) * heq₂
  · refine ⟨s₁, Scheduling.binSub (Scheduling.binMul a₁ b₂) (Scheduling.binMul b₁ a₂),
      Scheduling.binMul b₁ b₂, rfl, hden, ?_⟩
    have hle' : Scheduling.binVal (Scheduling.binMul b₁ a₂) ≤
        Scheduling.binVal (Scheduling.binMul a₁ b₂) := by
      rwa [Scheduling.binLe_eq_decide, decide_eq_true_eq] at hle
    rw [Scheduling.binVal_binSub, Nat.cast_sub hle']
    simp only [Scheduling.binVal_binMul, Nat.cast_mul]
    cases s₁ <;> cases s₂ <;> simp at hs heq₁ heq₂ ⊢ <;>
      linear_combination (Scheduling.binVal b₂ : ℚ) * heq₁ + (Scheduling.binVal b₁ : ℚ) * heq₂
  · refine ⟨s₂, Scheduling.binSub (Scheduling.binMul b₁ a₂) (Scheduling.binMul a₁ b₂),
      Scheduling.binMul b₁ b₂, rfl, hden, ?_⟩
    have hle' : Scheduling.binVal (Scheduling.binMul a₁ b₂) ≤
        Scheduling.binVal (Scheduling.binMul b₁ a₂) := by
      rw [Scheduling.binLe_eq_decide] at hle
      by_contra! hlt
      exact hle (decide_eq_true hlt.le)
    rw [Scheduling.binVal_binSub, Nat.cast_sub hle']
    simp only [Scheduling.binVal_binMul, Nat.cast_mul]
    cases s₁ <;> cases s₂ <;> simp at hs heq₁ heq₂ ⊢ <;>
      linear_combination (Scheduling.binVal b₂ : ℚ) * heq₁ + (Scheduling.binVal b₁ : ℚ) * heq₂

/-- `fracLe p₁ p₂ = true` if and only if `q₁ ≤ q₂` for valid fractions. -/
theorem fracLe_iff {p₁ p₂ : List Bool} {q₁ q₂ : ℚ}
    (h₁ : ValidFrac p₁ q₁) (h₂ : ValidFrac p₂ q₂) : fracLe p₁ p₂ = true ↔ q₁ ≤ q₂ := by
  rcases h₁ with ⟨s₁, a₁, b₁, rfl, hp₁, heq₁⟩
  rcases h₂ with ⟨s₂, a₂, b₂, rfl, hp₂, heq₂⟩
  simp only [fracLe, unpackFst_packFrac, unpackSnd_packFrac, List.headD_cons, List.tail_cons,
    Scheduling.sgnLe_eq_decide, decide_eq_true_eq, Scheduling.sgnVal_sgnMk,
    Scheduling.binVal_binMul]
  have hposQ : (0 : ℚ) < (Scheduling.binVal b₁ : ℚ) * (Scheduling.binVal b₂ : ℚ) := by
    exact_mod_cast Nat.mul_pos hp₁ hp₂
  rw [← Int.cast_le (R := ℚ)]
  have h1 : (↑(if s₁ then -(↑(Scheduling.binVal a₁ * Scheduling.binVal b₂) : ℤ)
      else ↑(Scheduling.binVal a₁ * Scheduling.binVal b₂)) : ℚ) =
      q₁ * ((Scheduling.binVal b₁ : ℚ) * (Scheduling.binVal b₂ : ℚ)) := by
    cases s₁ <;> simp at heq₁ ⊢ <;>
      linear_combination (Scheduling.binVal b₂ : ℚ) * heq₁
  have h2 : (↑(if s₂ then -(↑(Scheduling.binVal a₂ * Scheduling.binVal b₁) : ℤ)
      else ↑(Scheduling.binVal a₂ * Scheduling.binVal b₁)) : ℚ) =
      q₂ * ((Scheduling.binVal b₁ : ℚ) * (Scheduling.binVal b₂ : ℚ)) := by
    cases s₂ <;> simp at heq₂ ⊢ <;>
      linear_combination (Scheduling.binVal b₁ : ℚ) * heq₂
  rw [h1, h2, mul_le_mul_iff_left₀ hposQ]

private lemma poly_fracOfRat {α αΓ : Type} {ea : α → List αΓ}
    {fn fd : α → List Bool} (hfn : Poly ea idB fn) (hfd : Poly ea idB fd) :
    Poly ea idB (fun x ↦ fracOfRat (fn x) (fd x)) :=
  (((pcons (hfn.comp computableInPolyTime_list_headD)
    (hfn.comp computableInPolyTime_list_tail)).prodMk hfd).comp
    computableInPolyTime_packFrac).of_eq fun _ ↦ rfl

/-- Polynomial-time combinator for `fracNeg`. -/
theorem computableInPolyTime_fracNeg {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ fracNeg (f x)) :=
  (((pcons ((hf.comp computableInPolyTime_unpackFst).comp computableInPolyTime_list_headD).not
    ((hf.comp computableInPolyTime_unpackFst).comp computableInPolyTime_list_tail)).prodMk
    (hf.comp computableInPolyTime_unpackSnd)).comp computableInPolyTime_packFrac).of_eq fun _ ↦ rfl

/-- Polynomial-time combinator for `fracAbs`. -/
theorem computableInPolyTime_fracAbs {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ fracAbs (f x)) :=
  (((pcons (pconst false)
    ((hf.comp computableInPolyTime_unpackFst).comp computableInPolyTime_list_tail)).prodMk
    (hf.comp computableInPolyTime_unpackSnd)).comp computableInPolyTime_packFrac).of_eq fun _ ↦ rfl

private lemma poly_fracMul {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : Poly ea idB f) (hg : Poly ea idB g) :
    Poly ea idB (fun x ↦ fracMul (f x) (g x)) :=
  have u₁ := hf.comp computableInPolyTime_unpackFst
  have u₂ := hg.comp computableInPolyTime_unpackFst
  have b₁ := hf.comp computableInPolyTime_unpackSnd
  have b₂ := hg.comp computableInPolyTime_unpackSnd
  have sgn := pxor (u₁.comp computableInPolyTime_list_headD)
    (u₂.comp computableInPolyTime_list_headD)
  have num := ((u₁.comp computableInPolyTime_list_tail).prodMk
    (u₂.comp computableInPolyTime_list_tail)).comp Scheduling.computableInPolyTime_binMul
  have den := (b₁.prodMk b₂).comp Scheduling.computableInPolyTime_binMul
  (((pcons sgn num).prodMk den).comp computableInPolyTime_packFrac).of_eq fun _ ↦ rfl

private lemma poly_fracAdd {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : Poly ea idB f) (hg : Poly ea idB g) :
    Poly ea idB (fun x ↦ fracAdd (f x) (g x)) :=
  have u₁ := hf.comp computableInPolyTime_unpackFst
  have u₂ := hg.comp computableInPolyTime_unpackFst
  have s₁ := u₁.comp computableInPolyTime_list_headD
  have a₁ := u₁.comp computableInPolyTime_list_tail
  have b₁ := hf.comp computableInPolyTime_unpackSnd
  have s₂ := u₂.comp computableInPolyTime_list_headD
  have a₂ := u₂.comp computableInPolyTime_list_tail
  have b₂ := hg.comp computableInPolyTime_unpackSnd
  have t₁ := (a₁.prodMk b₂).comp Scheduling.computableInPolyTime_binMul
  have t₂ := (b₁.prodMk a₂).comp Scheduling.computableInPolyTime_binMul
  have br1 := pcons s₁ ((t₁.prodMk t₂).comp Scheduling.computableInPolyTime_binAdd)
  have br2 := pcons s₁ ((t₁.prodMk t₂).comp Scheduling.computableInPolyTime_binSub)
  have br3 := pcons s₂ ((t₂.prodMk t₁).comp Scheduling.computableInPolyTime_binSub)
  have num := ComputableInPolyTime.ite (s₁.beq_bool s₂) br1
    (ComputableInPolyTime.ite ((t₂.prodMk t₁).comp Scheduling.computableInPolyTime_binLe) br2 br3)
  have den := (b₁.prodMk b₂).comp Scheduling.computableInPolyTime_binMul
  ((num.prodMk den).comp computableInPolyTime_packFrac).of_eq fun _ ↦ rfl

/-- Polynomial-time combinator for `fracLe`. -/
theorem computableInPolyTime_fracLe {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ fracLe (f x) (g x)) :=
  have u₁ : Poly ea idB (fun x ↦ unpackFst (f x)) := hf.comp computableInPolyTime_unpackFst
  have b₁ : Poly ea idB (fun x ↦ unpackSnd (f x)) := hf.comp computableInPolyTime_unpackSnd
  have u₂ : Poly ea idB (fun x ↦ unpackFst (g x)) := hg.comp computableInPolyTime_unpackFst
  have b₂ : Poly ea idB (fun x ↦ unpackSnd (g x)) := hg.comp computableInPolyTime_unpackSnd
  have lhs := ((u₁.comp computableInPolyTime_list_headD).prodMk
    (((u₁.comp computableInPolyTime_list_tail).prodMk b₂).comp
      Scheduling.computableInPolyTime_binMul)).comp Scheduling.computableInPolyTime_sgnMk
  have rhs := ((u₂.comp computableInPolyTime_list_headD).prodMk
    (((u₂.comp computableInPolyTime_list_tail).prodMk b₁).comp
      Scheduling.computableInPolyTime_binMul)).comp Scheduling.computableInPolyTime_sgnMk
  ((lhs.prodMk rhs).comp Scheduling.computableInPolyTime_sgnLe).of_eq fun _ ↦ rfl

/-- Bounded iterative sum of packed fractions starting from `init x` over `0 ≤ j < bound x`. -/
def fracIterAdd {α : Type} (init : α → List Bool) (term : α × ℕ → List Bool)
    (bound : α → ℕ) (x : α) : List Bool :=
  iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x (bound x)

private lemma fracIterAdd_bound {α : Type} (init : α → List Bool) (term : α × ℕ → List Bool)
    (bound : α → ℕ) (B₀ B : ℕ) (x : α)
    (hB₀ : ∃ u v, init x = packFrac u v ∧ fracBound (init x) ≤ B₀)
    (hB : ∀ j < bound x, ∃ u v, term (x, j) = packFrac u v ∧ fracBound (term (x, j)) ≤ B) :
    ∀ j ≤ bound x, ∃ u v, iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x j = packFrac u v ∧
      fracBound (iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x j) ≤ B₀ + j * (2 * B + 2) := by
  intro j; induction j with
  | zero =>
    intro _; rw [iterUnary_zero]; rcases hB₀ with ⟨u, v, huv, hb⟩
    exact ⟨u, v, huv, by simpa using hb⟩
  | succ j ih =>
    intro hj; obtain ⟨_, _, _, hb₁⟩ := ih (by omega); obtain ⟨_, _, _, hb₂⟩ := hB j (by omega)
    rw [iterUnary_succ]; refine ⟨_, _, rfl, ?_⟩
    have hadd := fracBound_fracAdd (iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x j)
      (term (x, j))
    dsimp only; rw [Nat.add_one_mul]; omega

/-- Polynomial-time computability of `fracIterAdd` under polynomial component bounds. -/
theorem computableInPolyTime_fracIterAdd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} (hbound : ComputableInPolyTime ea unaryUnit bound)
    {init : α → List Bool} (hinit : ComputableInPolyTime ea id init)
    {term : α × ℕ → List Bool}
    (hterm : ComputableInPolyTime (encodeProdList ea unaryUnit) id term)
    (B₀ B B_cnt : Polynomial ℕ)
    (hB₀ : ∀ x, ∃ u v, init x = packFrac u v ∧ fracBound (init x) ≤ B₀.eval (ea x).length)
    (hB : ∀ x j, j < bound x →
      ∃ u v, term (x, j) = packFrac u v ∧ fracBound (term (x, j)) ≤ B.eval (ea x).length)
    (hcnt : ∀ x, bound x ≤ B_cnt.eval (ea x).length) :
    ComputableInPolyTime ea id (fracIterAdd init term bound) := by
  let S : Polynomial ℕ := Polynomial.C 4 * (B₀ + B_cnt * (Polynomial.C 2 * B + Polynomial.C 2)) +
    Polynomial.C 4
  refine (hbound.iterate_unary hinit (step := fun p ↦ fracAdd p.2 (term p.1))
    (poly_fracAdd psnd (pfst.comp hterm)) S fun x j hj ↦ ?_).of_eq fun _ ↦ rfl
  obtain ⟨u, v, huv, hb⟩ := fracIterAdd_bound init term bound (B₀.eval (ea x).length)
    (B.eval (ea x).length) x (hB₀ x) (fun j' hj' ↦ hB x j' hj') j hj
  have hlen : (iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x j).length ≤
      4 * fracBound (iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x j) + 4 := by
    rw [huv]; exact length_packFrac_le_fracBound u v
  have hjm : j * (2 * B.eval (ea x).length + 2) ≤
      B_cnt.eval (ea x).length * (2 * B.eval (ea x).length + 2) :=
    Nat.mul_le_mul_right _ (hj.trans (hcnt x))
  simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega

/-- Soundness of `fracIterAdd` over `Finset.range (bound x)`. -/
theorem validFrac_fracIterAdd {α : Type} (init : α → List Bool) (term : α × ℕ → List Bool)
    (bound : α → ℕ) (x : α) (q₀ : ℚ) (q : ℕ → ℚ)
    (hq₀ : ValidFrac (init x) q₀)
    (hq : ∀ j, j < bound x → ValidFrac (term (x, j)) (q j)) :
    ValidFrac (fracIterAdd init term bound x) (q₀ + ∑ j ∈ Finset.range (bound x), q j) := by
  have hinv : ∀ k ≤ bound x, ValidFrac (iterUnary (fun p ↦ fracAdd p.2 (term p.1)) init x k)
      (q₀ + ∑ j ∈ Finset.range k, q j) := by
    intro k; induction k with
    | zero => intro _; rw [iterUnary_zero]; simpa using hq₀
    | succ k ih =>
      intro hk; rw [iterUnary_succ, Finset.sum_range_succ, ← add_assoc]
      exact validFrac_add (ih (by omega)) (hq k (by omega))
  exact hinv (bound x) le_rfl

/-- Reads a rational number stored at token indices `idx` (numerator) and `idx + 1`
(denominator) of `xs`. -/
def tokFrac (xs : List (Bool ⊕ Unit)) (idx : ℕ) : List Bool :=
  fracOfRat (extractTok xs idx) (extractTok xs (idx + 1))

private lemma fracBound_tokFrac (xs : List (Bool ⊕ Unit)) (idx : ℕ) :
    fracBound (tokFrac xs idx) ≤ xs.length + 1 := by
  rw [tokFrac, fracBound, fracOfRat, unpackFst_packFrac, unpackSnd_packFrac, List.length_cons]
  have h1 := length_extractTok_le xs idx
  have h2 := length_extractTok_le xs (idx + 1)
  have ht : (extractTok xs idx).tail.length ≤ (extractTok xs idx).length := by simp
  omega

/-- Soundness of `tokFrac` on token lists encoding `x : ℚ`. -/
theorem validFrac_tokFrac {L : List (List Bool)} {idx : ℕ} {x : ℚ}
    (h1 : L.getD idx [] = sgnBits x.num) (h2 : L.getD (idx + 1) [] = natBits x.den) :
    ValidFrac (tokFrac (encodeListBits L) idx) x := by
  rw [tokFrac, extractTok_encodeListBits, extractTok_encodeListBits, h1, h2]
  exact validFrac_ofRat x

/-- Computes the rational inner product of a strided column starting at `colOff` with a direction
vector starting at `dirBase` of length `n`. -/
def dotCol (xs : List (Bool ⊕ Unit)) (colOff stride dirBase n : ℕ) : List Bool :=
  fracIterAdd (fun _ ↦ fracZero)
    (fun q ↦ fracMul (tokFrac q.1.1 (q.1.2.1 + q.2 * q.1.2.2.1))
      (tokFrac q.1.1 (q.1.2.2.2.1 + 2 * q.2)))
    (fun p ↦ p.2.2.2.2) (xs, colOff, stride, dirBase, n)

/-- Packed representation witness and component bound for `dotCol`. -/
theorem dotCol_bound (xs : List (Bool ⊕ Unit)) (colOff stride dirBase n : ℕ) :
    ∃ u v, dotCol xs colOff stride dirBase n = packFrac u v ∧
      fracBound (dotCol xs colOff stride dirBase n) ≤ 2 + n * (2 * (3 * xs.length + 4) + 2) := by
  have hstep : ∀ l < n,
      ∃ u v, fracMul (tokFrac xs (colOff + l * stride)) (tokFrac xs (dirBase + 2 * l)) =
        packFrac u v ∧
      fracBound (fracMul (tokFrac xs (colOff + l * stride)) (tokFrac xs (dirBase + 2 * l))) ≤
        3 * xs.length + 4 := by
    intro l _
    let p₁ := tokFrac xs (colOff + l * stride)
    let p₂ := tokFrac xs (dirBase + 2 * l)
    refine ⟨xor ((unpackFst p₁).headD false) ((unpackFst p₂).headD false) ::
        Scheduling.binMul (unpackFst p₁).tail (unpackFst p₂).tail,
      Scheduling.binMul (unpackSnd p₁) (unpackSnd p₂), rfl, ?_⟩
    have hm := fracBound_fracMul p₁ p₂
    have h1 := fracBound_tokFrac xs (colOff + l * stride)
    have h2 := fracBound_tokFrac xs (dirBase + 2 * l)
    dsimp only [p₁, p₂] at hm ⊢; omega
  exact fracIterAdd_bound (α := List (Bool ⊕ Unit) × ℕ × ℕ × ℕ × ℕ)
    (fun _ ↦ fracZero)
    (fun q ↦ fracMul (tokFrac q.1.1 (q.1.2.1 + q.2 * q.1.2.2.1))
      (tokFrac q.1.1 (q.1.2.2.2.1 + 2 * q.2)))
    (fun p ↦ p.2.2.2.2) 2 (3 * xs.length + 4)
    (xs, colOff, stride, dirBase, n) exists_packFrac_fracZero hstep n le_rfl

/-- Polynomial-time combinator for `tokFrac`. -/
theorem computableInPolyTime_tokFrac {α αΓ : Type} {ea : α → List αΓ}
    {fxs : α → List (Bool ⊕ Unit)} (hfxs : ComputableInPolyTime ea id fxs) {fidx : α → ℕ}
    (hfidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea id (fun x ↦ tokFrac (fxs x) (fidx x)) :=
  poly_fracOfRat (computableInPolyTime_tokOf hfxs hfidx)
    (computableInPolyTime_tokOf hfxs (hfidx.comp computableInPolyTime_succ_unary))

/-- `dotCol` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_dotCol :
    ComputableInPolyTime
      (encodeProdList id (encodeProdList unaryUnit (encodeProdList unaryUnit
        (encodeProdList unaryUnit unaryUnit)))) id
      (fun p ↦ dotCol p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let enc0 := encodeProdList idSU (encodeProdList unaryUnit (encodeProdList unaryUnit
    (encodeProdList unaryUnit unaryUnit)))
  let enc1 := encodeProdList enc0 unaryUnit
  have hbound : PolyN enc0 (fun p ↦ p.2.2.2.2) :=
    ((psnd (ea := idSU)).comp psnd).comp (psnd.comp psnd)
  have hxs1 : Poly enc1 idSU (fun q ↦ q.1.1) := pfst.comp pfst
  let termFn : ((List (Bool ⊕ Unit) × ℕ × ℕ × ℕ × ℕ) × ℕ) → List Bool :=
    fun q ↦ fracMul (tokFrac q.1.1 (q.1.2.1 + q.2 * q.1.2.2.1))
      (tokFrac q.1.1 (q.1.2.2.2.1 + 2 * q.2))
  have hterm : Poly enc1 idB termFn :=
    poly_fracMul
      (computableInPolyTime_tokFrac hxs1
        (padd (pfst.comp (psnd.comp pfst)) (pmul psnd (pfst.comp (psnd.comp (psnd.comp pfst))))))
      (computableInPolyTime_tokFrac hxs1
        (padd (pfst.comp (psnd.comp (psnd.comp (psnd.comp pfst)))) (pmul (pconst 2) psnd)))
  refine computableInPolyTime_fracIterAdd hbound (pconst fracZero) hterm
    (Polynomial.C 2) (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) Polynomial.X
    (fun _ ↦ by simp only [Polynomial.eval_C]; exact exists_packFrac_fracZero)
    (fun p l _ ↦ ?_)
    (fun p ↦ by
      simp only [enc0, length_encodeProdList, id_eq, length_unaryUnit, Polynomial.eval_X]; omega)
  let p₁ := tokFrac p.1 (p.2.1 + l * p.2.2.1)
  let p₂ := tokFrac p.1 (p.2.2.2.1 + 2 * l)
  refine ⟨xor ((unpackFst p₁).headD false) ((unpackFst p₂).headD false) ::
      Scheduling.binMul (unpackFst p₁).tail (unpackFst p₂).tail,
    Scheduling.binMul (unpackSnd p₁) (unpackSnd p₂), rfl, ?_⟩
  have hm := fracBound_fracMul p₁ p₂
  have h1 := fracBound_tokFrac p.1 (p.2.1 + l * p.2.2.1)
  have h2 := fracBound_tokFrac p.1 (p.2.2.2.1 + 2 * l)
  dsimp only [termFn, p₁, p₂] at hm ⊢
  simp only [enc0, length_encodeProdList, id_eq, length_unaryUnit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega

/-- Soundness of `dotCol` for computing `∑ l : Fin n, a l * b l`. -/
theorem validFrac_dotCol (L : List (List Bool)) (colOff stride dirBase n : ℕ)
    (a b : Fin n → ℚ)
    (ha : ∀ l : Fin n, L.getD (colOff + l.1 * stride) [] = sgnBits (a l).num ∧
      L.getD (colOff + l.1 * stride + 1) [] = natBits (a l).den)
    (hb : ∀ l : Fin n, L.getD (dirBase + 2 * l.1) [] = sgnBits (b l).num ∧
      L.getD (dirBase + 2 * l.1 + 1) [] = natBits (b l).den) :
    ValidFrac (dotCol (encodeListBits L) colOff stride dirBase n) (∑ l : Fin n, a l * b l) := by
  let qf : ℕ → ℚ := fun l ↦ if hl : l < n then a ⟨l, hl⟩ * b ⟨l, hl⟩ else 0
  have hres := validFrac_fracIterAdd (fun _ ↦ fracZero)
    (fun q ↦ fracMul (tokFrac q.1.1 (q.1.2.1 + q.2 * q.1.2.2.1))
      (tokFrac q.1.1 (q.1.2.2.2.1 + 2 * q.2)))
    (fun p ↦ p.2.2.2.2) (encodeListBits L, colOff, stride, dirBase, n) 0 qf validFrac_zero
    (fun l hl ↦ by
      simpa [qf, hl] using validFrac_mul (validFrac_tokFrac (ha ⟨l, hl⟩).1 (ha ⟨l, hl⟩).2)
        (validFrac_tokFrac (hb ⟨l, hl⟩).1 (hb ⟨l, hl⟩).2))
  have hsum : (0 : ℚ) + ∑ l ∈ Finset.range n, qf l = ∑ l : Fin n, a l * b l := by
    rw [zero_add, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [qf, l.2]
  rwa [hsum] at hres

end Papers.arxiv_2305_09901
