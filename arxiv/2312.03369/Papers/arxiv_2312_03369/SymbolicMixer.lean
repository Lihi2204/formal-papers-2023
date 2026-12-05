module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.Defs
public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF

/-!
# Symbolic Bit-Blasting Model (`Entropy-Mixer`) and Tseitin CNF Reductions

Formalizes the design of the `Entropy-Mixer` symbolic bit-vector engine and the propositional
encodings of Formula-1 (`eq:1`) and Formula-2 (`eq:2`) from Section 4 of:

* Ayush Bansal, Pramod Subramanyan, Satyadev Nandakumar,
  *Analysis of Linux-PRNG (Pseudo Random Number Generator)*, `arXiv:2312.03369`
  (`main.tex`, §§4.1–4.2, lines 312–355).

## Main definitions

* `Papers.arxiv_2312_03369.BoolExpr`, `BoolExpr.eval`, `BoolExpr.toProposition`: the `Expr`
  boolean expression AST (`Const`, `Var`, `Not`, `And`, `Or`, `Xor`, `Xnor`, `main.tex:318–325`)
  and its verified translation into canonical `Cslib.Logic.PL.Proposition`.
* `Papers.arxiv_2312_03369.SymBitVec`, `bitOr`, `bitAnd`, `bitXor`, `bitXnor`, `bitLeftShift`,
  `bitRightShift`, `expandBitVector`, `threeMux`: the `BitVector` class and all eight
  `BitVectorOperations` (`main.tex:326–337`).
* `Papers.arxiv_2312_03369.SymEntropyStore`, `symMixPoolByte`, `symMixPoolBytes`: symbolic
  execution of `mix_pool_bytes` over bit-vector expressions (`main.tex:327, 339`).
* `Papers.arxiv_2312_03369.Formula1Var`, `formula1Prop`, `formula1CNF`,
  `Formula2Var`, `formula2Prop`, `formula2CNF`: exact `Cslib.Logic.PL.Proposition` and Tseitin
  `Cslib.Logic.PL.CNF` encodings of Formula-1 (`eq:1`, `main.tex:350`) and Formula-2 (`eq:2`,
  `main.tex:352`).

## Main results

* `Papers.arxiv_2312_03369.BoolExpr.eval_toProposition`: semantic preservation from `BoolExpr`
  to `Cslib.Logic.PL.Proposition`.
* `Papers.arxiv_2312_03369.eval_symMixPoolBytes`: bit-blasting soundness — under every boolean
  assignment `v`, evaluating the symbolic store produced by `symMixPoolBytes` equals concrete
  `mixPoolBytes` applied to the evaluated pool and input bytes.
* `Papers.arxiv_2312_03369.satisfiable_formula1CNF_iff` and `satisfiable_formula2CNF_iff`:
  Tseitin CNF satisfiability in `Cslib.Logic.PL.CNF` is equivalent to `Formula1Sat` and
  `Formula2Sat` respectively.
-/

public section

namespace Papers.arxiv_2312_03369

open Cslib.Logic.PL

/-! ### Boolean expression AST (`Expr Class`, `main.tex:318–325`) -/

/-- Boolean expression AST matching the `Expr` class of `Entropy-Mixer` (`main.tex:318–325`):
constants, variables, negation, and n-ary boolean connectives (`and`, `or`, `xor`, `xnor`). -/
inductive BoolExpr (α : Type*) where
  /-- Constant boolean value (`true` or `false`, `main.tex:321`). -/
  | const (b : Bool)
  /-- Named boolean variable (`main.tex:322`). -/
  | var (x : α)
  /-- Complement `Not(expr)` (`main.tex:323`). -/
  | not (e : BoolExpr α)
  /-- Conjunction over a list of expressions (`main.tex:324`). -/
  | andList (es : List (BoolExpr α))
  /-- Disjunction over a list of expressions (`main.tex:324`). -/
  | orList (es : List (BoolExpr α))
  /-- Binary exclusive-OR (`main.tex:324, 333`). -/
  | xor (a b : BoolExpr α)
  /-- Binary exclusive-NOR (`main.tex:324, 333`). -/
  | xnor (a b : BoolExpr α)

mutual
/-- Boolean valuation of a `BoolExpr` under assignment `v : α → Bool`. -/
def BoolExpr.eval {α : Type*} (v : α → Bool) : BoolExpr α → Bool
  | .const b => b
  | .var x => v x
  | .not e => !(e.eval v)
  | .andList es => BoolExpr.evalAndList v es
  | .orList es => BoolExpr.evalOrList v es
  | .xor a b => a.eval v ^^ b.eval v
  | .xnor a b => !(a.eval v ^^ b.eval v)

/-- Conjunction evaluation over a list of `BoolExpr`s. -/
def BoolExpr.evalAndList {α : Type*} (v : α → Bool) : List (BoolExpr α) → Bool
  | [] => true
  | e :: es => e.eval v && BoolExpr.evalAndList v es

/-- Disjunction evaluation over a list of `BoolExpr`s. -/
def BoolExpr.evalOrList {α : Type*} (v : α → Bool) : List (BoolExpr α) → Bool
  | [] => false
  | e :: es => e.eval v || BoolExpr.evalOrList v es
end

/-- Binary `and` convenience constructor on `BoolExpr`. -/
def BoolExpr.and {α : Type*} (a b : BoolExpr α) : BoolExpr α := .andList [a, b]

/-- Binary `or` convenience constructor on `BoolExpr`. -/
def BoolExpr.or {α : Type*} (a b : BoolExpr α) : BoolExpr α := .orList [a, b]

/-- Evaluation of binary `BoolExpr.and`. -/
@[simp] theorem BoolExpr.eval_and {α : Type*} (v : α → Bool) (a b : BoolExpr α) :
    (BoolExpr.and a b).eval v = (a.eval v && b.eval v) := by
  simp [BoolExpr.and, BoolExpr.eval, BoolExpr.evalAndList]

/-- Evaluation of binary `BoolExpr.or`. -/
@[simp] theorem BoolExpr.eval_or {α : Type*} (v : α → Bool) (a b : BoolExpr α) :
    (BoolExpr.or a b).eval v = (a.eval v || b.eval v) := by
  simp [BoolExpr.or, BoolExpr.eval, BoolExpr.evalOrList]

mutual
/-- Compile a `BoolExpr α` into a canonical `Cslib.Logic.PL.Proposition α`. -/
def BoolExpr.toProposition {α : Type*} : BoolExpr α → Proposition α
  | .const false => .falsum
  | .const true => .verum
  | .var x => .atom x
  | .not e => .neg e.toProposition
  | .andList es => BoolExpr.toPropAndList es
  | .orList es => BoolExpr.toPropOrList es
  | .xor a b =>
    let pa := a.toProposition
    let pb := b.toProposition
    .or (.and pa (.neg pb)) (.and (.neg pa) pb)
  | .xnor a b =>
    let pa := a.toProposition
    let pb := b.toProposition
    .or (.and pa pb) (.and (.neg pa) (.neg pb))

/-- Compile a list conjunction into `Proposition`. -/
def BoolExpr.toPropAndList {α : Type*} : List (BoolExpr α) → Proposition α
  | [] => .verum
  | e :: es => .and e.toProposition (BoolExpr.toPropAndList es)

/-- Compile a list disjunction into `Proposition`. -/
def BoolExpr.toPropOrList {α : Type*} : List (BoolExpr α) → Proposition α
  | [] => .falsum
  | e :: es => .or e.toProposition (BoolExpr.toPropOrList es)
end

private lemma eval_prop_neg {α : Type*} (v : α → Bool) (A : Proposition α) :
    (Proposition.neg A).eval v = !A.eval v := by
  change (Proposition.imp A .falsum).eval v = !A.eval v
  simp

mutual
/-- Semantic soundness of `BoolExpr.toProposition` with respect to
`Cslib.Logic.PL.Proposition.eval`. -/
theorem BoolExpr.eval_toProposition {α : Type*} (v : α → Bool) :
    ∀ e : BoolExpr α, e.toProposition.eval v = e.eval v
  | .const false => rfl
  | .const true => by simp [BoolExpr.toProposition, BoolExpr.eval, Proposition.verum]
  | .var _ => rfl
  | .not e' => by
    have ih := BoolExpr.eval_toProposition v e'
    simp [BoolExpr.toProposition, BoolExpr.eval, ih]
  | .andList es => BoolExpr.eval_toPropAndList v es
  | .orList es => BoolExpr.eval_toPropOrList v es
  | .xor a b => by
    have iha := BoolExpr.eval_toProposition v a
    have ihb := BoolExpr.eval_toProposition v b
    simp only [BoolExpr.toProposition, BoolExpr.eval, Proposition.eval_or_bool,
      Proposition.eval_and_bool, eval_prop_neg, iha, ihb]
    cases a.eval v <;> cases b.eval v <;> rfl
  | .xnor a b => by
    have iha := BoolExpr.eval_toProposition v a
    have ihb := BoolExpr.eval_toProposition v b
    simp only [BoolExpr.toProposition, BoolExpr.eval, Proposition.eval_or_bool,
      Proposition.eval_and_bool, eval_prop_neg, iha, ihb]
    cases a.eval v <;> cases b.eval v <;> rfl

/-- Semantic soundness of `BoolExpr.toPropAndList`. -/
theorem BoolExpr.eval_toPropAndList {α : Type*} (v : α → Bool) :
    ∀ es : List (BoolExpr α), (BoolExpr.toPropAndList es).eval v = BoolExpr.evalAndList v es
  | [] => by simp [BoolExpr.toPropAndList, BoolExpr.evalAndList, Proposition.verum]
  | e :: es => by
    simp [BoolExpr.toPropAndList, BoolExpr.evalAndList, BoolExpr.eval_toProposition v e,
      BoolExpr.eval_toPropAndList v es]

/-- Semantic soundness of `BoolExpr.toPropOrList`. -/
theorem BoolExpr.eval_toPropOrList {α : Type*} (v : α → Bool) :
    ∀ es : List (BoolExpr α), (BoolExpr.toPropOrList es).eval v = BoolExpr.evalOrList v es
  | [] => rfl
  | e :: es => by
    simp [BoolExpr.toPropOrList, BoolExpr.evalOrList, BoolExpr.eval_toProposition v e,
      BoolExpr.eval_toPropOrList v es]
end

/-! ### Symbolic bit-vectors and `BitVectorOperations` (`main.tex:326–337`) -/

/-- Build a `BitVec n` from an LSB-first bit function `Fin n → Bool`. -/
def bvOfBits : {n : Nat} → (Fin n → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f ⟨n, by omega⟩) (bvOfBits fun i ↦ f ⟨i.val, by omega⟩)

/-- Bit `i` of `bvOfBits f` is `f ⟨i, hi⟩` for `i < n` and `false` otherwise. -/
@[simp] theorem getLsbD_bvOfBits {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfBits f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  induction n with
  | zero => simp [bvOfBits]
  | succ n ih =>
    simp only [bvOfBits, BitVec.getLsbD_cons]
    by_cases hEq : i = n
    · subst hEq; simp
    · rw [ite_eq_right hEq, ih]
      by_cases hlt : i < n
      · simp [hlt, show i < n + 1 by omega]
      · simp [hlt, show ¬ i < n + 1 by omega]

/-- Symbolic fixed-width bit-vector (`BitVector Class`, `main.tex:326`): an `n`-bit array of
boolean expressions, indexed LSB-first. -/
abbrev SymBitVec (α : Type*) (n : Nat) : Type _ := Fin n → BoolExpr α

/-- Evaluate a symbolic `n`-bit vector under boolean valuation `v` to a concrete `BitVec n`. -/
def SymBitVec.eval {α : Type*} {n : Nat} (v : α → Bool) (x : SymBitVec α n) : BitVec n :=
  bvOfBits fun i ↦ (x i).eval v

/-- Bit `i` of `SymBitVec.eval v x` is `(x i).eval v`. -/
@[simp] theorem SymBitVec.getLsbD_eval {α : Type*} {n : Nat} (v : α → Bool)
    (x : SymBitVec α n) (i : Nat) :
    (SymBitVec.eval v x).getLsbD i = if h : i < n then (x ⟨i, h⟩).eval v else false :=
  getLsbD_bvOfBits _ i

/-- Indexed bit `i` of `SymBitVec.eval v x` is `(x ⟨i, hi⟩).eval v`. -/
@[simp] theorem SymBitVec.getElem_eval {α : Type*} {n : Nat} (v : α → Bool)
    (x : SymBitVec α n) (i : Nat) (hi : i < n) :
    (SymBitVec.eval v x)[i] = (x ⟨i, hi⟩).eval v := by
  rw [← BitVec.getLsbD_eq_getElem, SymBitVec.getLsbD_eval, dite_eq_left hi]

/-- Embed a concrete `BitVec n` as a constant symbolic bit-vector. -/
def SymBitVec.ofBitVec {α : Type*} {n : Nat} (w : BitVec n) : SymBitVec α n :=
  fun i ↦ .const (w.getLsbD i.val)

/-- Evaluating `SymBitVec.ofBitVec w` recovers `w` under every valuation. -/
@[simp] theorem SymBitVec.eval_ofBitVec {α : Type*} {n : Nat} (v : α → Bool) (w : BitVec n) :
    SymBitVec.eval v (SymBitVec.ofBitVec w) = w := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [SymBitVec.getElem_eval, SymBitVec.ofBitVec, BoolExpr.eval]
  exact BitVec.getLsbD_eq_getElem hi

/-- Symbolic bitwise OR (`bitOr`, `main.tex:333`). -/
def bitOr {α : Type*} {n : Nat} (x y : SymBitVec α n) : SymBitVec α n :=
  fun i ↦ BoolExpr.or (x i) (y i)

/-- Symbolic bitwise AND (`bitAnd`, `main.tex:333`). -/
def bitAnd {α : Type*} {n : Nat} (x y : SymBitVec α n) : SymBitVec α n :=
  fun i ↦ BoolExpr.and (x i) (y i)

/-- Symbolic bitwise XOR (`bitXor`, `main.tex:333`). -/
def bitXor {α : Type*} {n : Nat} (x y : SymBitVec α n) : SymBitVec α n :=
  fun i ↦ .xor (x i) (y i)

/-- Symbolic bitwise XNOR (`bitXnor`, `main.tex:333`). -/
def bitXnor {α : Type*} {n : Nat} (x y : SymBitVec α n) : SymBitVec α n :=
  fun i ↦ .xnor (x i) (y i)

/-- Symbolic logical left shift (`bitLeftShift`, `main.tex:334`). -/
def bitLeftShift {α : Type*} {n : Nat} (x : SymBitVec α n) (s : Nat) : SymBitVec α n :=
  fun i ↦ if h : s ≤ i.val then x ⟨i.val - s, by omega⟩ else .const false

/-- Symbolic logical right shift (`bitRightShift`, `main.tex:334`). -/
def bitRightShift {α : Type*} {n : Nat} (x : SymBitVec α n) (s : Nat) : SymBitVec α n :=
  fun i ↦ if h : i.val + s < n then x ⟨i.val + s, h⟩ else .const false

/-- Symbolic zero-extension from `m` bits to `n` bits (`expandBitVector`, `main.tex:335`). -/
def expandBitVector {α : Type*} {m : Nat} (x : SymBitVec α m) (n : Nat) : SymBitVec α n :=
  fun i ↦ if h : i.val < m then x ⟨i.val, h⟩ else .const false

/-- Symbolic 3-pin (8-to-1) multiplexer (`threeMux`, `main.tex:336`): selects one of 8 symbolic
bit-vectors `table : Fin 8 → SymBitVec α n` using the 3-bit select vector `sel : SymBitVec α 3`. -/
def threeMux {α : Type*} {n : Nat} (table : Fin 8 → SymBitVec α n) (sel : SymBitVec α 3) :
    SymBitVec α n :=
  fun i ↦
    let lit (bit : Fin 3) (b : Bool) : BoolExpr α := if b then sel bit else .not (sel bit)
    let branch (k : Fin 8) : BoolExpr α :=
      .andList [lit 0 (k.val.testBit 0), lit 1 (k.val.testBit 1), lit 2 (k.val.testBit 2),
        table k i]
    .orList [branch 0, branch 1, branch 2, branch 3, branch 4, branch 5, branch 6, branch 7]

/-- Soundness of `bitOr`. -/
@[simp] theorem eval_bitOr {α : Type*} {n : Nat} (v : α → Bool) (x y : SymBitVec α n) :
    SymBitVec.eval v (bitOr x y) = SymBitVec.eval v x ||| SymBitVec.eval v y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [bitOr]

/-- Soundness of `bitAnd`. -/
@[simp] theorem eval_bitAnd {α : Type*} {n : Nat} (v : α → Bool) (x y : SymBitVec α n) :
    SymBitVec.eval v (bitAnd x y) = SymBitVec.eval v x &&& SymBitVec.eval v y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [bitAnd]

/-- Soundness of `bitXor`. -/
@[simp] theorem eval_bitXor {α : Type*} {n : Nat} (v : α → Bool) (x y : SymBitVec α n) :
    SymBitVec.eval v (bitXor x y) = SymBitVec.eval v x ^^^ SymBitVec.eval v y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [bitXor, BoolExpr.eval]

/-- Soundness of `bitXnor`. -/
@[simp] theorem eval_bitXnor {α : Type*} {n : Nat} (v : α → Bool) (x y : SymBitVec α n) :
    SymBitVec.eval v (bitXnor x y) = ~~~(SymBitVec.eval v x ^^^ SymBitVec.eval v y) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [bitXnor, BoolExpr.eval]

/-- Soundness of `bitLeftShift`. -/
@[simp] theorem eval_bitLeftShift {α : Type*} {n : Nat} (v : α → Bool) (x : SymBitVec α n)
    (s : Nat) :
    SymBitVec.eval v (bitLeftShift x s) = SymBitVec.eval v x <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SymBitVec.getLsbD_eval, hi, ↓reduceDIte, bitLeftShift, BitVec.getLsbD_shiftLeft,
    decide_true, Bool.true_and]
  by_cases hs : s ≤ i
  · have hlt : decide (i < s) = false := decide_eq_false (by omega)
    have hsub : i - s < n := by omega
    simp [hs, hlt, hsub]
  · have hlt : decide (i < s) = true := decide_eq_true (by omega)
    simp [hs, hlt, BoolExpr.eval]

/-- Soundness of `bitRightShift`. -/
@[simp] theorem eval_bitRightShift {α : Type*} {n : Nat} (v : α → Bool) (x : SymBitVec α n)
    (s : Nat) :
    SymBitVec.eval v (bitRightShift x s) = SymBitVec.eval v x >>> s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SymBitVec.getLsbD_eval, hi, ↓reduceDIte, bitRightShift, BitVec.getLsbD_ushiftRight]
  by_cases hs : i + s < n
  · have hs' : s + i < n := by omega
    simp [hs', Nat.add_comm]
  · have hs' : ¬ s + i < n := by omega
    simp [hs, hs', BoolExpr.eval]

/-- Soundness of `expandBitVector`. -/
@[simp] theorem eval_expandBitVector {α : Type*} {m : Nat} (v : α → Bool) (x : SymBitVec α m)
    (n : Nat) :
    SymBitVec.eval v (expandBitVector x n) = BitVec.setWidth n (SymBitVec.eval v x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [SymBitVec.getLsbD_eval, hi, ↓reduceDIte, expandBitVector, BitVec.getLsbD_setWidth,
    decide_true, Bool.true_and]
  by_cases hm : i < m
  · simp [hm]
  · simp [hm, BoolExpr.eval]

private lemma fin8_val_eq_bits (m : Fin 8) :
    m.val = (if m.val.testBit 0 then 1 else 0) + 2 * (if m.val.testBit 1 then 1 else 0) +
      4 * (if m.val.testBit 2 then 1 else 0) := by
  have hall : ∀ k : Fin 8,
      k.val = (if k.val.testBit 0 then 1 else 0) + 2 * (if k.val.testBit 1 then 1 else 0) +
        4 * (if k.val.testBit 2 then 1 else 0) := by decide
  exact hall m

private lemma eval_threeMux_lit {α : Type*} (v : α → Bool) (e : BoolExpr α) (b : Bool) :
    (if b then e else .not e).eval v = if b then e.eval v else !(e.eval v) := by
  cases b <;> rfl

private lemma threeMux_sel_eq (b0 b1 b2 : Bool) (m k : Fin 8)
    (hm : m.val = (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0)) :
    ((if k.val.testBit 0 then b0 else !b0) &&
      ((if k.val.testBit 1 then b1 else !b1) &&
        (if k.val.testBit 2 then b2 else !b2))) = (k == m) := by
  have hall : ∀ (a0 a1 a2 : Bool) (m k : Fin 8),
      m.val = (if a0 then 1 else 0) + 2 * (if a1 then 1 else 0) + 4 * (if a2 then 1 else 0) →
      ((if k.val.testBit 0 then a0 else !a0) &&
        ((if k.val.testBit 1 then a1 else !a1) &&
          (if k.val.testBit 2 then a2 else !a2))) = (k == m) := by decide
  exact hall b0 b1 b2 m k hm

/-- Soundness of `threeMux`: selecting with a 3-bit symbolic vector `sel` evaluates to the
`sel`-indexed entry of `table`. -/
@[simp] theorem eval_threeMux {α : Type*} {n : Nat} (v : α → Bool)
    (table : Fin 8 → SymBitVec α n) (sel : SymBitVec α 3) :
    SymBitVec.eval v (threeMux table sel) =
      SymBitVec.eval v (table ⟨(SymBitVec.eval v sel).toNat, (SymBitVec.eval v sel).isLt⟩) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [SymBitVec.getElem_eval, threeMux, BoolExpr.eval, BoolExpr.evalOrList,
    BoolExpr.evalAndList, eval_threeMux_lit]
  have hb0 : (sel 0).eval v = (SymBitVec.eval v sel).getLsbD 0 := by
    rw [SymBitVec.getLsbD_eval]; rfl
  have hb1 : (sel 1).eval v = (SymBitVec.eval v sel).getLsbD 1 := by
    rw [SymBitVec.getLsbD_eval]; rfl
  have hb2 : (sel 2).eval v = (SymBitVec.eval v sel).getLsbD 2 := by
    rw [SymBitVec.getLsbD_eval]; rfl
  set m : Fin 8 := ⟨(SymBitVec.eval v sel).toNat, (SymBitVec.eval v sel).isLt⟩
  have hval : m.val =
      (if (SymBitVec.eval v sel).getLsbD 0 then 1 else 0) +
      2 * (if (SymBitVec.eval v sel).getLsbD 1 then 1 else 0) +
      4 * (if (SymBitVec.eval v sel).getLsbD 2 then 1 else 0) :=
    fin8_val_eq_bits m
  rw [hb0, hb1, hb2]
  have hsel : ∀ k : Fin 8,
      ((if k.val.testBit 0 then (SymBitVec.eval v sel).getLsbD 0
        else !(SymBitVec.eval v sel).getLsbD 0) &&
       ((if k.val.testBit 1 then (SymBitVec.eval v sel).getLsbD 1
         else !(SymBitVec.eval v sel).getLsbD 1) &&
        ((if k.val.testBit 2 then (SymBitVec.eval v sel).getLsbD 2
          else !(SymBitVec.eval v sel).getLsbD 2) &&
         ((table k ⟨i, hi⟩).eval v && true)))) =
      ((k == m) && (table k ⟨i, hi⟩).eval v) := by
    intro k
    rw [← threeMux_sel_eq _ _ _ m k hval]
    simp only [Bool.and_true, Bool.and_assoc]
  rw [hsel 0, hsel 1, hsel 2, hsel 3, hsel 4, hsel 5, hsel 6, hsel 7]
  match m with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => simp

/-! ### Symbolic `mix_pool_bytes` (`main.tex:327, 339`) -/

/-- Symbolic 32-bit rotation expressed via `bitLeftShift`, `bitRightShift`, and `bitOr`. -/
def symRotateWord {α : Type*} (mode : RotationMode) (w : SymBitVec α 32) (shift : Nat) :
    SymBitVec α 32 :=
  let s := shift % 32
  if s = 0 then w
  else
    match mode with
    | .left => bitOr (bitLeftShift w s) (bitRightShift w (32 - s))
    | .right => bitOr (bitRightShift w s) (bitLeftShift w (32 - s))

/-- Soundness of `symRotateWord`. -/
theorem eval_symRotateWord {α : Type*} (v : α → Bool) (mode : RotationMode)
    (w : SymBitVec α 32) (shift : Nat) :
    SymBitVec.eval v (symRotateWord mode w shift) =
      rotateWord mode (SymBitVec.eval v w) shift := by
  have hs : shift % 32 < 32 := Nat.mod_lt shift (by omega)
  unfold symRotateWord
  by_cases h0 : shift % 32 = 0
  · rw [ite_eq_left h0]
    cases mode <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp [rotateWord_left, rotateWord_right, rol32_eq, ror32_eq, h0, hi]
  · rw [ite_eq_right h0]
    cases mode with
    | left =>
      rw [eval_bitOr, eval_bitLeftShift, eval_bitRightShift]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [rotateWord_left, rol32_eq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
      by_cases hlt : i < shift % 32
      · simp [hlt, Nat.add_comm]
      · have hge : 32 ≤ 32 - shift % 32 + i := by omega
        have hmsb : (SymBitVec.eval v w).getLsbD (32 - shift % 32 + i) = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (SymBitVec.eval v w).isLt
            (Nat.pow_le_pow_right (by omega) hge))
        simp [hlt, hmsb]
    | right =>
      rw [eval_bitOr, eval_bitRightShift, eval_bitLeftShift]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [rotateWord_right, ror32_eq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
      by_cases hlt : i < 32 - shift % 32
      · simp [hlt]
      · have hge : 32 ≤ shift % 32 + i := by omega
        have hmsb : (SymBitVec.eval v w).getLsbD (shift % 32 + i) = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (SymBitVec.eval v w).isLt
            (Nat.pow_le_pow_right (by omega) hge))
        simp [hlt, hmsb]

/-- Symbolic twist step `(w >>> 3) ⊕ threeMux twistTable (low 3 bits of w)` (`main.tex:293, 336`).
-/
def symTwistStep {α : Type*} (w : SymBitVec α 32) : SymBitVec α 32 :=
  let sel : SymBitVec α 3 := fun j ↦ w ⟨j.val, by omega⟩
  bitXor (bitRightShift w 3) (threeMux (fun k ↦ SymBitVec.ofBitVec (twistTable k)) sel)

/-- Soundness of `symTwistStep`. -/
theorem eval_symTwistStep {α : Type*} (v : α → Bool) (w : SymBitVec α 32) :
    SymBitVec.eval v (symTwistStep w) = twistStep (SymBitVec.eval v w) := by
  unfold symTwistStep
  rw [twistStep_eq, eval_bitXor, eval_bitRightShift, eval_threeMux, SymBitVec.eval_ofBitVec]
  congr 2
  ext
  have hsel : (SymBitVec.eval v fun j : Fin 3 ↦ w ⟨j.val, by omega⟩).toNat =
      (SymBitVec.eval v w).toNat % 8 := by
    have hlt1 : (SymBitVec.eval v fun j : Fin 3 ↦ w ⟨j.val, by omega⟩).toNat < 2 ^ 3 :=
      (SymBitVec.eval v fun j : Fin 3 ↦ w ⟨j.val, by omega⟩).isLt
    have hlt2 : (SymBitVec.eval v w).toNat % 8 < 2 ^ 3 := Nat.mod_lt _ (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 3
    · have hi32 : i < 32 := by omega
      have h1 : (SymBitVec.eval v fun j : Fin 3 ↦ w ⟨j.val, by omega⟩).toNat.testBit i =
          (w ⟨i, hi32⟩).eval v := by
        simpa [BitVec.getLsbD, hi] using
          SymBitVec.getLsbD_eval v (fun j : Fin 3 ↦ w ⟨j.val, by omega⟩) i
      have h2 : ((SymBitVec.eval v w).toNat % 8).testBit i = (w ⟨i, hi32⟩).eval v := by
        rw [show (8 : Nat) = 2 ^ 3 by rfl, Nat.testBit_mod_two_pow, decide_eq_true hi,
          Bool.true_and]
        simpa [BitVec.getLsbD, hi32] using SymBitVec.getLsbD_eval v w i
      rw [h1, h2]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega)
        (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega)
          (by omega)))]
  exact hsel

/-- Symbolic entropy store (`main.tex:327`). -/
@[ext] structure SymEntropyStore (α : Type*) (p : PoolParams) where
  /-- Symbolic pool buffer of `p.poolWords` 32-bit `SymBitVec` words. -/
  pool : Fin p.poolWords → SymBitVec α 32
  /-- Current concrete pool pointer `add_ptr`. -/
  addPtr : Fin p.poolWords
  /-- Current concrete rotation offset `input_rotate`. -/
  inputRotate : Fin 32

/-- Evaluate a `SymEntropyStore` under assignment `v` into a concrete `EntropyStore`. -/
def SymEntropyStore.eval {α : Type*} {p : PoolParams} (v : α → Bool)
    (s : SymEntropyStore α p) : EntropyStore p where
  pool := fun j ↦ SymBitVec.eval v (s.pool j)
  addPtr := s.addPtr
  inputRotate := s.inputRotate
  entropyCount := 0

/-- Symbolic single-byte mixing step mirroring `mixPoolByte` (`main.tex:339`). -/
def symMixPoolByte {α : Type*} {p : PoolParams} (mode : RotationMode)
    (s : SymEntropyStore α p) (byte : SymBitVec α 8) : SymEntropyStore α p :=
  let i' := prevPtr p s.addPtr
  let w0 := symRotateWord mode (expandBitVector byte 32) s.inputRotate.val
  let taps :=
    bitXor (s.pool (tapIndex p i' p.tap1))
      (bitXor (s.pool (tapIndex p i' p.tap2))
        (bitXor (s.pool (tapIndex p i' p.tap3))
          (bitXor (s.pool (tapIndex p i' p.tap4))
            (s.pool (tapIndex p i' p.tap5)))))
  let w := bitXor (bitXor w0 (s.pool i')) taps
  let newWord := symTwistStep w
  { pool := fun j ↦ if j = i' then newWord else s.pool j
    addPtr := i'
    inputRotate := nextRotate p i' s.inputRotate }

/-- Symbolic multi-byte mixing function (`main.tex:313, 339`). -/
def symMixPoolBytes {α : Type*} {p : PoolParams} (mode : RotationMode)
    (s : SymEntropyStore α p) : List (SymBitVec α 8) → SymEntropyStore α p
  | [] => s
  | b :: bs => symMixPoolBytes mode (symMixPoolByte mode s b) bs

/-- Single-byte bit-blasting soundness of `symMixPoolByte`. -/
theorem eval_symMixPoolByte {α : Type*} {p : PoolParams} (v : α → Bool) (mode : RotationMode)
    (s : SymEntropyStore α p) (byte : SymBitVec α 8) :
    (symMixPoolByte mode s byte).eval v =
      mixPoolByte mode (s.eval v) (SymBitVec.eval v byte) := by
  refine EntropyStore.ext ?_ rfl rfl rfl
  funext j
  simp only [SymEntropyStore.eval, symMixPoolByte, mixPoolByte_pool, tapXor_eq]
  by_cases hj : j = prevPtr p s.addPtr
  · subst hj
    simp only [↓reduceIte, eval_symTwistStep, eval_bitXor, eval_symRotateWord, eval_expandBitVector]
    congr 1
    ac_rfl
  · simp [hj]

/-- **Multi-byte bit-blasting soundness (`main.tex:313, 339`)**:
evaluating the symbolic entropy store produced by `Entropy-Mixer` under any boolean valuation `v`
equals concrete `mixPoolBytes` applied to the evaluated initial store and evaluated input bytes. -/
theorem eval_symMixPoolBytes {α : Type*} {p : PoolParams} (v : α → Bool) (mode : RotationMode)
    (s : SymEntropyStore α p) (bs : List (SymBitVec α 8)) :
    (symMixPoolBytes mode s bs).eval v =
      mixPoolBytes mode (s.eval v) (bs.map (SymBitVec.eval v)) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [symMixPoolBytes, List.map_cons, mixPoolBytes_cons, ih, eval_symMixPoolByte]

/-! ### Propositional & Tseitin CNF encodings of Formula-1 and Formula-2 (`main.tex:350–353`) -/

/-- Symbolic bit-vector equality predicate `(x = y)` as a `BoolExpr`. -/
def symBitVecEq {α : Type*} {n : Nat} (x y : SymBitVec α n) : BoolExpr α :=
  .andList (List.ofFn fun i : Fin n ↦ .xnor (x i) (y i))

/-- Symbolic pool equality predicate as a `BoolExpr`. -/
def symPoolEq {α : Type*} {p : PoolParams}
    (x y : Fin p.poolWords → SymBitVec α 32) : BoolExpr α :=
  .andList (List.ofFn fun j : Fin p.poolWords ↦ symBitVecEq (x j) (y j))

/-- Symbolic byte-vector inequality predicate `(i₁ ≠ i₂)` as a `BoolExpr`. -/
def symBytesNeq {α : Type*} {k : Nat}
    (bs₁ bs₂ : Fin k → SymBitVec α 8) : BoolExpr α :=
  .not (.andList (List.ofFn fun j : Fin k ↦ symBitVecEq (bs₁ j) (bs₂ j)))

private lemma eval_evalAndList_iff {α : Type*} (v : α → Bool) (es : List (BoolExpr α)) :
    BoolExpr.evalAndList v es = true ↔ ∀ e ∈ es, e.eval v = true := by
  induction es with
  | nil => simp [BoolExpr.evalAndList]
  | cons e es ih =>
    simp only [BoolExpr.evalAndList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private lemma eval_symBitVecEq_iff {α : Type*} {n : Nat} (v : α → Bool)
    (x y : SymBitVec α n) :
    (symBitVecEq x y).eval v = true ↔ SymBitVec.eval v x = SymBitVec.eval v y := by
  simp only [symBitVecEq, BoolExpr.eval, eval_evalAndList_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := h (.xnor (x ⟨i, hi⟩) (y ⟨i, hi⟩)) (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)
    simp only [BoolExpr.eval, Bool.not_eq_true', bne_eq_false_iff_eq] at hi'
    rw [SymBitVec.getElem_eval, SymBitVec.getElem_eval, hi']
  · intro heq e he
    rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    have hb := congrArg (fun bv : BitVec n ↦ bv[i.val]) heq
    simp only [SymBitVec.getElem_eval] at hb
    simp [BoolExpr.eval, hb]

private lemma eval_symPoolEq_iff {α : Type*} {p : PoolParams} (v : α → Bool)
    (x y : Fin p.poolWords → SymBitVec α 32) :
    (symPoolEq x y).eval v = true ↔
      (fun j ↦ SymBitVec.eval v (x j)) = (fun j ↦ SymBitVec.eval v (y j)) := by
  simp only [symPoolEq, BoolExpr.eval, eval_evalAndList_iff]
  constructor
  · intro h
    funext j
    exact (eval_symBitVecEq_iff v (x j) (y j)).mp
      (h _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · intro h e he
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    exact (eval_symBitVecEq_iff v (x j) (y j)).mpr (congrFun h j)

private lemma eval_symBytesNeq_iff {α : Type*} {k : Nat} (v : α → Bool)
    (bs₁ bs₂ : Fin k → SymBitVec α 8) :
    (symBytesNeq bs₁ bs₂).eval v = true ↔
      (fun j ↦ SymBitVec.eval v (bs₁ j)) ≠ (fun j ↦ SymBitVec.eval v (bs₂ j)) := by
  simp only [symBytesNeq, BoolExpr.eval, Bool.not_eq_true']
  rw [← Bool.not_eq_true, eval_evalAndList_iff]
  constructor
  · intro h heq
    apply h
    intro e he
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    exact (eval_symBitVecEq_iff v (bs₁ j) (bs₂ j)).mpr (congrFun heq j)
  · intro hne hall
    apply hne
    funext j
    exact (eval_symBitVecEq_iff v (bs₁ j) (bs₂ j)).mp
      (hall _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

/-- Boolean variable space for Formula-1 (`eq:1`, `main.tex:350`):
initial pool bits `x`, first byte array `i₁`, and second byte array `i₂`. -/
inductive Formula1Var (p : PoolParams) (k : Nat) where
  /-- Bit `(word, bit)` of initial pool `x`. -/
  | pool (word : Fin p.poolWords) (bit : Fin 32)
  /-- Bit `(idx, bit)` of first input byte array `i₁`. -/
  | in1 (idx : Fin k) (bit : Fin 8)
  /-- Bit `(idx, bit)` of second input byte array `i₂`. -/
  | in2 (idx : Fin k) (bit : Fin 8)
  deriving DecidableEq

/-- `BoolExpr` encoding of **Formula-1** (`eq:1`, `main.tex:350`):
`(i₁ ≠ i₂) ∧ (f(x, i₁) = f(x, i₂))`. -/
def formula1Expr (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : BoolExpr (Formula1Var p k) :=
  let initPool : Fin p.poolWords → SymBitVec (Formula1Var p k) 32 :=
    fun w b ↦ .var (.pool w b)
  let in1 : Fin k → SymBitVec (Formula1Var p k) 8 := fun j b ↦ .var (.in1 j b)
  let in2 : Fin k → SymBitVec (Formula1Var p k) 8 := fun j b ↦ .var (.in2 j b)
  let out1 := symMixPoolBytes mode ⟨initPool, ptr, rot⟩ (List.ofFn in1)
  let out2 := symMixPoolBytes mode ⟨initPool, ptr, rot⟩ (List.ofFn in2)
  BoolExpr.and (symBytesNeq in1 in2) (symPoolEq out1.pool out2.pool)

/-- Propositional formula (`Cslib.Logic.PL.Proposition`) for **Formula-1** (`eq:1`). -/
def formula1Prop (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : Proposition (Formula1Var p k) :=
  (formula1Expr p mode ptr rot k).toProposition

/-- Tseitin CNF (`Cslib.Logic.PL.CNF`) for **Formula-1** (`eq:1`). -/
def formula1CNF (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    CNF (Formula1Var p k ⊕ Proposition (Formula1Var p k)) :=
  (formula1Prop p mode ptr rot k).tseitinCNF

/-- **Soundness and completeness of Formula-1 propositional encoding (`eq:1`, `main.tex:350`)**:
`formula1Prop` has a satisfying assignment iff `Formula1Sat`. -/
theorem satisfiable_formula1Prop_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (∃ v : Formula1Var p k → Bool, (formula1Prop p mode ptr rot k).eval v = true) ↔
      Formula1Sat p mode ptr rot k := by
  rw [formula1Sat_iff]
  simp only [formula1Prop, BoolExpr.eval_toProposition, formula1Expr, BoolExpr.eval_and,
    Bool.and_eq_true, eval_symBytesNeq_iff, eval_symPoolEq_iff]
  constructor
  · rintro ⟨v, hne, heq⟩
    refine ⟨fun w ↦ bvOfBits fun b ↦ v (.pool w b),
      fun j ↦ bvOfBits fun b ↦ v (.in1 j b),
      fun j ↦ bvOfBits fun b ↦ v (.in2 j b), ?_, ?_⟩
    · simpa [SymBitVec.eval, BoolExpr.eval] using hne
    · have h1 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in1 j b)))
      have h2 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in2 j b)))
      simp only [SymEntropyStore.eval, List.map_ofFn, Function.comp_def, SymBitVec.eval,
        BoolExpr.eval] at h1 h2
      have heq' : (fun w ↦ bvOfBits fun b ↦
          ((symMixPoolBytes mode ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩
            (List.ofFn fun j b ↦ .var (.in1 j b))).pool w b).eval v) =
        (fun w ↦ bvOfBits fun b ↦
          ((symMixPoolBytes mode ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩
            (List.ofFn fun j b ↦ .var (.in2 j b))).pool w b).eval v) := heq
      simpa [mixPoolBytesVec_eq, ← h1, ← h2] using heq'
  · rintro ⟨x, i₁, i₂, hne, heq⟩
    let v : Formula1Var p k → Bool
      | .pool w b => (x w).getLsbD b.val
      | .in1 j b => (i₁ j).getLsbD b.val
      | .in2 j b => (i₂ j).getLsbD b.val
    have hvx : (fun w ↦ SymBitVec.eval v fun b ↦ .var (.pool w b)) = x := by
      funext w; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    have hv1 : (fun j ↦ SymBitVec.eval v fun b ↦ .var (.in1 j b)) = i₁ := by
      funext j; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    have hv2 : (fun j ↦ SymBitVec.eval v fun b ↦ .var (.in2 j b)) = i₂ := by
      funext j; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    refine ⟨v, ?_, ?_⟩
    · rw [hv1, hv2]; exact hne
    · have h1 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in1 j b)))
      have h2 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in2 j b)))
      simp only [SymEntropyStore.eval, List.map_ofFn, Function.comp_def, hvx, hv1, hv2] at h1 h2
      simpa [mixPoolBytesVec_eq, ← h1, ← h2] using heq

/-- **Tseitin CNF equisatisfiability for Formula-1 (`eq:1`, `main.tex:350`)**:
`formula1CNF` is satisfiable in `Cslib.Logic.PL.CNF` iff `Formula1Sat`. -/
theorem satisfiable_formula1CNF_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (formula1CNF p mode ptr rot k).Satisfiable ↔ Formula1Sat p mode ptr rot k :=
  (Proposition.satisfiable_tseitinCNF_iff (formula1Prop p mode ptr rot k)).trans
    (satisfiable_formula1Prop_iff p mode ptr rot k)

/-- Boolean variable space for Formula-2 (`eq:2`, `main.tex:352`):
two initial pools `x₁, x₂` and two byte arrays `i₁, i₂`. -/
inductive Formula2Var (p : PoolParams) (k : Nat) where
  /-- Bit `(word, bit)` of first initial pool `x₁`. -/
  | pool1 (word : Fin p.poolWords) (bit : Fin 32)
  /-- Bit `(word, bit)` of second initial pool `x₂`. -/
  | pool2 (word : Fin p.poolWords) (bit : Fin 32)
  /-- Bit `(idx, bit)` of first input byte array `i₁`. -/
  | in1 (idx : Fin k) (bit : Fin 8)
  /-- Bit `(idx, bit)` of second input byte array `i₂`. -/
  | in2 (idx : Fin k) (bit : Fin 8)
  deriving DecidableEq

/-- `BoolExpr` encoding of **Formula-2** (`eq:2`, `main.tex:352`):
`((x₁ ≠ x₂) ∨ (i₁ ≠ i₂)) ∧ (f(x₁, i₁) = f(x₂, i₂))`. -/
def formula2Expr (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : BoolExpr (Formula2Var p k) :=
  let x1 : Fin p.poolWords → SymBitVec (Formula2Var p k) 32 := fun w b ↦ .var (.pool1 w b)
  let x2 : Fin p.poolWords → SymBitVec (Formula2Var p k) 32 := fun w b ↦ .var (.pool2 w b)
  let in1 : Fin k → SymBitVec (Formula2Var p k) 8 := fun j b ↦ .var (.in1 j b)
  let in2 : Fin k → SymBitVec (Formula2Var p k) 8 := fun j b ↦ .var (.in2 j b)
  let out1 := symMixPoolBytes mode ⟨x1, ptr, rot⟩ (List.ofFn in1)
  let out2 := symMixPoolBytes mode ⟨x2, ptr, rot⟩ (List.ofFn in2)
  BoolExpr.and (BoolExpr.or (.not (symPoolEq x1 x2)) (symBytesNeq in1 in2))
    (symPoolEq out1.pool out2.pool)

/-- Propositional formula (`Cslib.Logic.PL.Proposition`) for **Formula-2** (`eq:2`). -/
def formula2Prop (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) : Proposition (Formula2Var p k) :=
  (formula2Expr p mode ptr rot k).toProposition

/-- Tseitin CNF (`Cslib.Logic.PL.CNF`) for **Formula-2** (`eq:2`). -/
def formula2CNF (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    CNF (Formula2Var p k ⊕ Proposition (Formula2Var p k)) :=
  (formula2Prop p mode ptr rot k).tseitinCNF

/-- **Soundness and completeness of Formula-2 propositional encoding (`eq:2`, `main.tex:352`)**:
`formula2Prop` has a satisfying assignment iff `Formula2Sat`. -/
theorem satisfiable_formula2Prop_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (∃ v : Formula2Var p k → Bool, (formula2Prop p mode ptr rot k).eval v = true) ↔
      Formula2Sat p mode ptr rot k := by
  rw [formula2Sat_iff]
  simp only [formula2Prop, BoolExpr.eval_toProposition, formula2Expr, BoolExpr.eval_and,
    BoolExpr.eval_or, BoolExpr.eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, eval_symPoolEq_iff, eval_symBytesNeq_iff]
  constructor
  · rintro ⟨v, hne, heq⟩
    refine ⟨fun w ↦ bvOfBits fun b ↦ v (.pool1 w b),
      fun w ↦ bvOfBits fun b ↦ v (.pool2 w b),
      fun j ↦ bvOfBits fun b ↦ v (.in1 j b),
      fun j ↦ bvOfBits fun b ↦ v (.in2 j b), ?_, ?_⟩
    · simpa [SymBitVec.eval, BoolExpr.eval] using hne
    · have h1 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool1 w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in1 j b)))
      have h2 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool2 w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in2 j b)))
      simp only [SymEntropyStore.eval, List.map_ofFn, Function.comp_def, SymBitVec.eval,
        BoolExpr.eval] at h1 h2
      have heq' : (fun w ↦ bvOfBits fun b ↦
          ((symMixPoolBytes mode ⟨fun w b ↦ .var (.pool1 w b), ptr, rot⟩
            (List.ofFn fun j b ↦ .var (.in1 j b))).pool w b).eval v) =
        (fun w ↦ bvOfBits fun b ↦
          ((symMixPoolBytes mode ⟨fun w b ↦ .var (.pool2 w b), ptr, rot⟩
            (List.ofFn fun j b ↦ .var (.in2 j b))).pool w b).eval v) := heq
      simpa [mixPoolBytesVec_eq, ← h1, ← h2] using heq'
  · rintro ⟨x₁, x₂, i₁, i₂, hne, heq⟩
    let v : Formula2Var p k → Bool
      | .pool1 w b => (x₁ w).getLsbD b.val
      | .pool2 w b => (x₂ w).getLsbD b.val
      | .in1 j b => (i₁ j).getLsbD b.val
      | .in2 j b => (i₂ j).getLsbD b.val
    have hvx1 : (fun w ↦ SymBitVec.eval v fun b ↦ .var (.pool1 w b)) = x₁ := by
      funext w; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    have hvx2 : (fun w ↦ SymBitVec.eval v fun b ↦ .var (.pool2 w b)) = x₂ := by
      funext w; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    have hv1 : (fun j ↦ SymBitVec.eval v fun b ↦ .var (.in1 j b)) = i₁ := by
      funext j; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    have hv2 : (fun j ↦ SymBitVec.eval v fun b ↦ .var (.in2 j b)) = i₂ := by
      funext j; apply BitVec.eq_of_getElem_eq; intro b hb
      simp [SymBitVec.getElem_eval, BoolExpr.eval, v]
    refine ⟨v, ?_, ?_⟩
    · rw [hvx1, hvx2, hv1, hv2]; exact hne
    · have h1 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool1 w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in1 j b)))
      have h2 := congrArg EntropyStore.pool (eval_symMixPoolBytes v mode
        ⟨fun w b ↦ .var (.pool2 w b), ptr, rot⟩ (List.ofFn fun j b ↦ .var (.in2 j b)))
      simp only [SymEntropyStore.eval, List.map_ofFn, Function.comp_def, hvx1, hvx2, hv1, hv2]
        at h1 h2
      simpa [mixPoolBytesVec_eq, ← h1, ← h2] using heq

/-- **Tseitin CNF equisatisfiability for Formula-2 (`eq:2`, `main.tex:352`)**:
`formula2CNF` is satisfiable in `Cslib.Logic.PL.CNF` iff `Formula2Sat`. -/
theorem satisfiable_formula2CNF_iff (p : PoolParams) (mode : RotationMode)
    (ptr : Fin p.poolWords) (rot : Fin 32) (k : Nat) :
    (formula2CNF p mode ptr rot k).Satisfiable ↔ Formula2Sat p mode ptr rot k :=
  (Proposition.satisfiable_tseitinCNF_iff (formula2Prop p mode ptr rot k)).trans
    (satisfiable_formula2Prop_iff p mode ptr rot k)

end Papers.arxiv_2312_03369
