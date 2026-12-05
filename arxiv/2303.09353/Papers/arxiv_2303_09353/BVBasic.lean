module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09353.Gates
public import CslibFrontier.Foundations.Data.BitString.BitVec

/-!
# Fixed-Width Bit-Vector Syntax, Wire Slicing, Bitwise Circuits, and Quantum Adder

This module defines the quantifier-free fixed-width bit-vector ($\mathcal{BV}$) syntax and
semantics (`fig:BV-Syntax`, `main.tex:271-283`), reusable wire-slicing combinators (`sliceLeft`,
`sliceRight`, `sliceRow`), a generic `List.finRange` circuit-loop induction lemma, and concrete
self-inverse quantum circuits for register copy, constants, bitwise `XOR`/`AND`/`OR`, and
ripple-carry modulo-sum (`+` mod `2^w`).

## Main definitions

* `Papers.arxiv_2303_09353.BVOp`, `BVExpr`, `CompOp`, `BVAtom`: exact $\mathcal{BV}$ syntax.
* `Papers.arxiv_2303_09353.readBV`: reads a `w`-qubit register as a `BitVec w` via
  `Cslib.BitString.equivBitVec`.
* `Papers.arxiv_2303_09353.sliceLeft`, `sliceRight`, `sliceRow`, `bvVarReg`: disjoint qubit
  register slicing combinators.
* `Papers.arxiv_2303_09353.bvCopyCircuit`, `bvConstCircuit`, `bvXorCircuit`, `bvAndCircuit`,
  `bvOrCircuit`, `bvAddCircuit`: concrete self-inverse quantum circuits.

## Main results

* `Papers.arxiv_2303_09353.eval_bvCopyCircuit_ket`, `eval_bvConstCircuit_ket`,
  `eval_bvXorCircuit_ket`, `eval_bvAndCircuit_ket`, `eval_bvOrCircuit_ket`,
  `eval_bvAddCircuit_ket`: exact computational-basis correctness for all basic $\mathcal{BV}$ ops.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-! ### Wire-Slicing Combinators -/

/-- Left slice `Fin a ↪ Fin N` of an embedding `Fin (a + b) ↪ Fin N`. -/
@[expose] def sliceLeft {N a b : ℕ} (e : Fin (a + b) ↪ Fin N) : Fin a ↪ Fin N :=
  ⟨fun i => e ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val (e.injective h)
    exact hv)⟩

/-- Right slice `Fin b ↪ Fin N` of an embedding `Fin (a + b) ↪ Fin N`. -/
@[expose] def sliceRight {N a b : ℕ} (e : Fin (a + b) ↪ Fin N) : Fin b ↪ Fin N :=
  ⟨fun j => e ⟨a + j.val, by omega⟩, fun _ _ h => Fin.ext (by
    have hv : a + _ = a + _ := congrArg Fin.val (e.injective h)
    omega)⟩

/-- Left and right slices of an embedding have disjoint images. -/
theorem sliceLeft_ne_sliceRight {N a b : ℕ} (e : Fin (a + b) ↪ Fin N)
    (i : Fin a) (j : Fin b) : sliceLeft e i ≠ sliceRight e j := by
  intro h
  have hv : i.val = a + j.val := congrArg Fin.val (e.injective h)
  omega

/-- Row `k : Fin m` of a grid embedding `Fin (m * w) ↪ Fin N`. -/
@[expose] def sliceRow {N m w : ℕ} (e : Fin (m * w) ↪ Fin N) (k : Fin m) : Fin w ↪ Fin N :=
  ⟨fun i => e ⟨k.val * w + i.val, by
    have hk : k.val + 1 ≤ m := k.isLt
    calc k.val * w + i.val < k.val * w + w := Nat.add_lt_add_left i.isLt _
      _ = (k.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * w := Nat.mul_le_mul_right w hk⟩,
   fun _ _ h => Fin.ext (by
    have hv : k.val * w + _ = k.val * w + _ := congrArg Fin.val (e.injective h)
    omega)⟩

/-- Distinct rows of a grid embedding have disjoint images. -/
theorem sliceRow_ne_sliceRow {N m w : ℕ} (e : Fin (m * w) ↪ Fin N)
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (i₁ i₂ : Fin w) :
    sliceRow e k₁ i₁ ≠ sliceRow e k₂ i₂ := by
  intro h
  have hv : k₁.val * w + i₁.val = k₂.val * w + i₂.val := congrArg Fin.val (e.injective h)
  have hlt : k₁.val ≠ k₂.val := fun hval => hk (Fin.ext hval)
  rcases Nat.lt_or_gt_of_ne hlt with h12 | h21
  · have h1 : (k₁.val + 1) * w ≤ k₂.val * w := Nat.mul_le_mul_right w h12
    have h2 : k₁.val * w + i₁.val < (k₁.val + 1) * w := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i₁.isLt _
    omega
  · have h1 : (k₂.val + 1) * w ≤ k₁.val * w := Nat.mul_le_mul_right w h21
    have h2 : k₂.val * w + i₂.val < (k₂.val + 1) * w := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i₂.isLt _
    omega

/-- `k.castSucc ≠ k.succ` in `Fin (w + 1)`. -/
theorem fin_castSucc_ne_succ {w : ℕ} (k : Fin w) : k.castSucc ≠ k.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

/-- Variable register `i : Fin r` extracted from a flattened `Fin r × Fin w ↪ Fin N` layout. -/
@[expose] def bvVarReg {N r w : ℕ}
    (bvVarWire : Fin r × Fin w ↪ Fin N) (i : Fin r) : Fin w ↪ Fin N :=
  ⟨fun k => bvVarWire (i, k), fun _ _ h => congrArg Prod.snd (bvVarWire.injective h)⟩

/-! ### Generic `List.finRange` Circuit-Loop Helpers -/

/-- Prefix-step lemma for `List.finRange`: taking `k + 1` elements appends `⟨k, hk⟩`. -/
theorem list_take_finRange_succ {w k : ℕ} (hk : k < w) :
    (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange w).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hlen]
  simp

/-- Generic induction principle for per-bit circuits writing disjoint bits of `outReg`
from unmodified inputs. -/
theorem eval_finRange_write_ket {N w : ℕ} (step : Fin w → Circuit N)
    (outReg : Fin w ↪ Fin N) (f : Fin w → Bool) (x : Fin N → Bool)
    (hstep : ∀ (k : Fin w) (z : Fin N → Bool),
      (∀ u, (∀ j : Fin w, j.val < k.val → u ≠ outReg j) → z u = x u) →
      Circuit.eval (step k) (ket z) = ket (Function.update z (outReg k) (f k))) :
    ∃ y : Fin N → Bool,
      Circuit.eval ((List.finRange w).flatMap step) (ket x) = ket y ∧
      (∀ i : Fin w, y (outReg i) = f i) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  suffices ∀ (k : ℕ) (hk : k ≤ w),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange w).take k).flatMap step) (ket x) = ket y ∧
        (∀ i : Fin w, i.val < k → y (outReg i) = f i) ∧
        (∀ u : Fin N, (∀ i : Fin w, i.val < k → u ≠ outReg i) → y u = x u) by
    obtain ⟨y, hev, hy_out, hy_rest⟩ := this w le_rfl
    have htake : (List.finRange w).take w = List.finRange w :=
      List.take_of_length_le (by simp)
    rw [htake] at hev
    exact ⟨y, hev, fun i => hy_out i i.isLt, fun u hu => hy_rest u (fun i _ => hu i)⟩
  intro k hk
  induction k with
  | zero => exact ⟨x, by simp, fun i hi => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y, hy_eval, hy_out, hy_rest⟩ := ih (by omega)
    let idx : Fin w := ⟨k, hk⟩
    have hidx : idx.val = k := rfl
    refine ⟨Function.update y (outReg idx) (f idx), ?_, ?_, ?_⟩
    · rw [list_take_finRange_succ hk, List.flatMap_append, List.flatMap_singleton,
        Circuit.eval_append, hy_eval]
      exact hstep idx y (fun u hu => hy_rest u (fun j hj => hu j (by omega)))
    · intro i hi
      rcases eq_or_ne i idx with rfl | hne
      · rw [Function.update_self]
      · rw [Function.update_of_ne (fun h => hne (outReg.injective h))]
        exact hy_out i (by have : i.val ≠ k := fun h => hne (Fin.ext (h.trans hidx.symm)); omega)
    · intro u hu
      rw [Function.update_of_ne (hu idx (by omega))]
      exact hy_rest u (fun i hi => hu i (by omega))

/-! ### Fixed-Width Bit-Vector ($\mathcal{BV}$) Syntax and Semantics (`fig:BV-Syntax`) -/

/-- Binary arithmetic/bitwise/shift operators on fixed-width bit-vectors (`main.tex:275,283`). -/
inductive BVOp where
  /-- Modulo addition `a + b` (mod `2^w`). -/
  | add
  /-- Modulo multiplication `a * b` (mod `2^w`). -/
  | mul
  /-- Bitwise AND `a &&& b`. -/
  | bitAnd
  /-- Bitwise OR `a ||| b`. -/
  | bitOr
  /-- Bitwise XOR `a ^^^ b`. -/
  | bitXor
  /-- Logical shift left `a <<< b.toNat`. -/
  | shl
  /-- Logical shift right `a >>> b.toNat`. -/
  | shr
  deriving DecidableEq

/-- Fixed-width (`w`-bit) bit-vector expressions over `r` variables (`fig:BV-Syntax`). -/
inductive BVExpr (w r : ℕ) where
  /-- Bit-vector variable `ãᵢ` (`i : Fin r`). -/
  | var (i : Fin r)
  /-- Fixed-width constant `C : BitVec w`. -/
  | const (c : BitVec w)
  /-- Binary operation `E₁ ⊙ E₂`. -/
  | binOp (op : BVOp) (e₁ e₂ : BVExpr w r)
  deriving DecidableEq

/-- Comparison operators `▷ ∈ {<, >, =, ≥, ≤, ≠}` (`fig:BV-Syntax`, `main.tex:276`). -/
inductive CompOp where
  /-- Strict unsigned less-than `<`. -/
  | lt
  /-- Strict unsigned greater-than `>`. -/
  | gt
  /-- Equality `=`. -/
  | eq
  /-- Unsigned greater-than-or-equal `≥`. -/
  | ge
  /-- Unsigned less-than-or-equal `≤`. -/
  | le
  /-- Disequality `≠`. -/
  | ne
  deriving DecidableEq

/-- A quantifier-free fixed-width bit-vector atom `E₁ ▷ E₂` (`fig:BV-Syntax`). -/
@[ext] structure BVAtom (w r : ℕ) where
  /-- Left-hand bit-vector expression `E₁`. -/
  lhs : BVExpr w r
  /-- Comparison operator `▷`. -/
  op : CompOp
  /-- Right-hand bit-vector expression `E₂`. -/
  rhs : BVExpr w r
  deriving DecidableEq

/-- Evaluation of a `BVOp` on `BitVec w`. -/
@[expose] def BVOp.eval {w : ℕ} : BVOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .bitAnd, a, b => a &&& b
  | .bitOr, a, b => a ||| b
  | .bitXor, a, b => a ^^^ b
  | .shl, a, b => a <<< b.toNat
  | .shr, a, b => a >>> b.toNat

@[simp] theorem BVOp.eval_add {w : ℕ} (a b : BitVec w) : BVOp.add.eval a b = a + b := by rfl
@[simp] theorem BVOp.eval_mul {w : ℕ} (a b : BitVec w) : BVOp.mul.eval a b = a * b := by rfl
@[simp] theorem BVOp.eval_bitAnd {w : ℕ} (a b : BitVec w) : BVOp.bitAnd.eval a b = a &&& b := by rfl
@[simp] theorem BVOp.eval_bitOr {w : ℕ} (a b : BitVec w) : BVOp.bitOr.eval a b = a ||| b := by rfl
@[simp] theorem BVOp.eval_bitXor {w : ℕ} (a b : BitVec w) : BVOp.bitXor.eval a b = a ^^^ b := by rfl
@[simp] theorem BVOp.eval_shl {w : ℕ} (a b : BitVec w) : BVOp.shl.eval a b = a <<< b.toNat := by rfl
@[simp] theorem BVOp.eval_shr {w : ℕ} (a b : BitVec w) : BVOp.shr.eval a b = a >>> b.toNat := by rfl

/-- Evaluation of a `BVExpr w r` under variable assignment `env : Fin r → BitVec w`. -/
@[expose] def BVExpr.eval {w r : ℕ} (env : Fin r → BitVec w) : BVExpr w r → BitVec w
  | .var i => env i
  | .const c => c
  | .binOp op e₁ e₂ => op.eval (e₁.eval env) (e₂.eval env)

@[simp] theorem BVExpr.eval_var {w r : ℕ} (env : Fin r → BitVec w) (i : Fin r) :
    (BVExpr.var i).eval env = env i := by rfl

@[simp] theorem BVExpr.eval_const {w r : ℕ} (env : Fin r → BitVec w) (c : BitVec w) :
    (BVExpr.const c).eval env = c := by rfl

@[simp] theorem BVExpr.eval_binOp {w r : ℕ} (env : Fin r → BitVec w) (op : BVOp)
    (e₁ e₂ : BVExpr w r) :
    (BVExpr.binOp op e₁ e₂).eval env = op.eval (e₁.eval env) (e₂.eval env) := by rfl

/-- Unsigned evaluation of a `CompOp` on `BitVec w`. -/
@[expose] def CompOp.eval {w : ℕ} : CompOp → BitVec w → BitVec w → Bool
  | .lt, a, b => decide (a.toNat < b.toNat)
  | .gt, a, b => decide (b.toNat < a.toNat)
  | .eq, a, b => decide (a = b)
  | .ge, a, b => decide (b.toNat ≤ a.toNat)
  | .le, a, b => decide (a.toNat ≤ b.toNat)
  | .ne, a, b => decide (a ≠ b)

@[simp] theorem CompOp.eval_lt {w : ℕ} (a b : BitVec w) :
    CompOp.lt.eval a b = decide (a.toNat < b.toNat) := by rfl

@[simp] theorem CompOp.eval_gt {w : ℕ} (a b : BitVec w) :
    CompOp.gt.eval a b = decide (b.toNat < a.toNat) := by rfl

@[simp] theorem CompOp.eval_eq {w : ℕ} (a b : BitVec w) :
    CompOp.eq.eval a b = decide (a = b) := by rfl

@[simp] theorem CompOp.eval_ge {w : ℕ} (a b : BitVec w) :
    CompOp.ge.eval a b = decide (b.toNat ≤ a.toNat) := by rfl

@[simp] theorem CompOp.eval_le {w : ℕ} (a b : BitVec w) :
    CompOp.le.eval a b = decide (a.toNat ≤ b.toNat) := by rfl

@[simp] theorem CompOp.eval_ne {w : ℕ} (a b : BitVec w) :
    CompOp.ne.eval a b = decide (a ≠ b) := by rfl

/-- Truth value of a bit-vector atom `E₁ ▷ E₂`. -/
@[expose] def BVAtom.eval {w r : ℕ} (env : Fin r → BitVec w) (a : BVAtom w r) : Bool :=
  a.op.eval (a.lhs.eval env) (a.rhs.eval env)

@[simp] theorem BVAtom.eval_mk {w r : ℕ} (env : Fin r → BitVec w)
    (lhs : BVExpr w r) (op : CompOp) (rhs : BVExpr w r) :
    (BVAtom.mk lhs op rhs).eval env = op.eval (lhs.eval env) (rhs.eval env) := by rfl

/-- Reads a `w`-qubit register `reg` in basis state `x` as a `BitVec w` (LSB at index `0`),
via `Cslib.BitString.equivBitVec`. -/
def readBV {N w : ℕ} (x : Fin N → Bool) (reg : Fin w ↪ Fin N) : BitVec w :=
  Cslib.BitString.equivBitVec (fun i => x (reg i))

/-- Bit `i` (LSB-first) of `readBV x reg` is `x (reg ⟨i, hi⟩)`. -/
theorem readBV_getElem {N w : ℕ} (x : Fin N → Bool) (reg : Fin w ↪ Fin N)
    (i : ℕ) (hi : i < w) :
    (readBV x reg)[i] = x (reg ⟨i, hi⟩) :=
  Cslib.BitString.getElem_equivBitVec (fun j => x (reg j)) i hi

/-- `readBV` only depends on the bits of `x` on `reg`. -/
theorem readBV_congr {N w : ℕ} {x y : Fin N → Bool} (reg : Fin w ↪ Fin N)
    (h : ∀ i : Fin w, x (reg i) = y (reg i)) :
    readBV x reg = readBV y reg :=
  congrArg Cslib.BitString.equivBitVec (funext h)

/-- Reading a bit-vector register equals `v` iff every qubit matches the corresponding bit. -/
theorem readBV_eq_iff {N w : ℕ} (x : Fin N → Bool) (reg : Fin w ↪ Fin N) (v : BitVec w) :
    readBV x reg = v ↔ ∀ i : Fin w, x (reg i) = v[i.val] := by
  constructor
  · intro h i
    rw [← readBV_getElem x reg i.val i.isLt, h]
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [readBV_getElem x reg i hi, h ⟨i, hi⟩]

/-! ### Binary Arithmetic Identities -/

/-- Sum of the low `k` bits of `v : BitVec w`. -/
def lowBitsVal {w : ℕ} (v : BitVec w) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lowBitsVal v k + if v.getLsbD k then 2 ^ k else 0

/-- Step recurrence for `lowBitsVal`. -/
theorem lowBitsVal_succ {w : ℕ} (v : BitVec w) (k : ℕ) :
    lowBitsVal v (k + 1) = lowBitsVal v k + if v.getLsbD k then 2 ^ k else 0 := by rfl

/-- `lowBitsVal v k = v.toNat % 2 ^ k`. -/
theorem lowBitsVal_eq_mod {w : ℕ} (v : BitVec w) (k : ℕ) :
    lowBitsVal v k = v.toNat % 2 ^ k := by
  induction k with
  | zero => simp [lowBitsVal, Nat.mod_one]
  | succ k ih =>
    rw [lowBitsVal, ih, Nat.mod_pow_succ]
    have htb : v.getLsbD k = v.toNat.testBit k := rfl
    rw [htb, Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (v.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (v.toNat / 2 ^ k) % 2 = 1
    · simp [h1]
    · have h0 : (v.toNat / 2 ^ k) % 2 = 0 := by omega
      simp [h0]

/-- `lowBitsVal v w = v.toNat`. -/
theorem lowBitsVal_full {w : ℕ} (v : BitVec w) : lowBitsVal v w = v.toNat := by
  rw [lowBitsVal_eq_mod, Nat.mod_eq_of_lt v.isLt]

/-- Carry bit into position `k` of unsigned ripple-carry addition of `a` and `b`. -/
private def rippleCarry {w : ℕ} (a b : BitVec w) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let c := rippleCarry a b k
    (a.getLsbD k && b.getLsbD k) ^^ (a.getLsbD k && c) ^^ (b.getLsbD k && c)

/-- Sum bit at position `k` of ripple-carry addition of `a` and `b`. -/
private def rippleSumBit {w : ℕ} (a b : BitVec w) (k : ℕ) : Bool :=
  a.getLsbD k ^^ b.getLsbD k ^^ rippleCarry a b k

private theorem ripple_prefix_sum {w : ℕ} (a b s : BitVec w) (k : ℕ) (hk : k ≤ w)
    (hs : ∀ i < k, s.getLsbD i = rippleSumBit a b i) :
    a.toNat % 2 ^ k + b.toNat % 2 ^ k =
      lowBitsVal s k + if rippleCarry a b k then 2 ^ k else 0 := by
  induction k with
  | zero => simp [lowBitsVal, rippleCarry, Nat.mod_one]
  | succ k ih =>
    have hprev := ih (by omega) (fun i hi => hs i (by omega))
    rw [← lowBitsVal_eq_mod a (k + 1), ← lowBitsVal_eq_mod b (k + 1),
      lowBitsVal, lowBitsVal, lowBitsVal, lowBitsVal_eq_mod a k, lowBitsVal_eq_mod b k,
      hs k (by omega), rippleSumBit, rippleCarry]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow]
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> cases hc : rippleCarry a b k <;>
      simp only [hc, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprev ⊢ <;> omega

private theorem ripple_eq_add {w : ℕ} (a b s : BitVec w)
    (hs : ∀ i : Fin w, s[i.val] = rippleSumBit a b i.val) :
    s = a + b := by
  have hsum := ripple_prefix_sum a b s w le_rfl (fun i hi => by
    rw [BitVec.getLsbD_eq_getElem hi]
    exact hs ⟨i, hi⟩)
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, lowBitsVal_full] at hsum
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hsum]
  cases rippleCarry a b w
  · simp [Nat.mod_eq_of_lt s.isLt]
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

/-! ### Basic Bit-Vector Quantum Circuits (Copy, Const, XOR, AND, OR, Ripple-Carry Adder) -/

/-- Reversible copy circuit: XORs `aReg` into `outReg` (copies when `outReg` starts at `0`). -/
noncomputable def bvCopyCircuit {N w : ℕ}
    (aReg outReg : Fin w ↪ Fin N) (hdisj : ∀ i j, aReg i ≠ outReg j) : Circuit N :=
  (List.finRange w).flatMap fun i => [cnotGate (aReg i) (outReg i) (hdisj i i)]

/-- `bvCopyCircuit` is self-inverse. -/
theorem isSelfInverse_bvCopyCircuit {N w : ℕ}
    (aReg outReg : Fin w ↪ Fin N) (hdisj : ∀ i j, aReg i ≠ outReg j) :
    IsSelfInverse (bvCopyCircuit aReg outReg hdisj) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_cnotGate _ _ _

/-- Exact action of `bvCopyCircuit` when `outReg` starts at `0`. -/
theorem eval_bvCopyCircuit_ket {N w : ℕ}
    (aReg outReg : Fin w ↪ Fin N) (hdisj : ∀ i j, aReg i ≠ outReg j)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvCopyCircuit aReg outReg hdisj) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket (fun i => [cnotGate (aReg i) (outReg i) (hdisj i i)])
      outReg (fun i => x (aReg i)) x fun k z hz => by
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket]
        have hzk : z (outReg k) = false := by
          rw [hz (outReg k) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hout k]
        have hza : z (aReg k) = x (aReg k) := hz (aReg k) (fun j _ => hdisj k j)
        rw [hzk, hza, Bool.false_xor]
  refine ⟨y, hev, ?_, hy_rest⟩
  rw [readBV_eq_iff]
  intro i
  rw [hy_out i, readBV_getElem]

/-- Constant-loading circuit for `c : BitVec w` into `outReg` (initialized to `0`). -/
noncomputable def bvConstCircuit {N w : ℕ} (c : BitVec w) (outReg : Fin w ↪ Fin N) : Circuit N :=
  (List.finRange w).flatMap fun i => if c[i.val] then [xGate (outReg i)] else []

/-- `bvConstCircuit` is self-inverse. -/
theorem isSelfInverse_bvConstCircuit {N w : ℕ} (c : BitVec w) (outReg : Fin w ↪ Fin N) :
    IsSelfInverse (bvConstCircuit c outReg) := by
  refine isSelfInverse_flatMap fun i _ => ?_
  split_ifs
  · exact isSelfInverse_xGate _
  · exact isSelfInverse_nil

/-- Exact action of `bvConstCircuit c` when `outReg` starts at `0`. -/
theorem eval_bvConstCircuit_ket {N w : ℕ} (c : BitVec w) (outReg : Fin w ↪ Fin N)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvConstCircuit c outReg) (ket x) = ket y ∧
      readBV y outReg = c ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket (fun i => if c[i.val] then [xGate (outReg i)] else [])
      outReg (fun i => c[i.val]) x fun k z hz => by
        have hzk : z (outReg k) = false := by
          rw [hz (outReg k) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hout k]
        cases hc : c[k.val]
        · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil]
          rw [← hzk, Function.update_eq_self]
        · simp [eval_xGate_ket, hzk]
  exact ⟨y, hev, (readBV_eq_iff y outReg c).mpr hy_out, hy_rest⟩

/-- Bitwise XOR circuit: `outReg := aReg ^^^ bReg`. -/
noncomputable def bvXorCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j) : Circuit N :=
  bvCopyCircuit aReg outReg hao ++ bvCopyCircuit bReg outReg hbo

/-- `bvXorCircuit` is self-inverse. -/
theorem isSelfInverse_bvXorCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j) :
    IsSelfInverse (bvXorCircuit aReg bReg outReg hao hbo) :=
  isSelfInverse_append (isSelfInverse_bvCopyCircuit _ _ _) (isSelfInverse_bvCopyCircuit _ _ _)

/-- Exact action of `bvXorCircuit` when `outReg` starts at `0`. -/
theorem eval_bvXorCircuit_ket {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvXorCircuit aReg bReg outReg hao hbo) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg ^^^ readBV x bReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  obtain ⟨y₁, hy₁_eval, hy₁_bv, hy₁_rest⟩ := eval_bvCopyCircuit_ket aReg outReg hao x hout
  have hy₁_out (i : Fin w) : y₁ (outReg i) = x (aReg i) := by
    rw [← readBV_getElem y₁ outReg i.val i.isLt, hy₁_bv, readBV_getElem]
  obtain ⟨y₂, hy₂_eval, hy₂_out, hy₂_rest⟩ :=
    eval_finRange_write_ket (fun i => [cnotGate (bReg i) (outReg i) (hbo i i)])
      outReg (fun i => x (aReg i) ^^ x (bReg i)) y₁ fun k z hz => by
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket]
        have hzk : z (outReg k) = x (aReg k) := by
          rw [hz (outReg k) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hy₁_out k]
        have hzb : z (bReg k) = x (bReg k) := by
          rw [hz (bReg k) (fun j _ => hbo k j), hy₁_rest (bReg k) (fun j => hbo k j)]
        rw [hzk, hzb]
  refine ⟨y₂, ?_, ?_, fun u hu => by rw [hy₂_rest u hu, hy₁_rest u hu]⟩
  · unfold bvXorCircuit
    rw [Circuit.eval_append, hy₁_eval]
    exact hy₂_eval
  · rw [readBV_eq_iff]
    intro i
    rw [hy₂_out i, BitVec.getElem_xor, readBV_getElem, readBV_getElem]

/-- Bitwise AND circuit: `outReg := aReg &&& bReg` using `w` `CCNOT` gates. -/
noncomputable def bvAndCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j) : Circuit N :=
  (List.finRange w).flatMap fun i =>
    [ccnotGate (aReg i) (bReg i) (outReg i) (hab i i) (hao i i) (hbo i i)]

/-- `bvAndCircuit` is self-inverse. -/
theorem isSelfInverse_bvAndCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j) :
    IsSelfInverse (bvAndCircuit aReg bReg outReg hab hao hbo) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_ccnotGate _ _ _ _ _ _

/-- Exact action of `bvAndCircuit` when `outReg` starts at `0`. -/
theorem eval_bvAndCircuit_ket {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvAndCircuit aReg bReg outReg hab hao hbo) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg &&& readBV x bReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket
      (fun i => [ccnotGate (aReg i) (bReg i) (outReg i) (hab i i) (hao i i) (hbo i i)])
      outReg (fun i => x (aReg i) && x (bReg i)) x fun k z hz => by
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_ccnotGate_ket]
        have hzk : z (outReg k) = false := by
          rw [hz (outReg k) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hout k]
        have hza : z (aReg k) = x (aReg k) := hz (aReg k) (fun j _ => hao k j)
        have hzb : z (bReg k) = x (bReg k) := hz (bReg k) (fun j _ => hbo k j)
        rw [hzk, hza, hzb, Bool.false_xor]
  refine ⟨y, hev, ?_, hy_rest⟩
  rw [readBV_eq_iff]
  intro i
  rw [hy_out i, BitVec.getElem_and, readBV_getElem, readBV_getElem]

/-- Single-bit OR gadget: sets `out := a || b` when `out = false`, restoring `a` and `b`. -/
private noncomputable def bitOrGadget {N : ℕ} (a b out : Fin N)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) : Circuit N :=
  [xGate a, xGate b, xGate out, ccnotGate a b out hab hao hbo, xGate b, xGate a]

private theorem isSelfInverse_bitOrGadget {N : ℕ} (a b out : Fin N)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) :
    IsSelfInverse (bitOrGadget a b out hab hao hbo) := by
  unfold bitOrGadget
  exact isSelfInverse_cons (xGate_mul_self _)
    (isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (xGate_mul_self _)
        (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _)
          (isSelfInverse_cons (xGate_mul_self _) (isSelfInverse_xGate _)))))

private theorem eval_bitOrGadget_ket {N : ℕ} (a b out : Fin N)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) (z : Fin N → Bool) (ho : z out = false) :
    Circuit.eval (bitOrGadget a b out hab hao hbo) (ket z) =
      ket (Function.update z out (z a || z b)) := by
  unfold bitOrGadget
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
  congr 1
  funext u
  by_cases hua : u = a
  · subst hua; simp [hab, hao]
  · by_cases hub : u = b
    · subst hub; simp [hab.symm, hbo]
    · by_cases huo : u = out
      · subst huo
        simp only [Function.update_of_ne (Ne.symm hao), Function.update_of_ne (Ne.symm hbo),
          Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
          Function.update_of_ne hao, Function.update_of_ne hbo, ho, Bool.not_false]
        cases z a <;> cases z b <;> rfl
      · simp [hua, hub, huo]

/-- Bitwise OR circuit: `outReg := aReg ||| bReg`. -/
noncomputable def bvOrCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j) : Circuit N :=
  (List.finRange w).flatMap fun i =>
    bitOrGadget (aReg i) (bReg i) (outReg i) (hab i i) (hao i i) (hbo i i)

/-- `bvOrCircuit` is self-inverse. -/
theorem isSelfInverse_bvOrCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j) :
    IsSelfInverse (bvOrCircuit aReg bReg outReg hab hao hbo) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_bitOrGadget _ _ _ _ _ _

/-- Exact action of `bvOrCircuit` when `outReg` starts at `0`. -/
theorem eval_bvOrCircuit_ket {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j)
    (hbo : ∀ i j, bReg i ≠ outReg j)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvOrCircuit aReg bReg outReg hab hao hbo) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg ||| readBV x bReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket
      (fun i => bitOrGadget (aReg i) (bReg i) (outReg i) (hab i i) (hao i i) (hbo i i))
      outReg (fun i => x (aReg i) || x (bReg i)) x fun k z hz => by
        have hzk : z (outReg k) = false := by
          rw [hz (outReg k) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hout k]
        have hza : z (aReg k) = x (aReg k) := hz (aReg k) (fun j _ => hao k j)
        have hzb : z (bReg k) = x (bReg k) := hz (bReg k) (fun j _ => hbo k j)
        rw [eval_bitOrGadget_ket _ _ _ _ _ _ z hzk, hza, hzb]
  refine ⟨y, hev, ?_, hy_rest⟩
  rw [readBV_eq_iff]
  intro i
  rw [hy_out i, BitVec.getElem_or, readBV_getElem, readBV_getElem]

/-! ### Ripple-Carry Modulo-Sum Circuit (`+` mod `2^w`) -/

/-- One bit-stage `k < w` of the ripple-carry adder. -/
private noncomputable def bvAddBitStep {N w : ℕ}
    (aReg bReg outReg cReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (hac : ∀ i j, aReg i ≠ cReg j) (hbc : ∀ i j, bReg i ≠ cReg j)
    (hoc : ∀ i j, outReg i ≠ cReg j) (k : Fin w) : Circuit N :=
  [cnotGate (aReg k) (outReg k) (hao k k),
   cnotGate (bReg k) (outReg k) (hbo k k),
   cnotGate (cReg k) (outReg k) (hoc k k).symm] ++
  if hnext : k.val + 1 < w then
    let kn : Fin w := ⟨k.val + 1, hnext⟩
    [ccnotGate (aReg k) (bReg k) (cReg kn) (hab k k) (hac k kn) (hbc k kn),
     ccnotGate (aReg k) (cReg k) (cReg kn) (hac k k) (hac k kn)
       (fun h => by
         have hv : k.val = k.val + 1 := congrArg Fin.val (cReg.injective h)
         omega),
     ccnotGate (bReg k) (cReg k) (cReg kn) (hbc k k) (hbc k kn)
       (fun h => by
         have hv : k.val = k.val + 1 := congrArg Fin.val (cReg.injective h)
         omega)]
  else []

/-- Ripple-carry quantum adder circuit for `w`-bit modulo-sum (`outReg := aReg + bReg`) using `w`
carry ancillas `cReg` (all initialized to `0`). -/
noncomputable def bvAddCircuit {N w : ℕ}
    (aReg bReg outReg cReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (hac : ∀ i j, aReg i ≠ cReg j) (hbc : ∀ i j, bReg i ≠ cReg j)
    (hoc : ∀ i j, outReg i ≠ cReg j) : Circuit N :=
  (List.finRange w).flatMap (bvAddBitStep aReg bReg outReg cReg hab hao hbo hac hbc hoc)

/-- `bvAddCircuit` is self-inverse. -/
theorem isSelfInverse_bvAddCircuit {N w : ℕ}
    (aReg bReg outReg cReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (hac : ∀ i j, aReg i ≠ cReg j) (hbc : ∀ i j, bReg i ≠ cReg j)
    (hoc : ∀ i j, outReg i ≠ cReg j) :
    IsSelfInverse (bvAddCircuit aReg bReg outReg cReg hab hao hbo hac hbc hoc) := by
  refine isSelfInverse_flatMap fun k _ => ?_
  unfold bvAddBitStep
  refine isSelfInverse_append
    (isSelfInverse_cons (cnotGate_mul_self _ _ _)
      (isSelfInverse_cons (cnotGate_mul_self _ _ _) (isSelfInverse_cnotGate _ _ _))) ?_
  split_ifs
  · exact isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _)
      (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _) (isSelfInverse_ccnotGate _ _ _ _ _ _))
  · exact isSelfInverse_nil

private theorem eval_maj3_ket {N : ℕ} (a b d c : Fin N)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hac : a ≠ c) (hbc : b ≠ c) (hdc : d ≠ c)
    (z : Fin N → Bool) (hc : z c = false) :
    Circuit.eval
      [ccnotGate a b c hab hac hbc,
       ccnotGate a d c had hac hdc,
       ccnotGate b d c hbd hbc hdc] (ket z) =
      ket (Function.update z c ((z a && z b) ^^ (z a && z d) ^^ (z b && z d))) := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_ccnotGate_ket]
  congr 1
  funext u
  rcases eq_or_ne u c with rfl | huc
  · simp [hac, hbc, hdc, hc]
  · simp [huc]

/-- Exact action of `bvAddCircuit`: computes `readBV y outReg = readBV x aReg + readBV x bReg`
(modulo `2^w`), preserving `aReg`, `bReg`, and all wires outside `outReg` and `cReg`. -/
theorem eval_bvAddCircuit_ket {N w : ℕ}
    (aReg bReg outReg cReg : Fin w ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (hac : ∀ i j, aReg i ≠ cReg j) (hbc : ∀ i j, bReg i ≠ cReg j)
    (hoc : ∀ i j, outReg i ≠ cReg j)
    (x : Fin N → Bool)
    (hout : ∀ i : Fin w, x (outReg i) = false)
    (hc : ∀ i : Fin w, x (cReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvAddCircuit aReg bReg outReg cReg hab hao hbo hac hbc hoc) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg + readBV x bReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → (∀ i : Fin w, u ≠ cReg i) → y u = x u) := by
  set a := readBV x aReg
  set b := readBV x bReg
  suffices ∀ (k : ℕ) (hk : k ≤ w),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange w).take k).flatMap
            (bvAddBitStep aReg bReg outReg cReg hab hao hbo hac hbc hoc)) (ket x) = ket y ∧
        (∀ i : Fin w, i.val < k → y (outReg i) = rippleSumBit a b i.val) ∧
        (∀ i : Fin w, i.val ≤ k → y (cReg i) = rippleCarry a b i.val) ∧
        (∀ u : Fin N, (∀ i : Fin w, i.val < k → u ≠ outReg i) →
          (∀ i : Fin w, i.val ≤ k → u ≠ cReg i) → y u = x u) by
    obtain ⟨y, hev, hy_out, _, hy_rest⟩ := this w le_rfl
    have htake : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
    rw [htake] at hev
    refine ⟨y, hev, ?_, fun u huo huc => hy_rest u (fun i _ => huo i) (fun i _ => huc i)⟩
    exact ripple_eq_add a b (readBV y outReg) fun i => by
      rw [readBV_getElem, hy_out i i.isLt]
  intro k hk
  induction k with
  | zero =>
    refine ⟨x, by simp, fun i hi => by omega, ?_, fun _ _ _ => rfl⟩
    intro i hi
    have hi0 : i.val = 0 := by omega
    rw [hi0, rippleCarry, hc i]
  | succ k ih =>
    obtain ⟨y, hy_eval, hy_out, hy_c, hy_rest⟩ := ih (by omega)
    let idx : Fin w := ⟨k, hk⟩
    have hidx : idx.val = k := rfl
    have hya : y (aReg idx) = a.getLsbD k := by
      rw [hy_rest (aReg idx) (fun i _ => hao idx i) (fun i _ => hac idx i),
        BitVec.getLsbD_eq_getElem hk, readBV_getElem]
    have hyb : y (bReg idx) = b.getLsbD k := by
      rw [hy_rest (bReg idx) (fun i _ => hbo idx i) (fun i _ => hbc idx i),
        BitVec.getLsbD_eq_getElem hk, readBV_getElem]
    have hyck : y (cReg idx) = rippleCarry a b k := by
      simpa only [hidx] using hy_c idx (by omega)
    have hyok : y (outReg idx) = false := by
      rw [hy_rest (outReg idx)
          (fun i hi h => by
            have hv : i.val = k := congrArg Fin.val (outReg.injective h.symm)
            omega)
          (fun i _ => hoc idx i), hout idx]
    let y₁ := Function.update y (outReg idx) (rippleSumBit a b k)
    have hpart1 :
        Circuit.eval
          [cnotGate (aReg idx) (outReg idx) (hao idx idx),
           cnotGate (bReg idx) (outReg idx) (hbo idx idx),
           cnotGate (cReg idx) (outReg idx) (hoc idx idx).symm] (ket y) = ket y₁ := by
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket]
      congr 1
      funext u
      rcases eq_or_ne u (outReg idx) with rfl | huo
      · simp [y₁, hbo idx idx, (hoc idx idx).symm, hyok, hya, hyb, hyck, rippleSumBit]
      · simp [y₁, huo]
    by_cases hnext : k + 1 < w
    · let kn : Fin w := ⟨k + 1, hnext⟩
      have hkn : kn.val = k + 1 := rfl
      have hne_c : cReg idx ≠ cReg kn := fun h => by
        have hv : k = k + 1 := congrArg Fin.val (cReg.injective h)
        omega
      have hy₁_a : y₁ (aReg idx) = a.getLsbD k := by
        simp only [y₁, Function.update_of_ne (hao idx idx), hya]
      have hy₁_b : y₁ (bReg idx) = b.getLsbD k := by
        simp only [y₁, Function.update_of_ne (hbo idx idx), hyb]
      have hy₁_ck : y₁ (cReg idx) = rippleCarry a b k := by
        simp only [y₁, Function.update_of_ne (hoc idx idx).symm, hyck]
      have hy₁_cn : y₁ (cReg kn) = false := by
        simp only [y₁, Function.update_of_ne (hoc idx kn).symm]
        rw [hy_rest (cReg kn) (fun i _ => (hoc i kn).symm)
          (fun i hi h => by
            have hv : k + 1 = i.val := congrArg Fin.val (cReg.injective h)
            omega), hc kn]
      let y₂ := Function.update y₁ (cReg kn) (rippleCarry a b (k + 1))
      refine ⟨y₂, ?_, ?_, ?_, ?_⟩
      · rw [list_take_finRange_succ hk, List.flatMap_append, List.flatMap_singleton,
          Circuit.eval_append, hy_eval]
        unfold bvAddBitStep
        rw [Circuit.eval_append, hpart1]
        simp only [hnext, ↓reduceDIte]
        rw [eval_maj3_ket (aReg idx) (bReg idx) (cReg idx) (cReg kn)
          (hab idx idx) (hac idx idx) (hbc idx idx) (hac idx kn) (hbc idx kn) hne_c y₁ hy₁_cn,
          hy₁_a, hy₁_b, hy₁_ck]
        rfl
      · intro i hi
        simp only [y₂, Function.update_of_ne (hoc i kn)]
        rcases eq_or_ne i idx with rfl | hne
        · simp [y₁, hidx]
        · simp only [y₁, Function.update_of_ne (fun h => hne (outReg.injective h))]
          exact hy_out i (by have : i.val ≠ k := fun h => hne (Fin.ext (h.trans hidx.symm)); omega)
      · intro i hi
        rcases eq_or_ne i kn with rfl | hne
        · simp [y₂, hkn]
        · simp only [y₂, y₁, Function.update_of_ne (fun h => hne (cReg.injective h)),
            Function.update_of_ne (hoc idx i).symm]
          exact hy_c i (by have : i.val ≠ k + 1 := fun h => hne (Fin.ext (h.trans hkn.symm)); omega)
      · intro u huo huc
        have hu1 : u ≠ cReg kn := huc kn (by omega)
        have hu2 : u ≠ outReg idx := huo idx (by omega)
        simp only [y₂, y₁, Function.update_of_ne hu1, Function.update_of_ne hu2]
        exact hy_rest u (fun i hi => huo i (by omega)) (fun i hi => huc i (by omega))
    · refine ⟨y₁, ?_, ?_, ?_, ?_⟩
      · rw [list_take_finRange_succ hk, List.flatMap_append, List.flatMap_singleton,
          Circuit.eval_append, hy_eval]
        unfold bvAddBitStep
        rw [Circuit.eval_append, hpart1]
        simp only [hnext, ↓reduceDIte, Circuit.eval_nil]
      · intro i hi
        rcases eq_or_ne i idx with rfl | hne
        · simp [y₁, hidx]
        · simp only [y₁, Function.update_of_ne (fun h => hne (outReg.injective h))]
          exact hy_out i (by have : i.val ≠ k := fun h => hne (Fin.ext (h.trans hidx.symm)); omega)
      · intro i hi
        simp only [y₁, Function.update_of_ne (hoc idx i).symm]
        exact hy_c i (by omega)
      · intro u huo huc
        have hu2 : u ≠ outReg idx := huo idx (by omega)
        simp only [y₁, Function.update_of_ne hu2]
        exact hy_rest u (fun i hi => huo i (by omega)) (fun i hi => huc i (by omega))

end Papers.arxiv_2303_09353
