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

public import Papers.arxiv_2310_17762.Defs
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Frandsen–Miltersen Stack-Program Encoding for Boolean and Oracle Circuits

Formalizes the Frandsen–Miltersen `[FM05]` DFS post-order stack-program compiler for both
plain De Morgan circuits (`L_{n,s} = (s + 1)(7 + ⌈log₂(n + s)⌉)` bits, matching
`[CHR23, Section 2.3]`, `ECCC_4_4_2024.tex:692-694`) and relativized `A`-oracle circuits
(`L^{rel}_{n,s} = 4(3s + 1) + (s + 1)⌈log₂(n + s)⌉` bits), together with bounded-resource
execution invariants for hardware realization in `TruthTableGenerator.lean`.

## Main definitions

* `StackOp`, `encodeStackOp4`, `decodeStackOp4`, `encodeStackOp3`, `decodeStackOp3`:
  stack-machine instruction set and 4-bit / 3-bit opcode codings.
* `stackPlainSteps`, `stackPlainLen`, `stackOracleSteps`, `stackOracleLen`: step counts
  and input bit-lengths of the plain and relativized truth-table generators.
* `StackMachineState`, `execStackOp`, `execStackOps`: abstract stack-machine state and
  operational semantics relative to an oracle `A`.
* `StackStepSafe`, `ExecSafe`: bounded-resource invariants (`stack`, `mPtr`, `aPtr`, `qBuf`)
  guaranteed at every step of any compiled program.

## Main results

* `exists_oracle_stack_program`: every `A`-oracle circuit `C : {0,1}^n → {0,1}` of
  wire-weighted size at most `s` compiles to a length-`3s + 1` stack program with `s + 1`
  addresses in `[0, n + s)` satisfying `ExecSafe` at every step.
* `exists_plain_stack_program`: every plain De Morgan circuit `C : {0,1}^n → {0,1}` of
  size at most `s` compiles to a length-`2s + 1` plain stack program (fitting inside
  `stackPlainLen n s = (s + 1) * (7 + Nat.clog 2 (n + s))` bits).
* `stackOracleLen_lt_two_pow`, `stackPlainLen_lt_two_pow`: for `n ≥ 2 ^ 16` and
  `s = 2 ^ n / n`, both description lengths are strictly less than `2 ^ n`.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Stack-Machine Instructions and Bit Codings -/

/-- Instruction set for the Frandsen–Miltersen stack machine, extended with two
micro-instructions (`qarg`, `qcall`) to support arbitrary-arity oracle gates. -/
inductive StackOp where
  | nop | load | constFalse | constTrue | not | and | or | qarg | qcall
  deriving DecidableEq

/-- Whether an instruction belongs to the plain (non-oracle) De Morgan subset. -/
@[expose] def StackOp.isPlain : StackOp → Bool
  | .qarg | .qcall => false
  | _ => true

/-- Equation for `StackOp.isPlain`. -/
theorem StackOp.isPlain_eq (op : StackOp) :
    op.isPlain = match op with | .qarg | .qcall => false | _ => true := rfl

/-- 4-bit encoding of `StackOp` (`b3` MSB to `b0` LSB). -/
@[expose] def encodeStackOp4 : StackOp → Fin 4 → Bool
  | .nop, i => ![false, false, false, false] i
  | .load, i => ![true, false, false, false] i
  | .constFalse, i => ![false, true, false, false] i
  | .constTrue, i => ![true, true, false, false] i
  | .not, i => ![false, false, true, false] i
  | .and, i => ![true, false, true, false] i
  | .or, i => ![false, true, true, false] i
  | .qarg, i => ![false, false, false, true] i
  | .qcall, i => ![true, false, false, true] i

/-- 4-bit decoder for `StackOp` (unassigned bit patterns decode to `.nop`). -/
@[expose] def decodeStackOp4 (b0 b1 b2 b3 : Bool) : StackOp :=
  match b3, b2, b1, b0 with
  | false, false, false, true => .load | false, false, true, false => .constFalse
  | false, false, true, true => .constTrue | false, true, false, false => .not
  | false, true, false, true => .and | false, true, true, false => .or
  | true, false, false, false => .qarg | true, false, false, true => .qcall
  | _, _, _, _ => .nop

/-- `decodeStackOp4` inverts `encodeStackOp4` on all instructions. -/
theorem decodeStackOp4_encodeStackOp4 (op : StackOp) :
    decodeStackOp4 (encodeStackOp4 op 0) (encodeStackOp4 op 1)
      (encodeStackOp4 op 2) (encodeStackOp4 op 3) = op := by
  cases op <;> rfl

/-- 3-bit encoding of plain `StackOp` instructions. -/
@[expose] def encodeStackOp3 : StackOp → Fin 3 → Bool
  | .load, i => ![true, false, false] i | .constFalse, i => ![false, true, false] i
  | .constTrue, i => ![true, true, false] i | .not, i => ![false, false, true] i
  | .and, i => ![true, false, true] i | .or, i => ![false, true, true] i
  | _, i => ![false, false, false] i

/-- 3-bit decoder for plain `StackOp` instructions. -/
@[expose] def decodeStackOp3 (b0 b1 b2 : Bool) : StackOp :=
  match b2, b1, b0 with
  | false, false, true => .load | false, true, false => .constFalse
  | false, true, true => .constTrue | true, false, false => .not
  | true, false, true => .and | true, true, false => .or
  | _, _, _ => .nop

/-- `decodeStackOp3` inverts `encodeStackOp3` on all plain instructions. -/
theorem decodeStackOp3_encodeStackOp3 {op : StackOp} (h : op.isPlain = true) :
    decodeStackOp3 (encodeStackOp3 op 0) (encodeStackOp3 op 1) (encodeStackOp3 op 2) = op := by
  cases op <;> simp [StackOp.isPlain] at h <;> rfl

/-- Number of execution steps for a plain De Morgan stack program of circuit size `s`. -/
@[expose] def stackPlainSteps (s : ℕ) : ℕ := 2 * s + 1

/-- Closed formula for `stackPlainSteps`. -/
theorem stackPlainSteps_eq (s : ℕ) : stackPlainSteps s = 2 * s + 1 := rfl

/-- Bit length `L_{n,s} = (s + 1)(7 + ⌈log₂(n + s)⌉)` of a plain De Morgan stack program
(`ECCC_4_4_2024.tex:692-694`). -/
@[expose] def stackPlainLen (n s : ℕ) : ℕ := (s + 1) * (7 + Nat.clog 2 (n + s))

/-- Closed formula for `stackPlainLen`. -/
theorem stackPlainLen_eq (n s : ℕ) :
    stackPlainLen n s = (s + 1) * (7 + Nat.clog 2 (n + s)) := rfl

/-- Number of execution steps for an oracle-circuit stack program of size `s`. -/
@[expose] def stackOracleSteps (s : ℕ) : ℕ := 3 * s + 1

/-- Closed formula for `stackOracleSteps`. -/
theorem stackOracleSteps_eq (s : ℕ) : stackOracleSteps s = 3 * s + 1 := rfl

/-- Bit length of a relativized oracle-circuit stack program of size `s`. -/
@[expose] def stackOracleLen (n s : ℕ) : ℕ :=
  (3 * s + 1) * 4 + (s + 1) * Nat.clog 2 (n + s)

/-- Closed formula for `stackOracleLen`. -/
theorem stackOracleLen_eq (n s : ℕ) :
    stackOracleLen n s = (3 * s + 1) * 4 + (s + 1) * Nat.clog 2 (n + s) := rfl

/-- The active opcode+address bit prefix of a plain stack program fits inside
`stackPlainLen n s`. -/
theorem stackPlainActive_le_stackPlainLen (n s : ℕ) :
    stackPlainSteps s * 3 + (s + 1) * Nat.clog 2 (n + s) ≤ stackPlainLen n s := by
  unfold stackPlainSteps stackPlainLen
  nlinarith

/-- Two natural numbers `< 2 ^ b` agree iff their first `b` bits agree. -/
theorem eq_iff_forall_testBit_lt {b x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    (∀ k : Fin b, x.testBit k.val = y.testBit k.val) ↔ x = y := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun k => ?_, fun h k => by rw [h]⟩
  by_cases hk : k < b
  · exact h ⟨k, hk⟩
  · have h2 : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy h2)]

/-! ### Abstract Stack-Machine Semantics -/

/-- State of the stack machine during evaluation on a fixed input `x : Fin n → Bool`. -/
@[ext] structure StackMachineState where
  /-- Operand stack, with top of stack at index `0`. -/
  stack : List Bool
  /-- Random-access memory of length `n + s` storing inputs `x` and computed gates. -/
  mem : List Bool
  /-- Next free gate slot in `[0, s]`. -/
  mPtr : ℕ
  /-- Next unread address index in `[0, s + 1]`. -/
  aPtr : ℕ
  /-- Accumulated query bits for the pending oracle gate. -/
  qBuf : List Bool

/-- Initial stack-machine state on input `x : Fin n → Bool` with `s` empty gate slots. -/
@[expose, simps] def StackMachineState.init (n s : ℕ) (x : Fin n → Bool) : StackMachineState where
  stack := []
  mem := List.ofFn x ++ List.replicate s false
  mPtr := 0
  aPtr := 0
  qBuf := []

/-- Execute one `StackOp` against oracle `A` and address lookup function `addrs`. -/
@[expose] noncomputable def execStackOp (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (op : StackOp) (st : StackMachineState) : StackMachineState :=
  match op with
  | .nop => st
  | .load =>
    { st with stack := st.mem.getD (addrs st.aPtr) false :: st.stack, aPtr := st.aPtr + 1 }
  | .constFalse =>
    { st with stack := false :: st.stack, mem := st.mem.set (n + st.mPtr) false, mPtr :=
      st.mPtr + 1 }
  | .constTrue =>
    { st with stack := true :: st.stack, mem := st.mem.set (n + st.mPtr) true, mPtr := st.mPtr + 1 }
  | .not =>
    let v := !(st.stack.headD false)
    { st with stack := v :: st.stack.tail, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1 }
  | .and =>
    let v := st.stack.getD 1 false && st.stack.getD 0 false
    { st with stack := v :: st.stack.drop 2, mem := st.mem.set (n + st.mPtr) v, mPtr :=
      st.mPtr + 1 }
  | .or =>
    let v := st.stack.getD 1 false || st.stack.getD 0 false
    { st with stack := v :: st.stack.drop 2, mem := st.mem.set (n + st.mPtr) v, mPtr :=
      st.mPtr + 1 }
  | .qarg =>
    { st with stack := st.stack.tail, qBuf := st.qBuf ++ [st.stack.headD false] }
  | .qcall =>
    let v := A.slice st.qBuf.length (fun i => st.qBuf[i.val])
    { st with
      stack := v :: st.stack, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1, qBuf := [] }

/-- One-step reduction equation for `execStackOp`. -/
theorem execStackOp_eq (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (op : StackOp) (st : StackMachineState) :
    execStackOp A n addrs op st = (match op with
    | .nop => st
    | .load =>
      { st with stack := st.mem.getD (addrs st.aPtr) false :: st.stack, aPtr := st.aPtr + 1 }
    | .constFalse => { st with
        stack := false :: st.stack, mem := st.mem.set (n + st.mPtr) false, mPtr := st.mPtr + 1 }
    | .constTrue => { st with
        stack := true :: st.stack, mem := st.mem.set (n + st.mPtr) true, mPtr := st.mPtr + 1 }
    | .not => let v := !(st.stack.headD false); { st with
        stack := v :: st.stack.tail, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1 }
    | .and => let v := st.stack.getD 1 false && st.stack.getD 0 false; { st with
        stack := v :: st.stack.drop 2, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1 }
    | .or => let v := st.stack.getD 1 false || st.stack.getD 0 false; { st with
        stack := v :: st.stack.drop 2, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1 }
    | .qarg => { st with stack := st.stack.tail, qBuf := st.qBuf ++ [st.stack.headD false] }
    | .qcall => let v := A.slice st.qBuf.length (fun i => st.qBuf[i.val]); { st with
        stack := v :: st.stack, mem := st.mem.set (n + st.mPtr) v, mPtr := st.mPtr + 1,
        qBuf := [] }) := rfl

/-- Execute a sequence of stack instructions from left to right. -/
@[expose] noncomputable def execStackOps (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (ops : List StackOp) (st : StackMachineState) : StackMachineState :=
  ops.foldl (fun s op => execStackOp A n addrs op s) st

@[simp] theorem execStackOps_nil (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (st : StackMachineState) : execStackOps A n addrs [] st = st := rfl

@[simp] theorem execStackOps_cons (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (op : StackOp) (ops : List StackOp) (st : StackMachineState) :
    execStackOps A n addrs (op :: ops) st =
      execStackOps A n addrs ops (execStackOp A n addrs op st) := rfl

theorem execStackOps_append (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (ops₁ ops₂ : List StackOp) (st : StackMachineState) :
    execStackOps A n addrs (ops₁ ++ ops₂) st =
      execStackOps A n addrs ops₂ (execStackOps A n addrs ops₁ st) :=
  List.foldl_append

theorem execStackOps_replicate_nop (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (k : ℕ) (st : StackMachineState) :
    execStackOps A n addrs (List.replicate k .nop) st = st := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, execStackOp, ih]

/-- Hardware safety bounds for executing `op` in state `st` with stack capacity `W` and
size parameter `s`: ensures no pointer or register overflows the fixed-width circuit. -/
@[expose] def StackStepSafe (W s : ℕ) (op : StackOp) (st : StackMachineState) : Prop :=
  st.stack.length ≤ W ∧
  st.mPtr ≤ s ∧
  st.aPtr ≤ s + 1 ∧
  st.qBuf.length ≤ s ∧
  (op = .load → st.aPtr < s + 1 ∧ st.stack.length < W) ∧
  ((op = .constFalse ∨ op = .constTrue) → st.mPtr < s ∧ st.stack.length < W) ∧
  ((op = .not ∨ op = .and ∨ op = .or) → st.mPtr < s) ∧
  (op = .qarg → st.qBuf.length < s) ∧
  (op = .qcall → st.mPtr < s ∧ st.stack.length < W)

/-- All intermediate states along `ops` satisfy `StackStepSafe W s` before each step. -/
@[expose] def ExecSafe (A : Language Bool) (n W s : ℕ) (addrs : ℕ → ℕ) :
    List StackOp → StackMachineState → Prop
  | [], st => st.stack.length ≤ W ∧ st.mPtr ≤ s ∧ st.aPtr ≤ s + 1 ∧ st.qBuf.length ≤ s
  | op :: ops, st =>
    StackStepSafe W s op st ∧ ExecSafe A n W s addrs ops (execStackOp A n addrs op st)

private theorem execSafe_append {A : Language Bool} {n W s : ℕ} {addrs : ℕ → ℕ}
    {ops₁ ops₂ : List StackOp} {st : StackMachineState}
    (h1 : ExecSafe A n W s addrs ops₁ st)
    (h2 : ExecSafe A n W s addrs ops₂ (execStackOps A n addrs ops₁ st)) :
    ExecSafe A n W s addrs (ops₁ ++ ops₂) st := by
  induction ops₁ generalizing st with
  | nil => exact h2
  | cons op rest ih =>
    exact ⟨h1.1, ih h1.2 h2⟩

private theorem execSafe_replicate_nop {A : Language Bool} {n W s : ℕ} {addrs : ℕ → ℕ}
    (k : ℕ) {st : StackMachineState}
    (h : st.stack.length ≤ W ∧ st.mPtr ≤ s ∧ st.aPtr ≤ s + 1 ∧ st.qBuf.length ≤ s) :
    ExecSafe A n W s addrs (List.replicate k .nop) st := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_, ?_, ?_, ?_⟩, ih⟩ <;> simp

/-! ### DFS Post-Order Compiler -/

/-- Mutable compiler state during DFS post-order traversal of a circuit with `g` gates. -/
private structure CompState (g : ℕ) where
  slot : Fin g → Option ℕ
  nextSlot : ℕ
  ops : List StackOp
  addrs : List ℕ

private def CompState.empty (g : ℕ) : CompState g where
  slot := fun _ => none
  nextSlot := 0
  ops := []
  addrs := []

private def visitedSet {g : ℕ} (cs : CompState g) : Finset (Fin g) :=
  Finset.univ.filter fun k => (cs.slot k).isSome

private def loadCount (ops : List StackOp) : ℕ :=
  ops.count .load

private def nonLoadCount (ops : List StackOp) : ℕ :=
  ops.countP fun op => op != .load && op != .nop

private theorem loadCount_append (l₁ l₂ : List StackOp) :
    loadCount (l₁ ++ l₂) = loadCount l₁ + loadCount l₂ := by
  simp [loadCount, List.count_append]

private theorem nonLoadCount_append (l₁ l₂ : List StackOp) :
    nonLoadCount (l₁ ++ l₂) = nonLoadCount l₁ + nonLoadCount l₂ := by
  simp [nonLoadCount, List.countP_append]

private theorem length_eq_loadCount_add_nonLoadCount {ops : List StackOp}
    (hno : ∀ op ∈ ops, op ≠ .nop) :
    ops.length = loadCount ops + nonLoadCount ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have h1 : op ≠ .nop := hno op (by simp)
    have h2 : rest.length = loadCount rest + nonLoadCount rest :=
      ih fun o ho => hno o (by simp [ho])
    cases op <;> simp_all [loadCount, nonLoadCount] <;> omega

/-- Emit a single `.load` instruction with address `a`. -/
private def emitLoad {g : ℕ} (a : ℕ) (cs : CompState g) : CompState g :=
  { cs with ops := cs.ops ++ [.load], addrs := cs.addrs ++ [a] }

private theorem visitedSet_emitLoad {g : ℕ} (a : ℕ) (cs : CompState g) :
    visitedSet (emitLoad a cs) = visitedSet cs := rfl

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getElem?_eq_getElem hi]

private theorem list_getD_eq_default {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : l.length ≤ i) : l.getD i d = d := by
  simp [List.getElem?_eq_none hi]

/-- Gate micro-instructions emitted for an `OracleOp`. -/
private def gateOps : OracleOp → List StackOp
  | .base (.const false) => [.constFalse]
  | .base (.const true) => [.constTrue]
  | .base .not => [.not]
  | .base .and => [.and]
  | .base .or => [.or]
  | .query q => List.replicate q .qarg ++ [.qcall]

/-- Emit gate instructions for gate `k` (after its children have been compiled onto the stack)
and assign `k` to `cs.nextSlot`. -/
private def emitGate {g : ℕ} (k : Fin g) (op : OracleOp) (cs : CompState g) : CompState g :=
  { slot := fun j => if j = k then some cs.nextSlot else cs.slot j
    nextSlot := cs.nextSlot + 1
    ops := cs.ops ++ gateOps op
    addrs := cs.addrs }

/-- Compile all child wires of an operation `op` onto the operand stack in order. -/
private def compileChildren {n g : ℕ} {P : Wire n g → Prop}
    (step : ∀ (w : Wire n g), P w → CompState g → CompState g)
    (op : OracleOp) (ws : Fin (oracleSignature.Arity op) → Wire n g)
    (hws : ∀ a, P (ws a)) (cs : CompState g) : CompState g :=
  match op with
  | .base (.const _) => cs
  | .base .not => step (ws ⟨0, by decide⟩) (hws _) cs
  | .base .and | .base .or =>
    let cs1 := step (ws ⟨0, by decide⟩) (hws _) cs
    step (ws ⟨1, by decide⟩) (hws _) cs1
  | .query q =>
    (List.finRange q).reverse.foldl (fun acc a => step (ws a) (hws a) acc) cs

/-- Structural-recursion DFS post-order compiler bounded by wire depth `d`. -/
private def compileWireAux {n : ℕ} (C : Circuit oracleSignature n 1) :
    ∀ (d : ℕ) (w : Wire n C.size), C.program.wireDepths w ≤ d → CompState C.size → CompState C.size
  | 0, .input i, _, cs => emitLoad i.val cs
  | 0, .gate k, hd, _ =>
    False.elim (by have := C.program.depths_pos k; simp at hd; omega)
  | _ + 1, .input i, _, cs => emitLoad i.val cs
  | d + 1, .gate k, hd, cs =>
    match cs.slot k with
    | some j => emitLoad (n + j) cs
    | none =>
      let line := C.program.lines k
      let csAfterChildren :=
        compileChildren (compileWireAux C d) line.op line.wires
          (fun a => by
            have hlt := C.program.wireDepths_lines_lt k a
            simp only [Program.wireDepths_gateWire] at hd
            change C.program.wireDepths ((C.program.lines k).wires a) ≤ d
            omega)
          cs
      emitGate k line.op csAfterChildren

/-- Compiler invariant holding throughout DFS post-order traversal. -/
private structure CompInv {n : ℕ} (C : Circuit oracleSignature n 1)
    (cs : CompState C.size) : Prop where
  slot_lt : ∀ k j, cs.slot k = some j → j < cs.nextSlot
  nextSlot_eq : cs.nextSlot = (visitedSet cs).card
  addrs_len : cs.addrs.length = loadCount cs.ops
  addrs_lt : ∀ a ∈ cs.addrs, a < n + cs.nextSlot
  no_nop : ∀ op ∈ cs.ops, op ≠ .nop
  nonLoad_le : nonLoadCount cs.ops ≤
    2 * ∑ k ∈ visitedSet cs, oracleGateCost (C.program.lines k).op
  plain_preserved : (∀ k : Fin C.size, ∃ b, (C.program.lines k).op = .base b) →
    (∀ op ∈ cs.ops, op.isPlain = true) ∧
    nonLoadCount cs.ops ≤ (visitedSet cs).card

/-- Execution invariant coupling an abstract `StackMachineState` with `CompState` on input `x`. -/
private structure ExecInv (A : Language Bool) {n : ℕ} (C : Circuit oracleSignature n 1)
    (s : ℕ) (x : Fin n → Bool) (cs : CompState C.size) (st : StackMachineState) : Prop where
  mem_len : st.mem.length = n + s
  mem_inputs : ∀ i : Fin n, st.mem.getD i.val false = x i
  mem_gates : ∀ k j, cs.slot k = some j →
    st.mem.getD (n + j) false = C.program.eval (oracleInterpretation A) x k
  mPtr_eq : st.mPtr = cs.nextSlot
  aPtr_eq : st.aPtr = cs.addrs.length
  qBuf_empty : st.qBuf = []

private theorem visitedSet_card_le {g : ℕ} (cs : CompState g) : (visitedSet cs).card ≤ g := by
  calc (visitedSet cs).card ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_univ _
    _ = g := Fintype.card_fin g

private theorem sum_oracleGateCost_le {n : ℕ} (C : Circuit oracleSignature n 1)
    (S : Finset (Fin C.size)) :
    ∑ k ∈ S, oracleGateCost (C.program.lines k).op ≤ oracleCircuitSize C := by
  rw [oracleCircuitSize_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem getD_set_eq {l : List Bool} {val : Bool} {i j : ℕ} (hi : i < l.length) :
    (l.set i val).getD j false = if j = i then val else l.getD j false := by
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    rw [list_getD_eq_getElem (l.set j val) j false (by simp [hi]), List.getElem_set_self]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < l.length
    · rw [list_getD_eq_getElem _ _ _ (by simp [hj]), list_getD_eq_getElem _ _ _ hj,
        List.getElem_set_ne (Ne.symm hji)]
    · rw [list_getD_eq_default _ _ _ (by simp; omega), list_getD_eq_default _ _ _ (by omega)]

private theorem sdiff_union_sdiff {α : Type*} [DecidableEq α] {S₁ S₂ S₃ : Finset α}
    (h12 : S₁ ⊆ S₂) (h23 : S₂ ⊆ S₃) :
    S₃ \ S₁ = (S₂ \ S₁) ∪ (S₃ \ S₂) ∧ Disjoint (S₂ \ S₁) (S₃ \ S₂) := by
  refine ⟨by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1

private theorem execStackOps_qarg (A : Language Bool) (n : ℕ) (addrs : ℕ → ℕ)
    (args rest : List Bool) (mem : List Bool) (mPtr aPtr : ℕ) (qBuf : List Bool) :
    execStackOps A n addrs (List.replicate args.length .qarg)
      ⟨args ++ rest, mem, mPtr, aPtr, qBuf⟩ =
    ⟨rest, mem, mPtr, aPtr, qBuf ++ args⟩ := by
  induction args generalizing qBuf with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, execStackOps_cons, List.cons_append,
      execStackOp, List.headD_cons, List.tail_cons]
    rw [ih (qBuf ++ [b]), List.append_assoc]
    rfl

private theorem execSafe_qarg {A : Language Bool} {n W s : ℕ} {addrs : ℕ → ℕ}
    (args rest : List Bool) (mem : List Bool) (mPtr aPtr : ℕ) (qBuf : List Bool)
    (hS : (args ++ rest).length ≤ W) (hm : mPtr ≤ s) (ha : aPtr ≤ s + 1)
    (hq : qBuf.length + args.length ≤ s) :
    ExecSafe A n W s addrs (List.replicate args.length .qarg)
      ⟨args ++ rest, mem, mPtr, aPtr, qBuf⟩ := by
  induction args generalizing qBuf with
  | nil => exact ⟨hS, hm, ha, by simpa using hq⟩
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    simp only [List.length_cons, List.length_append] at hS hq
    refine ⟨⟨by simp; omega, hm, ha, by dsimp; omega, by simp, by simp, by simp,
      fun _ => by dsimp; omega, by simp⟩, ?_⟩
    simp only [execStackOp, List.headD_cons, List.tail_cons]
    exact ih (qBuf ++ [b]) (by simp; omega) (by simp; omega)

private theorem loadCount_gateOps (op : OracleOp) : loadCount (gateOps op) = 0 := by
  cases op with
  | base b => cases b with | const c => cases c <;> rfl | _ => rfl
  | query q =>
    simp only [gateOps, loadCount_append]
    have h1 : loadCount (List.replicate q .qarg) = 0 := by
      induction q with | zero => rfl | succ q ih => simpa [List.replicate_succ, loadCount] using ih
    rw [h1]; rfl

private theorem nonLoadCount_gateOps (op : OracleOp) :
    nonLoadCount (gateOps op) ≤ 2 * oracleGateCost op := by
  cases op with
  | base b => cases b with
    | const c => cases c <;> simp [gateOps, nonLoadCount]
    | _ => simp [gateOps, nonLoadCount]
  | query q =>
    simp only [gateOps, nonLoadCount_append, oracleGateCost_query]
    have h1 : nonLoadCount (List.replicate q .qarg) = q := by
      induction q with
      | zero => rfl | succ q ih => simpa [List.replicate_succ, nonLoadCount] using ih
    have h2 : nonLoadCount [.qcall] = 1 := rfl
    rw [h1, h2]; omega

private theorem no_nop_gateOps (op : OracleOp) : ∀ o ∈ gateOps op, o ≠ .nop := by
  cases op with
  | base b => cases b with | const c => cases c <;> simp [gateOps] | _ => simp [gateOps]
  | query q =>
    intro o ho
    simp only [gateOps, List.mem_append, List.mem_replicate, List.mem_singleton] at ho
    rcases ho with ⟨_, rfl⟩ | rfl <;> decide

/-- Helper for the `.load` step shared by `.input i` and already-visited `.gate k`. -/
private theorem emitLoad_spec {n : ℕ} (C : Circuit oracleSignature n 1) (s : ℕ)
    (hs : oracleCircuitSize C ≤ s) (cs : CompState C.size) (hinv : CompInv C cs)
    (a : ℕ) (ha : a < n + cs.nextSlot) :
    CompInv C (emitLoad a cs) ∧
    (∀ k j, cs.slot k = some j → (emitLoad a cs).slot k = some j) ∧
    visitedSet cs ⊆ visitedSet (emitLoad a cs) ∧
    (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
      (emitLoad a cs).addrs.length ≤ s + 1 →
      (∀ i < (emitLoad a cs).addrs.length, addrs i = (emitLoad a cs).addrs.getD i 0) →
      ExecInv A C s x cs st →
      let st' := execStackOps A n addrs [.load] st
      ExecInv A C s x (emitLoad a cs) st' ∧
      st'.stack = st.mem.getD a false :: st.stack ∧
      ∀ W, st.stack.length + 1 ≤ W → ExecSafe A n W s addrs [.load] st) := by
  have hCsize : C.size ≤ s := (size_le_oracleCircuitSize C).trans hs
  have hInv' : CompInv C (emitLoad a cs) := by
    refine ⟨hinv.slot_lt, hinv.nextSlot_eq,
      by simp [emitLoad, hinv.addrs_len, loadCount],
      fun b hb => ?_, fun op hop => ?_,
      by rw [visitedSet_emitLoad]; simpa [emitLoad, nonLoadCount_append, nonLoadCount] using
        hinv.nonLoad_le,
      fun hpl => ⟨fun op hop => ?_, by
        rw [visitedSet_emitLoad]
        simpa [emitLoad, nonLoadCount_append, nonLoadCount] using (hinv.plain_preserved hpl).2⟩⟩
    · simp only [emitLoad, List.mem_append, List.mem_singleton] at hb
      rcases hb with h1 | rfl
      · exact hinv.addrs_lt b h1
      · exact ha
    · simp only [emitLoad, List.mem_append, List.mem_singleton] at hop
      rcases hop with h1 | rfl
      · exact hinv.no_nop op h1
      · decide
    · simp only [emitLoad, List.mem_append, List.mem_singleton] at hop
      rcases hop with h1 | rfl
      · exact (hinv.plain_preserved hpl).1 op h1
      · rfl
  refine ⟨hInv', fun k j hk => hk, subset_rfl, fun A x addrs st hAddrLim haddrs hexec => ?_⟩
  have haddrEq : addrs st.aPtr = a := by
    rw [hexec.aPtr_eq, haddrs cs.addrs.length (by simp [emitLoad])]
    simp [emitLoad]
  have hmLe : st.mPtr ≤ s := by
    rw [hexec.mPtr_eq, hinv.nextSlot_eq]
    exact (visitedSet_card_le cs).trans hCsize
  have haLt : st.aPtr < s + 1 := by
    simp only [emitLoad, List.length_append, List.length_singleton] at hAddrLim
    rw [hexec.aPtr_eq]
    omega
  refine ⟨?_, ?_, fun W hW => ?_⟩
  · refine ⟨hexec.mem_len, hexec.mem_inputs, hexec.mem_gates, hexec.mPtr_eq, ?_, hexec.qBuf_empty⟩
    simp [execStackOps, execStackOp, emitLoad, hexec.aPtr_eq]
  · simp [execStackOps, execStackOp, haddrEq]
  · refine ⟨⟨by omega, hmLe, by omega, by simp [hexec.qBuf_empty],
      fun _ => ⟨haLt, by omega⟩, by simp, by simp, by simp, by simp⟩, ?_⟩
    refine ⟨by simp [execStackOp]; omega, hmLe, by simp [execStackOp]; omega,
      by simp [execStackOp, hexec.qBuf_empty]⟩

/-- Helper for `emitGate` on an unvisited gate `k` once all its child outputs sit on the stack. -/
private theorem emitGate_spec {n : ℕ} (C : Circuit oracleSignature n 1)
    (k : Fin C.size) (cs : CompState C.size)
    (hinv : CompInv C cs) (hnone : cs.slot k = none) :
    let line := C.program.lines k
    let cs' := emitGate k line.op cs
    CompInv C cs' ∧
    (∀ j m, cs.slot j = some m → cs'.slot j = some m) ∧
    visitedSet cs' = insert k (visitedSet cs) ∧
    k ∉ visitedSet cs := by
  have hnotMem : k ∉ visitedSet cs := by simp [visitedSet, hnone]
  have hvisEq : visitedSet (emitGate k (C.program.lines k).op cs) = insert k (visitedSet cs) := by
    ext j
    simp only [visitedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    change ((if j = k then some cs.nextSlot else cs.slot j).isSome = true) ↔
      j = k ∨ (cs.slot j).isSome = true
    by_cases hjk : j = k <;> simp [hjk]
  refine ⟨?_, fun j m hjm => ?_, hvisEq, hnotMem⟩
  · refine ⟨fun j m hjm => ?_, ?_, ?_, fun a ha => ?_, fun op hop => ?_, ?_, fun hpl => ?_⟩
    · simp only [emitGate] at hjm ⊢
      split_ifs at hjm with hjk
      · cases hjm; omega
      · exact Nat.lt_succ_of_lt (hinv.slot_lt j m hjm)
    · rw [hvisEq, Finset.card_insert_of_notMem hnotMem]
      simp only [emitGate, hinv.nextSlot_eq]
    · simp [emitGate, hinv.addrs_len, loadCount_append, loadCount_gateOps]
    · exact Nat.lt_succ_of_lt (hinv.addrs_lt a ha)
    · simp only [emitGate, List.mem_append] at hop
      rcases hop with h1 | h2
      · exact hinv.no_nop op h1
      · exact no_nop_gateOps _ op h2
    · rw [hvisEq, Finset.sum_insert hnotMem]
      simp only [emitGate, nonLoadCount_append]
      have h1 := hinv.nonLoad_le
      have h2 := nonLoadCount_gateOps (C.program.lines k).op
      omega
    · obtain ⟨b, hb⟩ := hpl k
      obtain ⟨hpl1, hpl2⟩ := hinv.plain_preserved hpl
      have hgatePlain : (∀ op ∈ gateOps (.base b), op.isPlain = true) ∧
          nonLoadCount (gateOps (.base b)) = 1 := by
        cases b with
        | const c => cases c <;> simp [gateOps, StackOp.isPlain, nonLoadCount]
        | not => simp [gateOps, StackOp.isPlain, nonLoadCount]
        | and => simp [gateOps, StackOp.isPlain, nonLoadCount]
        | or => simp [gateOps, StackOp.isPlain, nonLoadCount]
      refine ⟨fun op hop => ?_, ?_⟩
      · simp only [emitGate, List.mem_append] at hop
        rcases hop with h1 | h2
        · exact hpl1 op h1
        · rw [hb] at h2; exact hgatePlain.1 op h2
      · rw [hvisEq, Finset.card_insert_of_notMem hnotMem]
        simp only [emitGate, nonLoadCount_append, hb, hgatePlain.2]
        omega
  · simp only [emitGate]
    split_ifs with hjk
    · subst hjk; rw [hnone] at hjm; cases hjm
    · exact hjm

private theorem gateOps_ne_nil (op : OracleOp) : gateOps op ≠ [] := by
  cases op with
  | base b => cases b with | const c => cases c <;> simp [gateOps] | _ => simp [gateOps]
  | query q => simp [gateOps]

private theorem compileWireAux_ops_lt {n : ℕ} (C : Circuit oracleSignature n 1) :
    ∀ (d : ℕ) (w : Wire n C.size) (hd : C.program.wireDepths w ≤ d) (cs : CompState C.size),
      cs.ops.length < (compileWireAux C d w hd cs).ops.length := by
  intro d
  induction d with
  | zero =>
    intro w hd cs
    cases w with
    | input i => simp [compileWireAux, emitLoad]
    | gate k => exfalso; have := C.program.depths_pos k; simp at hd; omega
  | succ d ih =>
    intro w hd cs
    cases w with
    | input i => simp [compileWireAux, emitLoad]
    | gate k =>
      dsimp only [compileWireAux]
      cases cs.slot k with
      | some j => simp [emitLoad]
      | none =>
        have hmon : ∀ (st : CompState C.size), cs.ops.length ≤ st.ops.length →
            cs.ops.length < (emitGate k (C.program.lines k).op st).ops.length := fun st hst => by
          simp only [emitGate, List.length_append]
          have hne := List.length_pos_iff.mpr (gateOps_ne_nil (C.program.lines k).op)
          omega
        apply hmon
        have hch : ∀ (op : OracleOp) (ws : Fin (oracleSignature.Arity op) → Wire n C.size)
            (hws : ∀ a, C.program.wireDepths (ws a) ≤ d),
            cs.ops.length ≤ (compileChildren (compileWireAux C d) op ws hws cs).ops.length := by
          intro op ws hws
          cases op with
          | base b => cases b with
            | const _ => exact le_rfl
            | not => exact le_of_lt (ih _ _ cs)
            | and | or => exact le_of_lt ((ih _ _ cs).trans (ih _ _ _))
          | query q =>
            have hfl : ∀ (l : List (Fin q)) (st : CompState C.size),
                st.ops.length ≤ (l.foldl (fun acc a =>
                  compileWireAux C d (ws a) (hws a) acc) st).ops.length := by
              intro l
              induction l with
              | nil => intro st; exact le_rfl
              | cons a rest ihr => intro st; exact le_trans (le_of_lt (ih _ _ st)) (ihr _)
            exact hfl _ cs
        exact hch _ _ _

/-- Core inductive theorem for `compileWireAux`: tracks compiler invariants, cost/load bounds,
strictly-bounded depth of newly visited gates, and exact semantic execution on every input `x`. -/
private theorem compileWireAux_spec {n : ℕ} (C : Circuit oracleSignature n 1)
    (s : ℕ) (hs : oracleCircuitSize C ≤ s) :
    ∀ (d : ℕ) (w : Wire n C.size) (hd : C.program.wireDepths w ≤ d) (cs : CompState C.size),
      CompInv C cs →
      let cs' := compileWireAux C d w hd cs
      ∃ deltaOps deltaAddrs,
        cs'.ops = cs.ops ++ deltaOps ∧
        cs'.addrs = cs.addrs ++ deltaAddrs ∧
        CompInv C cs' ∧
        (∀ k j, cs.slot k = some j → cs'.slot k = some j) ∧
        visitedSet cs ⊆ visitedSet cs' ∧
        (∀ k ∈ visitedSet cs' \ visitedSet cs, C.program.depths k ≤ C.program.wireDepths w) ∧
        loadCount deltaOps ≤
          1 + ∑ k ∈ visitedSet cs' \ visitedSet cs, oracleGateCost (C.program.lines k).op ∧
        (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
          cs'.addrs.length ≤ s + 1 →
          (∀ i < cs'.addrs.length, addrs i = cs'.addrs.getD i 0) →
          ExecInv A C s x cs st →
          let st' := execStackOps A n addrs deltaOps st
          ExecInv A C s x cs' st' ∧
          st'.stack = Wire.elim x (C.program.eval (oracleInterpretation A) x) w :: st.stack ∧
          ∀ W, st.stack.length + deltaOps.length ≤ W →
            ExecSafe A n W s addrs deltaOps st) := by
  have hCsize : C.size ≤ s := (size_le_oracleCircuitSize C).trans hs
  intro d
  induction d with
  | zero =>
    intro w hd cs hinv
    cases w with
    | gate k =>
      exfalso; have := C.program.depths_pos k; simp at hd; omega
    | input i =>
      obtain ⟨hInv', hslot, hsub, hex⟩ := emitLoad_spec C s hs cs hinv i.val (by omega)
      refine ⟨[.load], [i.val], rfl, rfl, hInv', hslot, hsub,
        by simp [compileWireAux, visitedSet_emitLoad], by simp [loadCount],
        fun A x addrs st hAddrLim haddrs hexec => ?_⟩
      obtain ⟨hEx', hSt, hSafe⟩ := hex A x addrs st hAddrLim haddrs hexec
      exact ⟨hEx', by rw [hSt, Wire.elim, hexec.mem_inputs i],
        fun W hW => hSafe W (by simpa using hW)⟩
  | succ d ih =>
    intro w hd cs hinv
    cases w with
    | input i =>
      obtain ⟨hInv', hslot, hsub, hex⟩ := emitLoad_spec C s hs cs hinv i.val (by omega)
      refine ⟨[.load], [i.val], rfl, rfl, hInv', hslot, hsub,
        by simp [compileWireAux, visitedSet_emitLoad], by simp [loadCount],
        fun A x addrs st hAddrLim haddrs hexec => ?_⟩
      obtain ⟨hEx', hSt, hSafe⟩ := hex A x addrs st hAddrLim haddrs hexec
      exact ⟨hEx', by rw [hSt, Wire.elim, hexec.mem_inputs i],
        fun W hW => hSafe W (by simpa using hW)⟩
    | gate k =>
      dsimp only [compileWireAux]
      cases hslotK : cs.slot k with
      | some j =>
        have hjLt : j < cs.nextSlot := hinv.slot_lt k j hslotK
        obtain ⟨hInv', hslot, hsub, hex⟩ := emitLoad_spec C s hs cs hinv (n + j) (by omega)
        refine ⟨[.load], [n + j], rfl, rfl, hInv', hslot, hsub,
          by simp [visitedSet_emitLoad], by simp [loadCount],
          fun A x addrs st hAddrLim haddrs hexec => ?_⟩
        obtain ⟨hEx', hSt, hSafe⟩ := hex A x addrs st hAddrLim haddrs hexec
        exact ⟨hEx', by rw [hSt, Wire.elim, hexec.mem_gates k j hslotK],
          fun W hW => hSafe W (by simpa using hW)⟩
      | none =>
        set line := C.program.lines k with hlineDef
        -- Helper to finalize a gate after compiling children into `cs1`
        have hfinish : ∀ (cs1 : CompState C.size) (chOps : List StackOp) (chAddrs : List ℕ),
            cs1.ops = cs.ops ++ chOps →
            cs1.addrs = cs.addrs ++ chAddrs →
            CompInv C cs1 →
            (∀ j m, cs.slot j = some m → cs1.slot j = some m) →
            visitedSet cs ⊆ visitedSet cs1 →
            (∀ j ∈ visitedSet cs1 \ visitedSet cs, C.program.depths j < C.program.depths k) →
            loadCount chOps ≤
              1 + oracleGateCost line.op +
                ∑ j ∈ visitedSet cs1 \ visitedSet cs, oracleGateCost (C.program.lines j).op →
            (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
              cs1.addrs.length ≤ s + 1 →
              (∀ i < cs1.addrs.length, addrs i = cs1.addrs.getD i 0) →
              ExecInv A C s x cs st →
              let st1 := execStackOps A n addrs chOps st
              let st2 := execStackOps A n addrs (gateOps line.op) st1
              ExecInv A C s x (emitGate k line.op cs1) st2 ∧
              st2.stack = C.program.eval (oracleInterpretation A) x k :: st.stack ∧
              ∀ W, st.stack.length + (chOps ++ gateOps line.op).length ≤ W →
                ExecSafe A n W s addrs (chOps ++ gateOps line.op) st) →
            let cs' := emitGate k line.op cs1
            ∃ deltaOps deltaAddrs,
              cs'.ops = cs.ops ++ deltaOps ∧
              cs'.addrs = cs.addrs ++ deltaAddrs ∧
              CompInv C cs' ∧
              (∀ j m, cs.slot j = some m → cs'.slot j = some m) ∧
              visitedSet cs ⊆ visitedSet cs' ∧
              (∀ j ∈ visitedSet cs' \ visitedSet cs,
                C.program.depths j ≤ C.program.wireDepths (.gate k)) ∧
              loadCount deltaOps ≤
                1 + ∑ j ∈ visitedSet cs' \ visitedSet cs,
                  oracleGateCost (C.program.lines j).op ∧
              (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
                cs'.addrs.length ≤ s + 1 →
                (∀ i < cs'.addrs.length, addrs i = cs'.addrs.getD i 0) →
                ExecInv A C s x cs st →
                let st' := execStackOps A n addrs deltaOps st
                ExecInv A C s x cs' st' ∧
                st'.stack =
                  Wire.elim x (C.program.eval (oracleInterpretation A) x) (.gate k) :: st.stack ∧
                ∀ W, st.stack.length + deltaOps.length ≤ W →
                  ExecSafe A n W s addrs deltaOps st) := by
          intro cs1 chOps chAddrs hchOps hchAddrs hinv1 hslot1 hsub1 hdep1 hloads1 hex1
          have hnone1 : cs1.slot k = none := by
            cases hsk : cs1.slot k with
            | none => rfl
            | some m =>
              exfalso
              have hkMem : k ∈ visitedSet cs1 \ visitedSet cs := by
                simp [visitedSet, hsk, hslotK]
              exact Nat.lt_irrefl _ (hdep1 k hkMem)
          obtain ⟨hInv2, hslot2, hvis2, hnotMem1⟩ := emitGate_spec C k cs1 hinv1 hnone1
          have hvis2' : visitedSet (emitGate k line.op cs1) = insert k (visitedSet cs1) := hvis2
          have hsdiff2 : visitedSet (emitGate k line.op cs1) \ visitedSet cs =
              insert k (visitedSet cs1 \ visitedSet cs) := by
            ext j
            rw [Finset.mem_sdiff, hvis2', Finset.mem_insert, Finset.mem_insert, Finset.mem_sdiff]
            constructor
            · rintro ⟨rfl | hj1, hj0⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hj1, hj0⟩
            · rintro (rfl | ⟨hj1, hj0⟩)
              · exact ⟨Or.inl rfl, by simp [visitedSet, hslotK]⟩
              · exact ⟨Or.inr hj1, hj0⟩
          have hkNotSdiff : k ∉ visitedSet cs1 \ visitedSet cs := by
            intro h; exact hnotMem1 (Finset.mem_sdiff.mp h).1
          refine ⟨chOps ++ gateOps line.op, chAddrs,
            by simp [emitGate, hchOps, List.append_assoc], hchAddrs, hInv2,
            fun j m hjm => hslot2 j m (hslot1 j m hjm),
            hsub1.trans (by rw [hvis2']; exact Finset.subset_insert k _),
            fun j hj => ?_, ?_, fun A x addrs st hAL haddrs hexec => ?_⟩
          · rw [hsdiff2, Finset.mem_insert] at hj
            rcases hj with rfl | hj1
            · simp [Program.wireDepths_gateWire]
            · exact le_of_lt (hdep1 j hj1)
          · rw [loadCount_append, loadCount_gateOps, Nat.add_zero, hsdiff2,
              Finset.sum_insert hkNotSdiff, ← hlineDef]
            omega
          · obtain ⟨hEx2, hSt2, hSafe2⟩ := hex1 A x addrs st hAL haddrs hexec
            refine ⟨by simpa [execStackOps_append] using hEx2,
              by simpa [execStackOps_append, Wire.elim] using hSt2, hSafe2⟩
        have hmPtrLt : ∀ (cs1 : CompState C.size), CompInv C cs1 → cs1.slot k = none →
            cs1.nextSlot < s := by
          intro cs1 hinv1 hnone1
          rw [hinv1.nextSlot_eq]
          have hnotMem : k ∉ visitedSet cs1 := by simp [visitedSet, hnone1]
          have hlt : (visitedSet cs1).card < (insert k (visitedSet cs1)).card := by
            rw [Finset.card_insert_of_notMem hnotMem]; omega
          have hle : (insert k (visitedSet cs1)).card ≤ C.size :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          omega
        have hwriteExecInv : ∀ (op' : OracleOp) (A : Language Bool) (x : Fin n → Bool)
            (cs1 : CompState C.size) (st1 : StackMachineState) (newStack : List Bool),
            CompInv C cs1 → cs1.slot k = none → ExecInv A C s x cs1 st1 →
            ExecInv A C s x (emitGate k op' cs1)
              ⟨newStack, st1.mem.set (n + st1.mPtr) (C.program.eval (oracleInterpretation A) x k),
                st1.mPtr + 1, st1.aPtr, []⟩ := by
          intro op' A x cs1 st1 newStack hinv1 hnone1 hex1
          have hmLt : st1.mPtr < s := hex1.mPtr_eq ▸ hmPtrLt cs1 hinv1 hnone1
          have hidxLt : n + st1.mPtr < st1.mem.length := by rw [hex1.mem_len]; omega
          refine ⟨by simp [hex1.mem_len], fun i => ?_, fun j m hjm => ?_,
            by simp [emitGate, hex1.mPtr_eq], hex1.aPtr_eq, rfl⟩
          · rw [getD_set_eq hidxLt]
            have hne : i.val ≠ n + st1.mPtr := by omega
            simp only [hne, ↓reduceIte]
            exact hex1.mem_inputs i
          · simp only [emitGate] at hjm
            split_ifs at hjm with hjk
            · subst hjk; cases hjm; rw [getD_set_eq hidxLt, hex1.mPtr_eq]; simp
            · have hmLt2 : m < cs1.nextSlot := hinv1.slot_lt j m hjm
              rw [getD_set_eq hidxLt]
              have hne : n + m ≠ n + st1.mPtr := by rw [hex1.mPtr_eq]; omega
              simp only [hne, ↓reduceIte]
              exact hex1.mem_gates j m hjm
        suffices hmain : ∀ (op : OracleOp) (ws : Fin (oracleSignature.Arity op) → Wire n C.size)
            (hws : ∀ a, C.program.wireDepths (ws a) ≤ d)
            (hlineEq : C.program.lines k = ⟨op, ws⟩),
            let cs1 := compileChildren (compileWireAux C d) op ws hws cs
            ∃ chOps chAddrs,
              cs1.ops = cs.ops ++ chOps ∧
              cs1.addrs = cs.addrs ++ chAddrs ∧
              CompInv C cs1 ∧
              (∀ j m, cs.slot j = some m → cs1.slot j = some m) ∧
              visitedSet cs ⊆ visitedSet cs1 ∧
              (∀ j ∈ visitedSet cs1 \ visitedSet cs, C.program.depths j < C.program.depths k) ∧
              loadCount chOps ≤
                1 + oracleGateCost op +
                  ∑ j ∈ visitedSet cs1 \ visitedSet cs, oracleGateCost (C.program.lines j).op ∧
              (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
                cs1.addrs.length ≤ s + 1 →
                (∀ i < cs1.addrs.length, addrs i = cs1.addrs.getD i 0) →
                ExecInv A C s x cs st →
                let st1 := execStackOps A n addrs chOps st
                let st2 := execStackOps A n addrs (gateOps op) st1
                ExecInv A C s x (emitGate k op cs1) st2 ∧
                st2.stack = C.program.eval (oracleInterpretation A) x k :: st.stack ∧
                ∀ W, st.stack.length + (chOps ++ gateOps op).length ≤ W →
                  ExecSafe A n W s addrs (chOps ++ gateOps op) st) by
          obtain ⟨chOps, chAddrs, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            hmain line.op line.wires _ (by rw [← hlineDef])
          exact hfinish _ chOps chAddrs h1 h2 h3 h4 h5 h6 h7 h8
        intro op ws hws hlineEq
        have hltWs : ∀ a, C.program.wireDepths (ws a) < C.program.depths k := fun a => by
          have h := C.program.wireDepths_lines_lt k
          rw [hlineEq] at h
          exact h a
        have hchild : ∀ (a : Fin (oracleSignature.Arity op)) (st0 : CompState C.size),
            CompInv C st0 →
            let st1 := compileWireAux C d (ws a) (hws a) st0
            ∃ dOps dAddrs,
              st1.ops = st0.ops ++ dOps ∧
              st1.addrs = st0.addrs ++ dAddrs ∧
              CompInv C st1 ∧
              (∀ j m, st0.slot j = some m → st1.slot j = some m) ∧
              visitedSet st0 ⊆ visitedSet st1 ∧
              (∀ j ∈ visitedSet st1 \ visitedSet st0, C.program.depths j < C.program.depths k) ∧
              loadCount dOps ≤
                1 + ∑ j ∈ visitedSet st1 \ visitedSet st0,
                  oracleGateCost (C.program.lines j).op ∧
              (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ) (st : StackMachineState),
                st1.addrs.length ≤ s + 1 →
                (∀ i < st1.addrs.length, addrs i = st1.addrs.getD i 0) →
                ExecInv A C s x st0 st →
                let st' := execStackOps A n addrs dOps st
                ExecInv A C s x st1 st' ∧
                st'.stack = Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a) ::
                  st.stack ∧
                ∀ W, st.stack.length + dOps.length ≤ W →
                  ExecSafe A n W s addrs dOps st) := by
          intro a st0 hinv0
          obtain ⟨dOps, dAddrs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (ws a) (hws a) st0 hinv0
          exact ⟨dOps, dAddrs, h1, h2, h3, h4, h5,
            fun j hj => lt_of_le_of_lt (h6 j hj) (hltWs a), h7, h8⟩
        have hevalLine : ∀ (A : Language Bool) (x : Fin n → Bool),
            C.program.eval (oracleInterpretation A) x k =
              oracleInterpretation A op
                (fun a => Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a)) := by
          intro A x
          rw [← C.program.lines_eval (oracleInterpretation A) x k, hlineEq]
          rfl
        cases op with
        | base bop =>
          cases bop with
          | const b =>
            dsimp only [compileChildren]
            refine ⟨[], [], by simp, by simp, hinv, fun _ _ h => h, subset_rfl, by simp,
              by simp [loadCount], fun A x addrs st hAL _ hexec => ?_⟩
            have hmLt : st.mPtr < s := by rw [hexec.mPtr_eq]; exact hmPtrLt cs hinv hslotK
            have hevalK : C.program.eval (oracleInterpretation A) x k = b := by
              rw [hevalLine]; rfl
            have hstepEq : execStackOps A n addrs (gateOps (.base (.const b))) st =
                ⟨b :: st.stack, st.mem.set (n + st.mPtr) b, st.mPtr + 1, st.aPtr, []⟩ := by
              cases b <;> simp [gateOps, execStackOps, execStackOp, hexec.qBuf_empty]
            refine ⟨?_, ?_, fun W hW => ?_⟩
            · rw [execStackOps_nil, hstepEq, ← hevalK]
              exact hwriteExecInv _ A x cs st
                (C.program.eval (oracleInterpretation A) x k :: st.stack) hinv hslotK hexec
            · rw [execStackOps_nil, hstepEq, hevalK]
            · simp only [List.nil_append, gateOps] at hW ⊢
              cases b <;>
              · refine ⟨⟨by omega, by omega, by rw [hexec.aPtr_eq]; exact hAL,
                  by simp [hexec.qBuf_empty], by simp,
                  fun _ => ⟨hmLt, by simp at hW; omega⟩, by simp, by simp, by simp⟩,
                  ⟨by simp [execStackOp] at hW ⊢; omega, by simp [execStackOp]; omega,
                   by simp only [execStackOp]; rw [hexec.aPtr_eq]; exact hAL,
                   by simp [execStackOp, hexec.qBuf_empty]⟩⟩
          | not =>
            dsimp only [compileChildren]
            let a0 : Fin (oracleSignature.Arity (.base .not)) := ⟨0, by decide⟩
            obtain ⟨dOps0, dAddrs0, hOps0, hAddrs0, hinv1, hslot1, hsub1, hdep1, hloads1, hex1⟩ :=
              hchild a0 cs hinv
            refine ⟨dOps0, dAddrs0, hOps0, hAddrs0, hinv1, hslot1, hsub1, hdep1,
              (by change loadCount dOps0 ≤ 1 + 1 + _; dsimp only [a0] at hloads1; omega),
              fun A x addrs st hAL haddrs hexec => ?_⟩
            obtain ⟨hEx1, hSt1, hSafe1⟩ := hex1 A x addrs st hAL haddrs hexec
            set cs1 := compileWireAux C d (ws a0) (hws a0) cs
            have hnone1 : cs1.slot k = none := by
              cases hsk : cs1.slot k with
              | none => rfl
              | some m =>
                exfalso
                exact Nat.lt_irrefl _ (hdep1 k (by simp [visitedSet, hsk, hslotK]))
            have hmLt : (execStackOps A n addrs dOps0 st).mPtr < s := by
              rw [hEx1.mPtr_eq]; exact hmPtrLt cs1 hinv1 hnone1
            have hevalK : C.program.eval (oracleInterpretation A) x k =
                !(Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a0)) := by
              rw [hevalLine]; rfl
            have hstepEq : execStackOps A n addrs (gateOps (.base .not))
                (execStackOps A n addrs dOps0 st) =
                ⟨C.program.eval (oracleInterpretation A) x k :: st.stack,
                  (execStackOps A n addrs dOps0 st).mem.set
                    (n + (execStackOps A n addrs dOps0 st).mPtr)
                    (C.program.eval (oracleInterpretation A) x k),
                  (execStackOps A n addrs dOps0 st).mPtr + 1,
                  (execStackOps A n addrs dOps0 st).aPtr, []⟩ := by
              simp only [gateOps, execStackOps_cons, execStackOps_nil, execStackOp, hSt1,
                List.headD_cons, List.tail_cons, hEx1.qBuf_empty, hevalK]
            refine ⟨?_, ?_, fun W hW => ?_⟩
            · rw [hstepEq]
              exact hwriteExecInv _ A x cs1 _ _ hinv1 hnone1 hEx1
            · rw [hstepEq]
            · simp only [List.length_append, gateOps, List.length_singleton] at hW
              refine execSafe_append (hSafe1 W (by omega)) ?_
              simp only [gateOps]
              refine ⟨⟨by rw [hSt1]; simp; omega, by omega,
                by rw [hEx1.aPtr_eq]; exact hAL, by simp [hEx1.qBuf_empty],
                by simp, by simp, fun _ => hmLt, by simp, by simp⟩,
                ⟨by simp [execStackOp, hSt1]; omega, by simp [execStackOp]; omega,
                 by simp only [execStackOp]; rw [hEx1.aPtr_eq]; exact hAL,
                 by simp [execStackOp, hEx1.qBuf_empty]⟩⟩
          | and | or =>
            dsimp only [compileChildren]
            let a0 : Fin 2 := ⟨0, by decide⟩
            let a1 : Fin 2 := ⟨1, by decide⟩
            obtain ⟨dOps0, dAddrs0, hOps0, hAddrs0, hinv1, hslot1, hsub1, hdep1, hloads1, hex1⟩ :=
              hchild a0 cs hinv
            set cs1 := compileWireAux C d (ws a0) (hws a0) cs
            obtain ⟨dOps1, dAddrs1, hOps1, hAddrs1, hinv2, hslot2, hsub2, hdep2, hloads2, hex2⟩ :=
              hchild a1 cs1 hinv1
            set cs2 := compileWireAux C d (ws a1) (hws a1) cs1
            obtain ⟨hUn, hDisj⟩ := sdiff_union_sdiff hsub1 hsub2
            refine ⟨dOps0 ++ dOps1, dAddrs0 ++ dAddrs1,
              by rw [hOps1, hOps0, List.append_assoc],
              by rw [hAddrs1, hAddrs0, List.append_assoc],
              hinv2, fun j m h => hslot2 j m (hslot1 j m h), hsub1.trans hsub2,
              fun j hj => by
                rw [hUn, Finset.mem_union] at hj
                rcases hj with hj1 | hj2
                · exact hdep1 j hj1
                · exact hdep2 j hj2,
              (by rw [loadCount_append, hUn, Finset.sum_union hDisj]
                  change loadCount dOps0 + loadCount dOps1 ≤ 1 + 1 + _; omega),
              fun A x addrs st hAL haddrs hexec => ?_⟩
            have hAL1 : cs1.addrs.length ≤ s + 1 := by
              rw [hAddrs1, List.length_append] at hAL; omega
            have haddrs1 : ∀ i < cs1.addrs.length, addrs i = cs1.addrs.getD i 0 := fun i hi => by
              rw [haddrs i (by rw [hAddrs1, List.length_append]; omega), hAddrs1,
                list_getD_eq_getElem _ _ _ (by simp; omega), List.getElem_append_left hi,
                ← list_getD_eq_getElem _ _ _ hi]
            obtain ⟨hEx1, hSt1, hSafe1⟩ := hex1 A x addrs st hAL1 haddrs1 hexec
            obtain ⟨hEx2, hSt2, hSafe2⟩ := hex2 A x addrs _ hAL haddrs hEx1
            have hnone2 : cs2.slot k = none := by
              cases hsk : cs2.slot k with
              | none => rfl
              | some m =>
                exfalso
                have hkM : k ∈ visitedSet cs2 \ visitedSet cs := by simp [visitedSet, hsk, hslotK]
                rw [hUn, Finset.mem_union] at hkM
                rcases hkM with h1 | h2
                · exact Nat.lt_irrefl _ (hdep1 k h1)
                · exact Nat.lt_irrefl _ (hdep2 k h2)
            have hmLt : (execStackOps A n addrs (dOps0 ++ dOps1) st).mPtr < s := by
              rw [execStackOps_append, hEx2.mPtr_eq]; exact hmPtrLt cs2 hinv2 hnone2
            have hSt12 : (execStackOps A n addrs (dOps0 ++ dOps1) st).stack =
                Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a1) ::
                  Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a0) :: st.stack := by
              rw [execStackOps_append, hSt2, hSt1]
            have hstepEq : execStackOps A n addrs (gateOps (C.program.lines k).op)
                (execStackOps A n addrs (dOps0 ++ dOps1) st) =
                ⟨C.program.eval (oracleInterpretation A) x k :: st.stack,
                  (execStackOps A n addrs (dOps0 ++ dOps1) st).mem.set
                    (n + (execStackOps A n addrs (dOps0 ++ dOps1) st).mPtr)
                    (C.program.eval (oracleInterpretation A) x k),
                  (execStackOps A n addrs (dOps0 ++ dOps1) st).mPtr + 1,
                  (execStackOps A n addrs (dOps0 ++ dOps1) st).aPtr, []⟩ := by
              have hev := hevalLine A x
              have hq12 : (execStackOps A n addrs (dOps0 ++ dOps1) st).qBuf = [] := by
                rw [execStackOps_append, hEx2.qBuf_empty]
              rw [hlineEq]
              dsimp only
              simp only [gateOps, execStackOps_cons, execStackOps_nil, execStackOp, hSt12, hq12,
                List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
                hev, oracleInterpretation, interpretation]
              rfl
            rw [hlineEq] at hstepEq
            dsimp only at hstepEq
            refine ⟨?_, ?_, fun W hW => ?_⟩
            · rw [hstepEq]
              exact hwriteExecInv _ A x cs2 _ _ hinv2 hnone2
                (by simpa [execStackOps_append] using hEx2)
            · rw [hstepEq]
            · simp only [List.length_append, gateOps, List.length_singleton] at hW
              have hd0Pos : 1 ≤ dOps0.length := by
                have hlt := compileWireAux_ops_lt C d (ws a0) (hws a0) cs
                rw [hOps0, List.length_append] at hlt; omega
              refine execSafe_append (execSafe_append (hSafe1 W (by omega))
                (hSafe2 W (by rw [hSt1, List.length_cons]; omega))) ?_
              simp only [gateOps]
              refine ⟨⟨by rw [hSt12]; simp; omega, by omega,
                by rw [execStackOps_append, hEx2.aPtr_eq]; exact hAL,
                by rw [execStackOps_append, hEx2.qBuf_empty]; simp,
                by simp, by simp, fun _ => hmLt, by simp, by simp⟩,
                ⟨by simp [execStackOp, hSt12]; omega, by simp [execStackOp]; omega,
                 by simp only [execStackOp, execStackOps_append]; rw [hEx2.aPtr_eq]; exact hAL,
                 by simp [execStackOp, execStackOps_append, hEx2.qBuf_empty]⟩⟩
        | query q =>
          dsimp only [compileChildren]
          have hqLeS : q ≤ s := by
            have h1 : oracleGateCost (C.program.lines k).op ≤ oracleCircuitSize C := by
              rw [oracleCircuitSize_eq_sum]
              exact Finset.single_le_sum (f := fun j => oracleGateCost (C.program.lines j).op)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            rw [hlineEq, oracleGateCost_query] at h1
            omega
          let stepF : CompState C.size → Fin q → CompState C.size := fun acc a =>
            compileWireAux C d (ws a) (hws a) acc
          have hfold : ∀ (idxs : List (Fin q)) (st0 : CompState C.size),
              CompInv C st0 →
              let stF := idxs.foldl stepF st0
              ∃ dOps dAddrs,
                stF.ops = st0.ops ++ dOps ∧
                stF.addrs = st0.addrs ++ dAddrs ∧
                CompInv C stF ∧
                (∀ j m, st0.slot j = some m → stF.slot j = some m) ∧
                visitedSet st0 ⊆ visitedSet stF ∧
                (∀ j ∈ visitedSet stF \ visitedSet st0, C.program.depths j < C.program.depths k) ∧
                loadCount dOps ≤
                  idxs.length +
                    ∑ j ∈ visitedSet stF \ visitedSet st0,
                      oracleGateCost (C.program.lines j).op ∧
                idxs.length ≤ dOps.length ∧
                (∀ (A : Language Bool) (x : Fin n → Bool) (addrs : ℕ → ℕ)
                    (st : StackMachineState),
                  stF.addrs.length ≤ s + 1 →
                  (∀ i < stF.addrs.length, addrs i = stF.addrs.getD i 0) →
                  ExecInv A C s x st0 st →
                  let st' := execStackOps A n addrs dOps st
                  ExecInv A C s x stF st' ∧
                  st'.stack =
                    (idxs.reverse.map fun a =>
                      Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a)) ++
                      st.stack ∧
                  ∀ W, st.stack.length + dOps.length ≤ W →
                    ExecSafe A n W s addrs dOps st) := by
            intro idxs
            induction idxs with
            | nil =>
              intro st0 hinv0
              refine ⟨[], [], by simp, by simp, hinv0, fun _ _ h => h, subset_rfl,
                by simp, by simp [loadCount], le_rfl, fun A x addrs st hAL _ hexec => ?_⟩
              refine ⟨hexec, by simp, fun W hW =>
                ⟨by simpa using hW,
                 (by rw [hexec.mPtr_eq, hinv0.nextSlot_eq];
                     exact (visitedSet_card_le st0).trans hCsize),
                 (by rw [hexec.aPtr_eq]; exact hAL),
                 by simp [hexec.qBuf_empty]⟩⟩
            | cons a rest ihr =>
              intro st0 hinv0
              obtain ⟨ops1, addrs1, hOps1, hAddrs1, hinv1, hslot1, hsub1, hdep1, hloads1, hex1⟩ :=
                hchild a st0 hinv0
              set st1 := stepF st0 a
              obtain ⟨ops2, addrs2, hOps2, hAddrs2, hinv2, hslot2, hsub2, hdep2, hloads2, hlen2,
                  hex2⟩ := ihr st1 hinv1
              obtain ⟨hUn, hDisj⟩ := sdiff_union_sdiff hsub1 hsub2
              have hops1Pos : 1 ≤ ops1.length := by
                have hlt := compileWireAux_ops_lt C d (ws a) (hws a) st0
                rw [show compileWireAux C d (ws a) (hws a) st0 = st1 from rfl, hOps1,
                  List.length_append] at hlt
                omega
              refine ⟨ops1 ++ ops2, addrs1 ++ addrs2,
                by rw [List.foldl_cons, hOps2, hOps1, List.append_assoc],
                by rw [List.foldl_cons, hAddrs2, hAddrs1, List.append_assoc],
                hinv2, fun j m h => hslot2 j m (hslot1 j m h), hsub1.trans hsub2,
                fun j hj => by
                  rw [List.foldl_cons, hUn, Finset.mem_union] at hj
                  rcases hj with h1 | h2
                  · exact hdep1 j h1
                  · exact hdep2 j h2,
                by
                  rw [List.foldl_cons, loadCount_append, hUn, Finset.sum_union hDisj,
                    List.length_cons]
                  dsimp only [st1, stepF] at hloads2 ⊢
                  omega,
                by simp only [List.length_cons, List.length_append]; omega,
                fun A x addrs st hAL haddrs hexec => ?_⟩
              have hAL1 : st1.addrs.length ≤ s + 1 := by
                rw [List.foldl_cons, hAddrs2, List.length_append] at hAL; omega
              have haddrs1 : ∀ i < st1.addrs.length, addrs i = st1.addrs.getD i 0 := fun i hi => by
                rw [haddrs i (by rw [List.foldl_cons, hAddrs2, List.length_append]; omega),
                  List.foldl_cons, hAddrs2, list_getD_eq_getElem _ _ _ (by simp; omega),
                  List.getElem_append_left hi, ← list_getD_eq_getElem _ _ _ hi]
              obtain ⟨hEx1, hSt1, hSafe1⟩ := hex1 A x addrs st hAL1 haddrs1 hexec
              obtain ⟨hEx2, hSt2, hSafe2⟩ := hex2 A x addrs _ hAL haddrs hEx1
              refine ⟨by simpa [execStackOps_append] using hEx2, ?_, fun W hW => ?_⟩
              · rw [execStackOps_append, hSt2, hSt1, List.reverse_cons, List.map_append,
                  List.map_singleton, List.append_assoc, List.singleton_append]
              · simp only [List.length_append] at hW
                exact execSafe_append (hSafe1 W (by omega))
                  (hSafe2 W (by rw [hSt1, List.length_cons]; omega))
          obtain ⟨chOps, chAddrs, hchOps, hchAddrs, hinv1, hslot1, hsub1, hdep1, hloads1, hchLen,
              hex1⟩ := hfold (List.finRange q).reverse cs hinv
          set cs1 := (List.finRange q).reverse.foldl stepF cs
          refine ⟨chOps, chAddrs, hchOps, hchAddrs, hinv1, hslot1, hsub1, hdep1,
            (by rw [List.length_reverse, List.length_finRange] at hloads1
                change loadCount chOps ≤ 1 + max 1 q + _; omega),
            fun A x addrs st hAL haddrs hexec => ?_⟩
          obtain ⟨hEx1, hSt1, hSafe1⟩ := hex1 A x addrs st hAL haddrs hexec
          have hnone1 : cs1.slot k = none := by
            cases hsk : cs1.slot k with
            | none => rfl
            | some m => exfalso; exact Nat.lt_irrefl _ (hdep1 k (by simp [visitedSet, hsk, hslotK]))
          have hmLt : (execStackOps A n addrs chOps st).mPtr < s := by
            rw [hEx1.mPtr_eq]; exact hmPtrLt cs1 hinv1 hnone1
          set argVals : List Bool := (List.finRange q).map fun a =>
            Wire.elim x (C.program.eval (oracleInterpretation A) x) (ws a)
          have hargLen : argVals.length = q := by simp [argVals]
          have hSt1' : (execStackOps A n addrs chOps st).stack = argVals ++ st.stack := by
            simpa [argVals, List.reverse_reverse] using hSt1
          have hstEq : execStackOps A n addrs chOps st =
              ⟨argVals ++ st.stack, (execStackOps A n addrs chOps st).mem,
                (execStackOps A n addrs chOps st).mPtr,
                (execStackOps A n addrs chOps st).aPtr, []⟩ :=
            StackMachineState.ext hSt1' rfl rfl rfl hEx1.qBuf_empty
          have hqargStep : execStackOps A n addrs (List.replicate q .qarg)
              (execStackOps A n addrs chOps st) =
              ⟨st.stack, (execStackOps A n addrs chOps st).mem,
                (execStackOps A n addrs chOps st).mPtr,
                (execStackOps A n addrs chOps st).aPtr, argVals⟩ := by
            rw [hstEq, ← hargLen, execStackOps_qarg, List.nil_append]
          have hevalK : C.program.eval (oracleInterpretation A) x k =
              A.slice argVals.length (fun i => argVals[i.val]) := by
            rw [hevalLine]
            change A.slice q _ = _
            have hfn : ∀ (m : ℕ) (hm : m = q) (f : Fin m → Bool) (g : Fin q → Bool),
                (∀ i : Fin m, f i = g (Fin.cast hm i)) → A.slice m f = A.slice q g := by
              rintro _ rfl f g hfg; congr 1; funext i; exact hfg i
            exact (hfn argVals.length hargLen _ _ fun i => by simp [argVals]; rfl).symm
          have hstepEq : execStackOps A n addrs (gateOps (.query q))
              (execStackOps A n addrs chOps st) =
              ⟨C.program.eval (oracleInterpretation A) x k :: st.stack,
                (execStackOps A n addrs chOps st).mem.set
                  (n + (execStackOps A n addrs chOps st).mPtr)
                  (C.program.eval (oracleInterpretation A) x k),
                (execStackOps A n addrs chOps st).mPtr + 1,
                (execStackOps A n addrs chOps st).aPtr, []⟩ := by
            rw [gateOps, execStackOps_append, hqargStep]
            simp only [execStackOps_cons, execStackOps_nil, execStackOp, ← hevalK]
          refine ⟨?_, ?_, fun W hW => ?_⟩
          · rw [hstepEq]
            exact hwriteExecInv _ A x cs1 _ _ hinv1 hnone1 hEx1
          · rw [hstepEq]
          · simp only [List.length_append, gateOps, List.length_replicate,
              List.length_singleton] at hW
            rw [List.length_reverse, List.length_finRange] at hchLen
            refine execSafe_append (hSafe1 W (by omega)) ?_
            rw [gateOps]
            have hqargSafe : ExecSafe A n W s addrs (List.replicate q .qarg)
                (execStackOps A n addrs chOps st) := by
              rw [hstEq, ← hargLen]
              exact execSafe_qarg argVals st.stack _ _ _ []
                (by simp [hargLen]; omega) (by omega) (by rw [hEx1.aPtr_eq]; exact hAL)
                (by simp [hargLen, hqLeS])
            refine execSafe_append hqargSafe ?_
            rw [hqargStep]
            dsimp only [ExecSafe, StackStepSafe]
            refine ⟨⟨by omega, by omega, by rw [hEx1.aPtr_eq]; exact hAL,
              by rw [hargLen]; exact hqLeS, by simp, by simp, by simp, by simp,
              fun _ => ⟨hmLt, by omega⟩⟩,
              ⟨by simp [execStackOp]; omega, by simp [execStackOp]; omega,
               by simp only [execStackOp]; rw [hEx1.aPtr_eq]; exact hAL,
               by simp [execStackOp]⟩⟩

/-! ### Compiled Stack Programs and Bit-Length Thresholds -/

/-- Shared compilation-and-padding lemma used by both oracle and plain stack-program theorems. -/
private theorem compile_pad_spec {n s T : ℕ} (C : Circuit oracleSignature n 1)
    (hs : oracleCircuitSize C ≤ s) (hT : 1 ≤ T)
    (hstepBound : ∀ (csF : CompState C.size),
      CompInv C csF → loadCount csF.ops ≤ s + 1 → csF.ops.length ≤ T) :
    ∃ (ops : List StackOp) (addrs : List ℕ),
      ops.length = T ∧
      ((∀ k : Fin C.size, ∃ b, (C.program.lines k).op = .base b) →
        ∀ op ∈ ops, op.isPlain = true) ∧
      addrs.length = s + 1 ∧
      (∀ a ∈ addrs, a < n + s) ∧
      ∀ (A : Language Bool) (x : Fin n → Bool),
        let st₀ := StackMachineState.init n s x
        let stF := execStackOps A n (fun i => addrs.getD i 0) ops st₀
        ExecSafe A n T s (fun i => addrs.getD i 0) ops st₀ ∧
        stF.stack.headD false = C.eval (oracleInterpretation A) x 0 := by
  have hCsize : C.size ≤ s := (size_le_oracleCircuitSize C).trans hs
  have hinv0 : CompInv C (CompState.empty C.size) := by
    refine ⟨by simp [CompState.empty], by simp [CompState.empty, visitedSet], rfl,
      by simp [CompState.empty], by simp [CompState.empty], by simp [CompState.empty, nonLoadCount],
      fun _ => ⟨by simp [CompState.empty], by simp [CompState.empty, nonLoadCount]⟩⟩
  set wOut := C.outputs 0
  obtain ⟨ops0, addrs0, hOps0, hAddrs0, hinvF, _, _, _, hloads, hexF⟩ :=
    compileWireAux_spec C s hs (C.program.wireDepths wOut) wOut le_rfl
      (CompState.empty C.size) hinv0
  set csF := compileWireAux C (C.program.wireDepths wOut) wOut le_rfl (CompState.empty C.size)
  simp only [CompState.empty, List.nil_append] at hOps0 hAddrs0
  have hvisEmpty : visitedSet (CompState.empty C.size) = ∅ := by simp [visitedSet, CompState.empty]
  have hloadsLe : loadCount ops0 ≤ s + 1 := by
    rw [hvisEmpty, Finset.sdiff_empty] at hloads
    have hsum := sum_oracleGateCost_le C (visitedSet csF)
    omega
  have hopsLen : ops0.length ≤ T := hOps0 ▸ hstepBound csF hinvF (hOps0.symm ▸ hloadsLe)
  have haddrsLen : addrs0.length ≤ s + 1 := by
    have h1 := hinvF.addrs_len
    rw [hOps0, hAddrs0] at h1
    omega
  have hnextLe : csF.nextSlot ≤ s := by
    rw [hinvF.nextSlot_eq]
    exact (visitedSet_card_le csF).trans hCsize
  let ops := ops0 ++ List.replicate (T - ops0.length) .nop
  let addrs := addrs0 ++ List.replicate (s + 1 - addrs0.length) 0
  have hnsPos : 0 < n + s := by
    cases wOut with
    | input i => have := i.isLt; omega
    | gate k => have := k.isLt; omega
  refine ⟨ops, addrs, by simp [ops]; omega, fun hpl op hop => ?_, by simp [addrs]; omega,
    fun a ha => ?_, fun A x => ?_⟩
  · simp only [ops, List.mem_append, List.mem_replicate] at hop
    rcases hop with hop0 | ⟨_, rfl⟩
    · exact (hinvF.plain_preserved hpl).1 op (hOps0 ▸ hop0)
    · rfl
  · simp only [addrs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ha0 | ⟨_, rfl⟩
    · have := hinvF.addrs_lt a (hAddrs0 ▸ ha0); omega
    · exact hnsPos
  · have hexec0 : ExecInv A C s x (CompState.empty C.size) (StackMachineState.init n s x) := by
      refine ⟨by simp [StackMachineState.init], fun i => ?_, by simp [CompState.empty], rfl, rfl,
        rfl⟩
      rw [StackMachineState.init, list_getD_eq_getElem _ _ _ (by simp; omega),
        List.getElem_append_left (by simp)]
      simp
    have haddrsMatch : ∀ i < csF.addrs.length, addrs.getD i 0 = csF.addrs.getD i 0 := fun i hi => by
      rw [hAddrs0] at hi ⊢
      simp only [addrs]
      rw [list_getD_eq_getElem _ _ _ (by simp; omega), List.getElem_append_left hi,
        ← list_getD_eq_getElem _ _ _ hi]
    obtain ⟨hExF, hStF, hSafeF⟩ :=
      hexF A x (fun i => addrs.getD i 0) (StackMachineState.init n s x)
        (by rw [hAddrs0]; exact haddrsLen) haddrsMatch hexec0
    have hSafe0 := hSafeF T (by simp [StackMachineState.init, hopsLen])
    set st1 := execStackOps A n (fun i => addrs.getD i 0) ops0 (StackMachineState.init n s x)
    have hEndBounds :
        st1.stack.length ≤ T ∧ st1.mPtr ≤ s ∧ st1.aPtr ≤ s + 1 ∧ st1.qBuf.length ≤ s :=
      ⟨by rw [hStF]; simp [StackMachineState.init, hT],
       by rw [hExF.mPtr_eq]; exact hnextLe,
       by rw [hExF.aPtr_eq, hAddrs0]; exact haddrsLen,
       by rw [hExF.qBuf_empty]; simp⟩
    refine ⟨execSafe_append hSafe0 (execSafe_replicate_nop _ hEndBounds), ?_⟩
    simp only [ops, execStackOps_append, execStackOps_replicate_nop]
    change st1.stack.headD false = C.eval (oracleInterpretation A) x 0
    rw [hStF]
    rfl

/-- **Frandsen–Miltersen `[FM05]` stack-program theorem (relativized)**: every `A`-oracle
circuit `C : {0,1}^n → {0,1}` of wire-weighted size at most `s` compiles to a stack program
of `3s + 1` instructions and `s + 1` addresses `< n + s` that executes within hardware bounds
and leaves `C(x)` on top of the stack for every `x : Fin n → Bool`. -/
theorem exists_oracle_stack_program {n s : ℕ} (C : Circuit oracleSignature n 1)
    (hs : oracleCircuitSize C ≤ s) :
    ∃ (ops : List StackOp) (addrs : List ℕ),
      ops.length = stackOracleSteps s ∧
      addrs.length = s + 1 ∧
      (∀ a ∈ addrs, a < n + s) ∧
      ∀ (A : Language Bool) (x : Fin n → Bool),
        let st₀ := StackMachineState.init n s x
        let stF := execStackOps A n (fun i => addrs.getD i 0) ops st₀
        ExecSafe A n (stackOracleSteps s) s (fun i => addrs.getD i 0) ops st₀ ∧
        stF.stack.headD false = C.eval (oracleInterpretation A) x 0 := by
  obtain ⟨ops, addrs, hlen, _, hal, halt, hex⟩ :=
    compile_pad_spec (T := stackOracleSteps s) C hs (by unfold stackOracleSteps; omega)
      fun csF hinvF hloads => by
        rw [length_eq_loadCount_add_nonLoadCount hinvF.no_nop, stackOracleSteps]
        have h1 := hinvF.nonLoad_le
        have hsum := sum_oracleGateCost_le C (visitedSet csF)
        omega
  exact ⟨ops, addrs, hlen, hal, halt, hex⟩

/-- **Frandsen–Miltersen `[FM05]` stack-program theorem (plain De Morgan)**: every plain
De Morgan circuit `C : {0,1}^n → {0,1}` of size at most `s` compiles to a plain stack
program of `2s + 1` instructions (3 bits each) and `s + 1` addresses `< n + s` (fitting in
`stackPlainLen n s = (s + 1)(7 + ⌈log₂(n + s)⌉)` bits). -/
theorem exists_plain_stack_program {n s : ℕ} (C : Circuit signature n 1) (hs : C.size ≤ s) :
    ∃ (ops : List StackOp) (addrs : List ℕ),
      ops.length = stackPlainSteps s ∧
      (∀ op ∈ ops, op.isPlain = true) ∧
      addrs.length = s + 1 ∧
      (∀ a ∈ addrs, a < n + s) ∧
      ∀ (x : Fin n → Bool),
        let st₀ := StackMachineState.init n s x
        let stF := execStackOps (0 : Language Bool) n (fun i => addrs.getD i 0) ops st₀
        ExecSafe (0 : Language Bool) n (stackPlainSteps s) s (fun i => addrs.getD i 0) ops st₀ ∧
        stF.stack.headD false = C.eval interpretation x 0 := by
  let Co : Circuit oracleSignature n 1 := C.mapOp toOracle
  have hCos : oracleCircuitSize Co ≤ s := by
    rw [oracleCircuitSize_mapOp_toOracle]; exact hs
  have hCoPlain : ∀ k : Fin Co.size, ∃ b, (Co.program.lines k).op = .base b := by
    intro k
    have hk : k.val < C.size := by simpa [Co, Circuit.size_mapOp] using k.isLt
    refine ⟨(C.program.lines ⟨k.val, hk⟩).op, ?_⟩
    change ((C.program.mapOp toOracle).lines k).op = .base _
    have hline : ∀ {g : ℕ} (p : Program signature n g) (i : Fin g),
        ((p.mapOp toOracle).lines i).op = .base (p.lines i).op := by
      intro g p
      induction p with
      | empty => intro i; exact i.elim0
      | gate p line ih =>
        intro i
        induction i using Fin.lastCases with
        | last => rw [Program.mapOp_gate, Program.lines_gate_last, Program.lines_gate_last]; rfl
        | cast j => simp [Program.mapOp_gate, ih j]
    exact hline C.program k
  obtain ⟨ops, addrs, hlen, hplain, hal, halt, hex⟩ :=
    compile_pad_spec (T := stackPlainSteps s) Co hCos (by unfold stackPlainSteps; omega)
      fun csF hinvF hloads => by
        rw [length_eq_loadCount_add_nonLoadCount hinvF.no_nop, stackPlainSteps]
        have hnon := (hinvF.plain_preserved hCoPlain).2
        have hcard := visitedSet_card_le csF
        have hCoSz : Co.size = C.size := Circuit.size_mapOp C
        omega
  refine ⟨ops, addrs, hlen, hplain hCoPlain, hal, halt, fun x => ?_⟩
  obtain ⟨hSafe, hEval⟩ := hex (0 : Language Bool) x
  refine ⟨hSafe, hEval.trans ?_⟩
  exact congrFun (C.eval_mapOp (I := interpretation)
    (J := oracleInterpretation (0 : Language Bool)) x) 0

/-! ### Expansion Threshold Inequalities (`L < 2 ^ n` for `s = 2 ^ n / n`) -/

private theorem sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have ihm := ih hm; rw [Nat.pow_succ]; nlinarith
    · have : m = 3 := by omega
      subst this; decide

private theorem n_lt_two_pow_sub_16 {n : ℕ} (hn : 2 ^ 16 ≤ n) : n < 2 ^ (n - 16) := by
  have h := sq_le_two_pow (n := n - 16) (by omega)
  have hsub : n - 16 + 16 = n := by omega
  nlinarith

private theorem clog_and_size_bounds {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    Nat.clog 2 (n + 2 ^ n / n) ≤ n - 15 ∧ n ≤ 2 ^ n / n ∧ (2 ^ n / n) * n ≤ 2 ^ n := by
  set s := 2 ^ n / n
  have hsLe : s ≤ 2 ^ (n - 16) := by
    have h1 : 2 ^ n = 2 ^ 16 * 2 ^ (n - 16) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [show s = 2 ^ n / n from rfl, h1]
    exact (Nat.div_le_div_left hn (by decide : 0 < 2 ^ 16)).trans
      (by rw [Nat.mul_div_right _ (by decide : 0 < 2 ^ 16)])
  have hnLt : n < 2 ^ (n - 16) := n_lt_two_pow_sub_16 hn
  have hnsLe : n + s ≤ 2 ^ (n - 15) := by
    have hpow : 2 ^ (n - 15) = 2 * 2 ^ (n - 16) := by
      rw [show n - 15 = (n - 16) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨(Nat.clog_le_iff_le_pow (by decide)).mpr hnsLe, ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (sq_le_two_pow (by omega))
  · rw [Nat.mul_comm]
    exact Nat.mul_div_le (2 ^ n) n

/-- For every `n ≥ 2 ^ 16` and `s = 2 ^ n / n`, `stackOracleLen n s < 2 ^ n`, so
`TTOracle n s` is a valid expanding `Avoid^A` instance. -/
theorem stackOracleLen_lt_two_pow {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    stackOracleLen n (2 ^ n / n) < 2 ^ n := by
  obtain ⟨hclog, hsGeN, hsnLe⟩ := clog_and_size_bounds hn
  set s := 2 ^ n / n
  have hmul : (s + 1) * Nat.clog 2 (n + s) ≤ (s + 1) * (n - 15) :=
    Nat.mul_le_mul_left (s + 1) hclog
  unfold stackOracleLen
  have hlin : (3 * s + 1) * 4 + (s + 1) * (n - 15) < s * n := by
    have h1 : (s + 1) * (n - 15) + (s + 1) * 15 = (s + 1) * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith
  omega

/-- For every `n ≥ 2 ^ 16` and `s = 2 ^ n / n`, `stackPlainLen n s < 2 ^ n`, so
`TT n s` is a valid expanding `Avoid` instance (`ECCC_4_4_2024.tex:712`). -/
theorem stackPlainLen_lt_two_pow {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    stackPlainLen n (2 ^ n / n) < 2 ^ n := by
  obtain ⟨hclog, hsGeN, hsnLe⟩ := clog_and_size_bounds hn
  set s := 2 ^ n / n
  have hmul : (s + 1) * (7 + Nat.clog 2 (n + s)) ≤ (s + 1) * (7 + (n - 15)) :=
    Nat.mul_le_mul_left (s + 1) (Nat.add_le_add_left hclog 7)
  have hlin : (s + 1) * (7 + (n - 15)) < s * n := by
    have h1 : (s + 1) * (7 + (n - 15)) + (s + 1) * 8 = (s + 1) * n := by
      rw [← Nat.mul_add]
      congr 1; omega
    nlinarith
  unfold stackPlainLen
  omega

end Papers.arxiv_2310_17762
