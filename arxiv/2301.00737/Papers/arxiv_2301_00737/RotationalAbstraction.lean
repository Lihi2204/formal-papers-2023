module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Govindankutty, Sudarshan K.
   Srinivasan, Nimish Mathure, "Rotational Abstractions for Verification of Quantum Fourier
   Transform Circuits", arXiv:2301.00737, https://arxiv.org/abs/2301.00737, DOI:
   https://doi.org/10.1049/qtc2.12055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_00737.QuantumGates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotational Abstractions, Abstract Gates, and Property 1 (`arXiv:2301.00737`, §3)

This module formalizes Section 3 of Govindankutty, Srinivasan, and Mathure, *Rotational
Abstractions for Verification of Quantum Fourier Transform Circuits* (`arXiv:2301.00737`,
`main.tex:301-433`), modeling fractional bit-vectors by Lean's
built-in `BitVec m` together with `Cslib.BitString.equivBitVec`.

## Main definitions

* `Papers.arxiv_2301_00737.fracVal`, `Papers.arxiv_2301_00737.rotAngle`: fractional value
  `v.toNat / 2^m` and rotation angle `2π · v.toNat / 2^m` of an `m`-bit fractional bit-vector
  (`main.tex:338-344`).
* `Papers.arxiv_2301_00737.absH`: **Definition 1** (Abstract Hadamard Gate, `main.tex:358-364`).
* `Papers.arxiv_2301_00737.absR`: **Definition 2** (Abstract `R_n` Gate, `main.tex:374-381`).
* `Papers.arxiv_2301_00737.qftTarget`, `Papers.arxiv_2301_00737.SatisfiesProperty1`:
  **Property 1** (QFT Correctness Property, `main.tex:405-413`).
* `Papers.arxiv_2301_00737.WireType`, `Papers.arxiv_2301_00737.AbstractWire`,
  `Papers.arxiv_2301_00737.WellTypedCircuit`, `Papers.arxiv_2301_00737.execAbstractCircuit`,
  `Papers.arxiv_2301_00737.PassesVerification`: static type checker and abstract bit-vector
  interpreter for `QFTCircuit m`.

## Main results

* `Papers.arxiv_2301_00737.rotAngle_absH_true`, `Papers.arxiv_2301_00737.absR_succ_twice_eq`,
  `Papers.arxiv_2301_00737.absR_one_twice_ne_absR_two`: exact phase semantics and substitution
  identities for `absH` and `absR`.
* `Papers.arxiv_2301_00737.toNat_qftTarget`: unsigned integer expansion of the QFT target
  fractional bit-vector `⟨.b_i b_{i+1} … b_m 0 … 0⟩^m`.
* `Papers.arxiv_2301_00737.execAbstractCircuit_isSome_iff_wellTyped`: abstract execution
  succeeds without a type error iff the circuit passes static wire type-checking, independent of
  the Boolean input assignment.
-/

public section

namespace Papers.arxiv_2301_00737

open Finset
open scoped Real

/-- Fractional value `∑_{r=1}^m b_r · 2^{-r} = v.toNat / 2^m` of an `m`-bit fractional bit-vector
(`main.tex:341-344`). -/
noncomputable def fracVal {m : ℕ} (v : BitVec m) : ℝ :=
  (v.toNat : ℝ) / (2 ^ m : ℝ)

/-- Phase rotation angle `2π · fracVal v` induced by a fractional bit-vector `v : BitVec m`
(`main.tex:341-344`). -/
noncomputable def rotAngle {m : ℕ} (v : BitVec m) : ℝ :=
  2 * π * fracVal v

/-- **Definition 1 (Abstract Hadamard Gate, `main.tex:358-364`)**:
given Boolean control input `qc`, outputs `⟨.100…0⟩^m` (`2^{m-1}` in `BitVec m`) if `qc = true`,
and `⟨.000…0⟩^m` (`0#m`) if `qc = false`. -/
def absH (m : ℕ) (qc : Bool) : BitVec m :=
  if qc then BitVec.ofNat m (2 ^ (m - 1)) else 0#m

/-- Evaluating `absH m` on `false` produces the zero fractional bit-vector `0#m`. -/
@[simp]
theorem absH_false (m : ℕ) : absH m false = 0#m := by
  rfl

/-- Evaluating `absH m` on `true` produces `⟨.100…0⟩^m`. -/
@[simp]
theorem absH_true (m : ℕ) : absH m true = BitVec.ofNat m (2 ^ (m - 1)) := by
  rfl

/-- Unsigned integer value of `absH m true` when `0 < m` is `2 ^ (m - 1)`. -/
theorem toNat_absH_true {m : ℕ} (hm : 0 < m) : (absH m true).toNat = 2 ^ (m - 1) := by
  have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [absH, Nat.mod_eq_of_lt hlt]

/-- Unsigned integer value of `absH m qc` when `0 < m`. -/
theorem toNat_absH {m : ℕ} (hm : 0 < m) (qc : Bool) :
    (absH m qc).toNat = if qc then 2 ^ (m - 1) else 0 := by
  cases qc with
  | false => simp [absH]
  | true =>
    simp only [↓reduceIte]
    exact toNat_absH_true hm

/-- Bit `k` (LSB-indexed) of `absH m qc` is `qc` at the MSB `k = m - 1` and `false` elsewhere. -/
theorem getLsbD_absH {m : ℕ} (hm : 0 < m) (qc : Bool) (k : ℕ) :
    (absH m qc).getLsbD k = (qc && decide (k = m - 1)) := by
  cases qc with
  | false => simp [absH]
  | true =>
    simp only [absH_true, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, Bool.true_and]
    by_cases hk : k < m
    · simp [hk, eq_comm]
    · have hne : k ≠ m - 1 := by omega
      simp [hk, hne]

/-- The abstract Hadamard gate induces zero rotation on `|0⟩` (`main.tex:326`). -/
theorem rotAngle_absH_false (m : ℕ) : rotAngle (absH m false) = 0 := by
  simp [rotAngle, fracVal, absH]

/-- The abstract Hadamard gate induces a `π` rotation on `|1⟩` (`main.tex:326`). -/
theorem rotAngle_absH_true {m : ℕ} (hm : 0 < m) : rotAngle (absH m true) = π := by
  rw [rotAngle, fracVal, toNat_absH_true hm]
  have hm' : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm']
  rw [pow_succ]
  push_cast
  have h2 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp [h2]

/-- Single-bit rotation mask `⟨.00…0 1_{m-n} 0…0⟩^m` (`2^{m-n}` in `BitVec m`) used by the
abstract `R_n` gate (`main.tex:378-379`). -/
def rotMask (m n : ℕ) : BitVec m :=
  BitVec.ofNat m (2 ^ (m - n))

/-- Unsigned integer value of `rotMask m n` for `1 ≤ n ≤ m` is `2 ^ (m - n)`. -/
theorem toNat_rotMask {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    (rotMask m n).toNat = 2 ^ (m - n) := by
  have hlt : 2 ^ (m - n) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [rotMask, Nat.mod_eq_of_lt hlt]

/-- Bit `k` (LSB-indexed) of `rotMask m n` (for `1 ≤ n ≤ m`) is `true` iff `k = m - n`. -/
theorem getLsbD_rotMask {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) (k : ℕ) :
    (rotMask m n).getLsbD k = decide (k = m - n) := by
  simp only [rotMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases hk : k < m
  · simp [hk, eq_comm]
  · have hne : k ≠ m - n := by omega
    simp [hk, hne]

/-- **Definition 2 (Abstract `R_n` Gate, `main.tex:374-381`)**:
given Boolean control `qc` and `m`-bit fractional data input `qd`, outputs `qd +_m rotMask m n`
(fixed-point modulo addition in `BitVec m`) when `qc = true`, and `qd` when `qc = false`. -/
def absR (m n : ℕ) (qc : Bool) (qd : BitVec m) : BitVec m :=
  if qc then qd + rotMask m n else qd

/-- Evaluating `absR m n` with control `false` leaves the data bit-vector unchanged. -/
@[simp]
theorem absR_false (m n : ℕ) (qd : BitVec m) : absR m n false qd = qd := by
  rfl

/-- Evaluating `absR m n` with control `true` adds `rotMask m n` modulo `2^m`. -/
@[simp]
theorem absR_true (m n : ℕ) (qd : BitVec m) : absR m n true qd = qd + rotMask m n := by
  rfl

/-- Abstract `R_n` gates commute on the same data wire. -/
theorem absR_comm (m n₁ n₂ : ℕ) (c₁ c₂ : Bool) (qd : BitVec m) :
    absR m n₁ c₁ (absR m n₂ c₂ qd) = absR m n₂ c₂ (absR m n₁ c₁ qd) := by
  cases c₁ <;> cases c₂
  · rfl
  · rfl
  · rfl
  · simp only [absR_true]
    rw [BitVec.add_assoc, BitVec.add_comm (rotMask m n₂), ← BitVec.add_assoc]

/-- Applying two abstract `R_{n+1}` gates with the same control equals one `R_n` gate
(`main.tex:633`: replacing `R_2` with two `R_3` gates). -/
theorem absR_succ_twice_eq {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m) (qc : Bool) (qd : BitVec m) :
    absR m (n + 1) qc (absR m (n + 1) qc qd) = absR m n qc qd := by
  cases qc with
  | false => rfl
  | true =>
    simp only [absR_true, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have h1 : 2 ^ (m - (n + 1)) + 2 ^ (m - (n + 1)) = 2 ^ (m - n) := by
      have hsub : m - n = (m - (n + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    have hlt : 2 ^ (m - n) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [BitVec.toNat_add, toNat_rotMask (by omega) (by omega), toNat_rotMask hn1 (by omega),
      h1, Nat.mod_eq_of_lt hlt]

/-- Abstract bit-vector counterexample to the `R_{n-1}` index slip at `main.tex:632`:
two `R_1` rotations wrap modulo `2^3` to `0#3`, whereas one `R_2` rotation yields `2#3`. -/
theorem absR_one_twice_ne_absR_two :
    absR 3 1 true (absR 3 1 true 0#3) ≠ absR 3 2 true 0#3 := by
  decide

/-- Example from `main.tex:343-344`: the fractional bit-vector `⟨.101⟩` (`5#3`) represents
rotation angle `2π · (1/2 + 0 + 1/8)`. -/
theorem rotAngle_example_101 :
    rotAngle (5#3) = 2 * π * ((1 : ℝ) / 2 + 0 + 1 / 8) := by
  simp only [rotAngle, fracVal, BitVec.toNat_ofNat]
  norm_num

/-- Example from `main.tex:328`: `R_4` induces a rotation of `π / 8` on `|1⟩`. -/
theorem rotAngle_example_R4 :
    rotAngle (absR 4 4 true 0#4) = π / 8 := by
  simp only [rotAngle, fracVal, absR_true, BitVec.zero_add,
    toNat_rotMask (m := 4) (n := 4) (by omega) (by omega)]
  norm_num
  ring

/-- Target fractional bit-vector `⟨.b_i b_{i+1} … b_m 0 … 0⟩^m` in **Property 1**
(`main.tex:405-413`) for 0-indexed qubit `i : Fin m` and Boolean input vector `b : Fin m → Bool`.
In LSB-0 indexing, bit `k` holds `b (i + (m - 1 - k))` if `i ≤ k`, and `false` otherwise. -/
def qftTarget (m : ℕ) (i : Fin m) (b : Fin m → Bool) : BitVec m :=
  Cslib.BitString.equivBitVec fun k ↦
    if h : i.val ≤ k.val then b ⟨i.val + (m - 1 - k.val), by omega⟩ else false

/-- LSB-indexed bit lookup on `qftTarget m i b`. -/
theorem getLsbD_qftTarget (m : ℕ) (i : Fin m) (b : Fin m → Bool) (k : ℕ) (hk : k < m) :
    (qftTarget m i b).getLsbD k =
      if h : i.val ≤ k then b ⟨i.val + (m - 1 - k), by omega⟩ else false := by
  rw [qftTarget, Cslib.BitString.getLsbD_equivBitVec _ ⟨k, hk⟩]

/-- Unsigned integer expansion of `qftTarget m i b` as a sum over controls `j ≥ i`. -/
theorem toNat_qftTarget (m : ℕ) (i : Fin m) (b : Fin m → Bool) :
    (qftTarget m i b).toNat =
      ∑ j : Fin m, if i.val ≤ j.val then (b j).toNat * 2 ^ (m - 1 - (j.val - i.val)) else 0 := by
  rw [qftTarget, Cslib.BitString.toNat_equivBitVec_eq_equivFin, Cslib.BitString.val_equivFin_eq_sum]
  have h1 : (∑ k : Fin m,
      ((if h : i.val ≤ k.val then b ⟨i.val + (m - 1 - k.val), by omega⟩ else false).toNat) *
        2 ^ k.val) =
      ∑ k ∈ univ.filter (fun k : Fin m ↦ i.val ≤ k.val),
        (if h : i.val ≤ k.val then (b ⟨i.val + (m - 1 - k.val), by omega⟩).toNat else 0) *
          2 ^ k.val := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have h2 : (∑ j : Fin m,
      if i.val ≤ j.val then (b j).toNat * 2 ^ (m - 1 - (j.val - i.val)) else 0) =
      ∑ j ∈ univ.filter (fun j : Fin m ↦ i.val ≤ j.val),
        (b j).toNat * 2 ^ (m - 1 - (j.val - i.val)) := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_nbij'
    (fun k ↦ if h : i.val ≤ k.val then ⟨i.val + (m - 1 - k.val), by omega⟩ else i)
    (fun j ↦ if _ : i.val ≤ j.val then ⟨m - 1 - (j.val - i.val), by omega⟩ else i)
    (fun k hk ↦ by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      simp only [hk, ↓reduceDIte]
      omega)
    (fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simp only [hj, ↓reduceDIte]
      omega)
    (fun k hk ↦ by
      simp only [mem_filter, mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte]
      have hk' : i.val ≤ i.val + (m - 1 - k.val) := by omega
      simp only [hk', ↓reduceDIte]
      ext
      dsimp only
      omega)
    (fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [hj, ↓reduceDIte]
      have hj' : i.val ≤ m - 1 - (j.val - i.val) := by omega
      simp only [hj', ↓reduceDIte]
      ext
      dsimp only
      omega)
    (fun k hk ↦ by
      simp only [mem_filter, mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte]
      congr 2
      omega)

/-- **Property 1 (QFT Correctness Property, `main.tex:405-413`)**:
an abstracted `m`-qubit QFT circuit with output functions `out` satisfies Property 1 iff for all
Boolean inputs `b` and all qubits `i : Fin m`, `out i b = qftTarget m i b`. -/
def SatisfiesProperty1 {m : ℕ} (out : Fin m → (Fin m → Bool) → BitVec m) : Prop :=
  ∀ (b : Fin m → Bool) (i : Fin m), out i b = qftTarget m i b

/-- Characterization of `SatisfiesProperty1`. -/
theorem satisfiesProperty1_iff {m : ℕ} (out : Fin m → (Fin m → Bool) → BitVec m) :
    SatisfiesProperty1 out ↔ ∀ (b : Fin m → Bool) (i : Fin m), out i b = qftTarget m i b :=
  Iff.rfl

/-- Concrete 3-qubit target outputs matching `main.tex:421-423`:
`q_1^3 = ⟨.b_1 b_2 b_3⟩`, `q_2^3 = ⟨.b_2 b_3 0⟩`, `q_3^3 = ⟨.b_3 0 0⟩`. -/
theorem qftTarget_three_examples (b : Fin 3 → Bool) :
    (qftTarget 3 0 b).toNat = (b 0).toNat * 4 + (b 1).toNat * 2 + (b 2).toNat ∧
    (qftTarget 3 1 b).toNat = (b 1).toNat * 4 + (b 2).toNat * 2 ∧
    (qftTarget 3 2 b).toNat = (b 2).toNat * 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [toNat_qftTarget, Fin.sum_univ_three]

/-- Static abstract wire type: `ctrl` for initial Boolean qubit wires (before `H`) and `data` for
fractional bit-vector wires (after `H`, `main.tex:388, 546`). -/
inductive WireType where
  /-- Boolean control wire (untransformed computational-basis input). -/
  | ctrl
  /-- Fractional `m`-bit-vector data wire (transformed phase state). -/
  | data
  deriving DecidableEq, Repr

/-- Abstract wire value during execution of a `QFTCircuit m`: either a Boolean control value or
an `m`-bit fractional bit-vector data value. -/
inductive AbstractWire (m : ℕ) where
  /-- Pre-Hadamard Boolean control wire carrying `val`. -/
  | ctrl (val : Bool)
  /-- Post-Hadamard fractional bit-vector wire carrying `phase`. -/
  | data (phase : BitVec m)
  deriving DecidableEq

/-- Erase the payload of an `AbstractWire m` to its static `WireType`. -/
def AbstractWire.wireType {m : ℕ} : AbstractWire m → WireType
  | .ctrl _ => .ctrl
  | .data _ => .data

/-- The wire type of `AbstractWire.ctrl b` is `WireType.ctrl`. -/
@[simp]
theorem AbstractWire.wireType_ctrl {m : ℕ} (b : Bool) :
    (AbstractWire.ctrl b : AbstractWire m).wireType = .ctrl := by
  rfl

/-- The wire type of `AbstractWire.data v` is `WireType.data`. -/
@[simp]
theorem AbstractWire.wireType_data {m : ℕ} (v : BitVec m) :
    (AbstractWire.data v : AbstractWire m).wireType = .data := by
  rfl

/-- Static wire-type check of a single `QFTGate m`. Returns `none` on any type error:
an `H` gate requires a `ctrl` input (producing `data`), and a controlled-`R_n` gate requires
`1 ≤ n ≤ m`, a `ctrl` control wire, and a `data` target wire. -/
def typeCheckGate {m : ℕ} (ty : Fin m → WireType) : QFTGate m → Option (Fin m → WireType)
  | .hadamard t =>
    match ty t with
    | .ctrl => some (Function.update ty t .data)
    | .data => none
  | .controlledR n c t _ =>
    if 1 ≤ n ∧ n ≤ m then
      match ty c, ty t with
      | .ctrl, .data => some ty
      | _, _ => none
    else
      none

/-- Static type-checking of `QFTGate.hadamard t` on a `ctrl` wire updates wire `t` to `data`. -/
theorem typeCheckGate_hadamard_ctrl {m : ℕ} (ty : Fin m → WireType) (t : Fin m)
    (ht : ty t = .ctrl) :
    typeCheckGate ty (.hadamard t) = some (Function.update ty t .data) := by
  simp [typeCheckGate, ht]

/-- Static type-checking of `QFTGate.hadamard t` on a `data` wire fails with `none`. -/
theorem typeCheckGate_hadamard_data {m : ℕ} (ty : Fin m → WireType) (t : Fin m)
    (ht : ty t = .data) :
    typeCheckGate ty (.hadamard t) = none := by
  simp [typeCheckGate, ht]

/-- Characterization of successful static type-checking for `QFTGate.hadamard t`. -/
theorem typeCheckGate_hadamard_eq_some_iff {m : ℕ} (ty ty' : Fin m → WireType) (t : Fin m) :
    typeCheckGate ty (.hadamard t) = some ty' ↔
      ty t = .ctrl ∧ ty' = Function.update ty t .data := by
  simp only [typeCheckGate]
  cases h : ty t <;> simp [eq_comm]

/-- Characterization of successful static type-checking for `QFTGate.controlledR`. -/
theorem typeCheckGate_controlledR_eq_some_iff {m : ℕ} (ty ty' : Fin m → WireType)
    (n : ℕ) (c t : Fin m) (hne : c ≠ t) :
    typeCheckGate ty (.controlledR n c t hne) = some ty' ↔
      (1 ≤ n ∧ n ≤ m) ∧ ty c = .ctrl ∧ ty t = .data ∧ ty' = ty := by
  simp only [typeCheckGate]
  split_ifs with hnm
  · cases hc : ty c <;> cases ht : ty t <;> simp [hnm, eq_comm]
  · simp [hnm]

/-- Static wire-type check of a sequence of `QFTGate m`s from initial wire types `ty`. -/
def typeCheckGates {m : ℕ} (ty : Fin m → WireType) : QFTCircuit m → Option (Fin m → WireType)
  | [] => some ty
  | g :: gs =>
    match typeCheckGate ty g with
    | none => none
    | some ty' => typeCheckGates ty' gs

/-- Type-checking the empty gate sequence preserves wire types. -/
@[simp]
theorem typeCheckGates_nil {m : ℕ} (ty : Fin m → WireType) :
    typeCheckGates ty [] = some ty := by
  rfl

/-- Type-checking a cons gate sequence binds `typeCheckGate` into `typeCheckGates`. -/
theorem typeCheckGates_cons {m : ℕ} (ty : Fin m → WireType) (g : QFTGate m) (gs : QFTCircuit m) :
    typeCheckGates ty (g :: gs) = (typeCheckGate ty g).bind (fun ty' ↦ typeCheckGates ty' gs) := by
  simp only [typeCheckGates]
  cases typeCheckGate ty g <;> rfl

/-- `typeCheckGates` distributes over circuit concatenation. -/
theorem typeCheckGates_append {m : ℕ} (ty : Fin m → WireType) (C D : QFTCircuit m) :
    typeCheckGates ty (C ++ D) = (typeCheckGates ty C).bind (fun ty' ↦ typeCheckGates ty' D) := by
  induction C generalizing ty with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, typeCheckGates]
    cases h : typeCheckGate ty g with
    | none => rfl
    | some ty' => exact ih ty'

/-- A `QFTCircuit m` is statically well-typed under the rotational abstraction iff starting from
all `ctrl` wires every gate type-checks and every final output wire has type `data`
(`main.tex:388, 411`). -/
def WellTypedCircuit {m : ℕ} (C : QFTCircuit m) : Prop :=
  typeCheckGates (fun _ ↦ WireType.ctrl) C = some (fun _ ↦ WireType.data)

/-- Equivalence unfolding `WellTypedCircuit` in terms of `typeCheckGates`. -/
theorem wellTypedCircuit_iff {m : ℕ} (C : QFTCircuit m) :
    WellTypedCircuit C ↔ typeCheckGates (fun _ ↦ WireType.ctrl) C = some (fun _ ↦ WireType.data) :=
  Iff.rfl

/-- One step of abstract execution of a `QFTGate m` on an abstract wire state. -/
def stepAbstractGate {m : ℕ} (s : Fin m → AbstractWire m) :
    QFTGate m → Option (Fin m → AbstractWire m)
  | .hadamard t =>
    match s t with
    | .ctrl qc => some (Function.update s t (.data (absH m qc)))
    | .data _ => none
  | .controlledR n c t _ =>
    if 1 ≤ n ∧ n ≤ m then
      match s c, s t with
      | .ctrl qc, .data qd => some (Function.update s t (.data (absR m n qc qd)))
      | _, _ => none
    else
      none

/-- Abstract execution of `QFTGate.hadamard t` on a `ctrl` wire updates wire `t` via `absH`. -/
theorem stepAbstractGate_hadamard_ctrl {m : ℕ} (s : Fin m → AbstractWire m) (t : Fin m)
    (qc : Bool) (ht : s t = .ctrl qc) :
    stepAbstractGate s (.hadamard t) = some (Function.update s t (.data (absH m qc))) := by
  simp [stepAbstractGate, ht]

/-- Abstract execution of `QFTGate.controlledR` on a `ctrl` control and `data` target updates
wire `t` via `absR`. -/
theorem stepAbstractGate_controlledR_ctrl_data {m n : ℕ} (s : Fin m → AbstractWire m)
    (c t : Fin m) (hne : c ≠ t) (qc : Bool) (qd : BitVec m)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) (hc : s c = .ctrl qc) (ht : s t = .data qd) :
    stepAbstractGate s (.controlledR n c t hne) =
      some (Function.update s t (.data (absR m n qc qd))) := by
  simp [stepAbstractGate, hn1, hnm, hc, ht]

/-- Characterization of successful `stepAbstractGate` for `QFTGate.hadamard`. -/
theorem stepAbstractGate_hadamard_eq_some_iff {m : ℕ} (s s' : Fin m → AbstractWire m) (t : Fin m) :
    stepAbstractGate s (.hadamard t) = some s' ↔
      ∃ qc, s t = .ctrl qc ∧ s' = Function.update s t (.data (absH m qc)) := by
  simp only [stepAbstractGate]
  cases h : s t <;> simp [eq_comm]

/-- Characterization of successful `stepAbstractGate` for `QFTGate.controlledR`. -/
theorem stepAbstractGate_controlledR_eq_some_iff {m n : ℕ} (s s' : Fin m → AbstractWire m)
    (c t : Fin m) (hne : c ≠ t) :
    stepAbstractGate s (.controlledR n c t hne) = some s' ↔
      (1 ≤ n ∧ n ≤ m) ∧
      ∃ qc qd, s c = .ctrl qc ∧ s t = .data qd ∧
        s' = Function.update s t (.data (absR m n qc qd)) := by
  simp only [stepAbstractGate]
  split_ifs with hnm
  · cases hc : s c <;> cases ht : s t <;> simp [hnm, eq_comm]
  · simp [hnm]

/-- Abstract execution of a sequence of `QFTGate m`s from an abstract wire state `s`. -/
def runAbstractGates {m : ℕ} (s : Fin m → AbstractWire m) :
    QFTCircuit m → Option (Fin m → AbstractWire m)
  | [] => some s
  | g :: gs =>
    match stepAbstractGate s g with
    | none => none
    | some s' => runAbstractGates s' gs

/-- Abstract execution of the empty circuit returns `some s`. -/
@[simp]
theorem runAbstractGates_nil {m : ℕ} (s : Fin m → AbstractWire m) :
    runAbstractGates s [] = some s := by
  rfl

/-- Abstract execution of a cons circuit binds `stepAbstractGate` into `runAbstractGates`. -/
theorem runAbstractGates_cons {m : ℕ} (s : Fin m → AbstractWire m) (g : QFTGate m)
    (gs : QFTCircuit m) :
    runAbstractGates s (g :: gs) =
      (stepAbstractGate s g).bind (fun s' ↦ runAbstractGates s' gs) := by
  simp only [runAbstractGates]
  cases stepAbstractGate s g <;> rfl

/-- `runAbstractGates` distributes over circuit concatenation. -/
theorem runAbstractGates_append {m : ℕ} (s : Fin m → AbstractWire m) (C D : QFTCircuit m) :
    runAbstractGates s (C ++ D) = (runAbstractGates s C).bind (fun s' ↦ runAbstractGates s' D) := by
  induction C generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, runAbstractGates]
    cases h : stepAbstractGate s g with
    | none => rfl
    | some s' => exact ih s'

/-- Extract all final `BitVec m` outputs from an abstract wire state, returning `none` (a type
error) if any wire remained of type `ctrl`. -/
def extractDataWires {m : ℕ} (s : Fin m → AbstractWire m) : Option (Fin m → BitVec m) :=
  if h : ∀ i : Fin m, (s i).wireType = .data then
    some fun i ↦
      match hs : s i with
      | .data v => v
      | .ctrl _ =>
        absurd (by simpa [hs, AbstractWire.wireType] using h i) (by decide : WireType.ctrl ≠ .data)
  else
    none

/-- `extractDataWires s = some out` iff every wire `i` holds `AbstractWire.data (out i)`. -/
theorem extractDataWires_eq_some_iff {m : ℕ} (s : Fin m → AbstractWire m)
    (out : Fin m → BitVec m) :
    extractDataWires s = some out ↔ s = fun i ↦ AbstractWire.data (out i) := by
  constructor
  · intro h
    unfold extractDataWires at h
    split_ifs at h with hty
    simp only [Option.some.injEq] at h
    funext i
    have hi := congrFun h i
    split at hi
    · rename_i v hsi
      rw [hsi, hi]
    · rename_i b hsi
      have hcontra := hty i
      simp [hsi] at hcontra
  · intro h
    subst h
    unfold extractDataWires
    have hty : ∀ i : Fin m, (AbstractWire.data (out i)).wireType = .data := fun _ ↦ rfl
    simp [hty]

/-- Full abstract execution of a `QFTCircuit m` on Boolean input assignment `b : Fin m → Bool`:
returns `none` iff verification generates a type error, and `some out` with `out : Fin m → BitVec m`
otherwise. -/
def execAbstractCircuit {m : ℕ} (C : QFTCircuit m) (b : Fin m → Bool) :
    Option (Fin m → BitVec m) :=
  (runAbstractGates (fun i ↦ .ctrl (b i)) C).bind extractDataWires

/-- Characterization of successful `execAbstractCircuit C b = some out` via `runAbstractGates`. -/
theorem execAbstractCircuit_eq_some_iff {m : ℕ} (C : QFTCircuit m) (b : Fin m → Bool)
    (out : Fin m → BitVec m) :
    execAbstractCircuit C b = some out ↔
      runAbstractGates (fun i ↦ .ctrl (b i)) C = some (fun i ↦ .data (out i)) := by
  unfold execAbstractCircuit
  cases hrun : runAbstractGates (fun i ↦ .ctrl (b i)) C with
  | none => simp
  | some s' =>
    simp only [Option.bind_some, extractDataWires_eq_some_iff, Option.some.injEq]

/-- Single-gate abstract execution commutes with wire-type erasure. -/
theorem map_wireType_stepAbstractGate {m : ℕ} (s : Fin m → AbstractWire m) (g : QFTGate m) :
    (stepAbstractGate s g).map (fun s' i ↦ (s' i).wireType) =
      typeCheckGate (fun i ↦ (s i).wireType) g := by
  cases g with
  | hadamard t =>
    simp only [stepAbstractGate, typeCheckGate]
    cases hst : s t with
    | ctrl qc =>
      simp only [AbstractWire.wireType, Option.map_some, Option.some.injEq]
      funext i
      by_cases hi : i = t <;> simp [hi]
    | data qd => simp [AbstractWire.wireType]
  | controlledR n c t hne =>
    simp only [stepAbstractGate, typeCheckGate]
    split_ifs with hnm
    · cases hsc : s c <;> cases hst : s t <;> simp only [AbstractWire.wireType, Option.map_none,
        Option.map_some, Option.some.injEq]
      funext i
      by_cases hi : i = t
      · simp [hi, hst]
      · simp [hi]
    · rfl

/-- Multi-gate abstract execution commutes with wire-type erasure. -/
theorem map_wireType_runAbstractGates {m : ℕ} (s : Fin m → AbstractWire m) (C : QFTCircuit m) :
    (runAbstractGates s C).map (fun s' i ↦ (s' i).wireType) =
      typeCheckGates (fun i ↦ (s i).wireType) C := by
  induction C generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [runAbstractGates, typeCheckGates]
    have hstep := map_wireType_stepAbstractGate s g
    cases hs : stepAbstractGate s g with
    | none =>
      rw [hs] at hstep
      simp only [Option.map_none] at hstep
      rw [← hstep]
      rfl
    | some s' =>
      rw [hs] at hstep
      simp only [Option.map_some] at hstep
      rw [← hstep]
      exact ih s'

/-- Extracting `BitVec m` data wires succeeds iff every wire has type `data`. -/
theorem extractDataWires_isSome_iff {m : ℕ} (s : Fin m → AbstractWire m) :
    (extractDataWires s).isSome ↔ (fun i ↦ (s i).wireType) = (fun _ ↦ WireType.data) := by
  simp only [extractDataWires, funext_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Static typing independence: abstract execution succeeds without a type error on input `b` iff
`C` satisfies `WellTypedCircuit C` (independent of `b`). -/
theorem execAbstractCircuit_isSome_iff_wellTyped {m : ℕ} (C : QFTCircuit m) (b : Fin m → Bool) :
    (execAbstractCircuit C b).isSome ↔ WellTypedCircuit C := by
  unfold execAbstractCircuit WellTypedCircuit
  have hmap : (runAbstractGates (fun i ↦ AbstractWire.ctrl (b i)) C).map
      (fun s' i ↦ (s' i).wireType) = typeCheckGates (fun _ ↦ WireType.ctrl) C :=
    map_wireType_runAbstractGates (fun i ↦ AbstractWire.ctrl (b i)) C
  cases hrun : runAbstractGates (fun i ↦ AbstractWire.ctrl (b i)) C with
  | none =>
    rw [hrun] at hmap
    simp only [Option.map_none] at hmap
    rw [← hmap]
    simp
  | some s' =>
    rw [hrun] at hmap
    simp only [Option.map_some] at hmap
    simp only [Option.bind_some, extractDataWires_isSome_iff]
    rw [← hmap]
    simp

/-- A `QFTCircuit m` passes rotational-abstraction verification iff abstract execution succeeds
without type errors on every Boolean input and its outputs satisfy Property 1. -/
def PassesVerification {m : ℕ} (C : QFTCircuit m) : Prop :=
  ∃ out : Fin m → (Fin m → Bool) → BitVec m,
    (∀ b, execAbstractCircuit C b = some fun i ↦ out i b) ∧ SatisfiesProperty1 out

/-- `PassesVerification C` holds iff `execAbstractCircuit C b = some (fun i ↦ qftTarget m i b)`
for every Boolean input `b`. -/
theorem passesVerification_iff {m : ℕ} (C : QFTCircuit m) :
    PassesVerification C ↔
      ∀ b : Fin m → Bool, execAbstractCircuit C b = some (fun i ↦ qftTarget m i b) := by
  constructor
  · rintro ⟨out, hexec, hprop⟩ b
    rw [hexec b]
    congr 1
    funext i
    exact hprop b i
  · intro h
    exact ⟨fun i b ↦ qftTarget m i b, h, fun _ _ ↦ rfl⟩

/-- Any circuit that passes verification is statically well-typed. -/
theorem PassesVerification.wellTyped {m : ℕ} {C : QFTCircuit m} (h : PassesVerification C) :
    WellTypedCircuit C := by
  rw [passesVerification_iff] at h
  have h0 := h (fun _ ↦ false)
  exact (execAbstractCircuit_isSome_iff_wellTyped C (fun _ ↦ false)).mp (by simp [h0])

end Papers.arxiv_2301_00737
