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

public import Papers.arxiv_2310_17762.StackProgram
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import Papers.arxiv_2310_17762.OracleCircuit
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.FinCases

/-!
# Shift-Register Hardware Logic for the Frandsen–Miltersen Stack Machine

Constructs the pure De Morgan (`signature`) one-step transition circuit `stepLogicCircuit`
realizing `execStackOp` from `StackProgram.lean`, along with reusable Boolean combinator circuits
and flat hardware-state encoding lemmas.

## Main definitions

* `constBitCircuit`, `muxOneHotCircuit`, `addrEqCircuit`: reusable Boolean circuit combinators.
* `stateWidth`, `encodeHState`: flat bit-vector representation of `StackMachineState`
  (`stack`, `mem`, one-hot `mPtr`, one-hot `aPtr`, `qBuf`, one-hot `qPtr`).
* `stepInWidth`, `packStepIn`, `stepLogicCircuit`: pure De Morgan one-step hardware circuit taking
  4 opcode bits, the `(s + 1) * ⌈log₂(n + s)⌉`-bit address tape, the current hardware state,
  and the 1-bit oracle answer, and outputting the next hardware state.

## Main results

* `computableCircuitCode_mapOp_toOracle`: lifts polynomial-time circuit-code generation from
  `signature` to `oracleSignature`.
* `eval_stepLogicCircuit`: exact one-step semantic agreement of `stepLogicCircuit` with
  `execStackOp` whenever `StackStepSafe` holds.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Lifting `ComputableCircuitCode` Across `toOracle` -/

/-- Lifting a polynomial-time De Morgan circuit family along `toOracle` yields a polynomial-time
oracle-circuit family. -/
theorem computableCircuitCode_mapOp_toOracle {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {c : (a : α) → Circuit signature (n a) (m a)}
    (hc : Circuit.ComputableCircuitCode c enc Boolean.encOp) :
    Circuit.ComputableCircuitCode (fun a => (c a).mapOp toOracle) enc encOracleOp := by
  apply Circuit.computableCircuitCode_of_computableInPolyTime
  have hcode : ComputableInPolyTime (fun a => (c a).code) enc Boolean.encCode :=
    hc.computableInPolyTime
  have hbase : ComputableInPolyTime (fun op : Boolean.Op => OracleOp.base op)
      Boolean.encOp encOracleOp :=
    computableInPolyTime_sumToOracleOp.comp (ComputableInPolyTime.sumInl encOp encUnary)
  have hgate : ComputableInPolyTime
      (fun g : Boolean.Op × List ℕ => (OracleOp.base g.1, g.2))
      (encPair Boolean.encOp (encList encNat)) (encPair encOracleOp (encList encNat)) :=
    (hbase.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hres := ((ComputableInPolyTime.map hgate).comp hcode.fst').prod hcode.snd'
  refine hres.of_enc_eq fun a => ?_
  change encOracleCode ((c a).mapOp toOracle).code = _
  rw [Circuit.code_mapOp]
  rfl

/-! ### Elementary Boolean Combinator Circuits -/

/-- Single 2-input `OR` gate circuit. -/
def or2Gate : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate (σ := signature) .or ![0, 1]

/-- Single 2-input `AND` gate circuit. -/
def and2Gate : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate (σ := signature) .and ![0, 1]

/-- Single 1-input `NOT` gate circuit. -/
def not1Gate : Circuit signature 1 1 :=
  Circuit.oneGate (σ := signature) .not fun _ => 0

/-- Constant-bit circuit on `m` inputs. -/
@[expose] def constBitCircuit (m : ℕ) (b : Bool) : Circuit signature m 1 :=
  Circuit.oneGate (σ := signature) (.const b) Fin.elim0

private theorem fin_append_zero (u v : Fin 1 → Bool) : Fin.append u v 0 = u 0 :=
  Fin.append_left u v 0

private theorem fin_append_one (u v : Fin 1 → Bool) : Fin.append u v 1 = v 0 :=
  Fin.append_right u v 0

/-- Evaluation of the 2-input `OR` gate `or2Gate`. -/
theorem eval_or2Gate (x : Fin (1 + 1) → Bool) :
    or2Gate.eval interpretation x 0 = (x 0 || x 1) := by
  simp [or2Gate, Circuit.eval_oneGate, interpretation]

/-- Evaluation of the 2-input `AND` gate `and2Gate`. -/
theorem eval_and2Gate (x : Fin (1 + 1) → Bool) :
    and2Gate.eval interpretation x 0 = (x 0 && x 1) := by
  simp [and2Gate, Circuit.eval_oneGate, interpretation]

/-- Evaluation of the 1-input `NOT` gate `not1Gate`. -/
theorem eval_not1Gate (x : Fin 1 → Bool) :
    not1Gate.eval interpretation x 0 = !x 0 := by
  simp [not1Gate, Circuit.eval_oneGate, interpretation]

/-- Evaluation of `constBitCircuit m b`. -/
theorem eval_constBitCircuit (m : ℕ) (b : Bool) (x : Fin m → Bool) :
    (constBitCircuit m b).eval interpretation x 0 = b := by
  simp [constBitCircuit, Circuit.eval_oneGate, interpretation]

/-- Polynomial-time code generation for `constBitCircuit`. -/
theorem computableCircuitCode_constBit {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} (b : Bool) (hm : ComputableInPolyTime m enc encNat) :
    Circuit.ComputableCircuitCode (fun a => constBitCircuit (m a) b) enc Boolean.encOp :=
  Circuit.computableCircuitCode_of_computableInPolyTime
    (Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := Boolean.encOp)
      (.const b) hm fun j => j.elim0)

/-- Balanced `OR` tree over a list of 1-output circuits. -/
@[expose] def orListCircuit (m : ℕ) (cs : List (Circuit signature m 1)) : Circuit signature m 1 :=
  Circuit.balanced or2Gate (constBitCircuit m false) cs

/-- Balanced `AND` tree over a list of 1-output circuits. -/
@[expose] def andListCircuit (m : ℕ) (cs : List (Circuit signature m 1)) : Circuit signature m 1 :=
  Circuit.balanced and2Gate (constBitCircuit m true) cs

private theorem fin_append_val_lt {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    (i : Fin (a + b)) (hi : i.val < a) :
    Fin.append u v i = u ⟨i.val, hi⟩ :=
  (congrArg (Fin.append u v) (Fin.ext rfl : i = Fin.castAdd b ⟨i.val, hi⟩)).trans
    (Fin.append_left u v _)

private theorem fin_append_val_ge {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    (i : Fin (a + b)) (hi : a ≤ i.val) :
    Fin.append u v i = v ⟨i.val - a, by omega⟩ :=
  (congrArg (Fin.append u v)
    (Fin.ext (by simp; omega) : i = Fin.natAdd a ⟨i.val - a, by omega⟩)).trans
    (Fin.append_right u v _)

private theorem eval_orListCircuit_eq_true {m : ℕ} (cs : List (Circuit signature m 1))
    (x : Fin m → Bool) :
    (orListCircuit m cs).eval interpretation x 0 = true ↔
      ∃ c ∈ cs, c.eval interpretation x 0 = true := by
  unfold orListCircuit Circuit.balanced
  refine List.balancedFold_induction
    (op := fun C D => or2Gate.comp (C.append D))
    (e := constBitCircuit m false)
    (f := fun C => C)
    (p := fun l (C : Circuit signature m 1) =>
      C.eval interpretation x 0 = true ↔ ∃ c ∈ l, c.eval interpretation x 0 = true)
    (by simp [eval_constBitCircuit])
    (fun c => by simp)
    (fun l₁ l₂ C D _ _ hC hD => ?_) cs
  simp only [Circuit.eval_comp, eval_or2Gate, Circuit.eval_append, fin_append_zero, fin_append_one,
    Bool.or_eq_true, List.mem_append, hC, hD]
  constructor
  · rintro (⟨c, h1, h2⟩ | ⟨c, h1, h2⟩)
    · exact ⟨c, Or.inl h1, h2⟩
    · exact ⟨c, Or.inr h1, h2⟩
  · rintro ⟨c, h1 | h1, h2⟩
    · exact Or.inl ⟨c, h1, h2⟩
    · exact Or.inr ⟨c, h1, h2⟩

private theorem eval_andListCircuit_eq_true {m : ℕ} (cs : List (Circuit signature m 1))
    (x : Fin m → Bool) :
    (andListCircuit m cs).eval interpretation x 0 = true ↔
      ∀ c ∈ cs, c.eval interpretation x 0 = true := by
  unfold andListCircuit Circuit.balanced
  refine List.balancedFold_induction
    (op := fun C D => and2Gate.comp (C.append D))
    (e := constBitCircuit m true)
    (f := fun C => C)
    (p := fun l (C : Circuit signature m 1) =>
      C.eval interpretation x 0 = true ↔ ∀ c ∈ l, c.eval interpretation x 0 = true)
    (by simp [eval_constBitCircuit])
    (fun c => by simp)
    (fun l₁ l₂ C D _ _ hC hD => ?_) cs
  simp only [Circuit.eval_comp, eval_and2Gate, Circuit.eval_append, fin_append_zero, fin_append_one,
    Bool.and_eq_true, List.mem_append, hC, hD]
  constructor
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩

/-- One-hot multiplexer: `⋁_{j < k} (sel j ∧ vals j)`. -/
@[expose] def muxOneHotCircuit {m k : ℕ} (sel vals : Fin k → Circuit signature m 1) :
    Circuit signature m 1 :=
  orListCircuit m (List.ofFn fun j => and2Gate.comp ((sel j).append (vals j)))

/-- Evaluation of `muxOneHotCircuit` when `sel` is one-hot at `idx`. -/
theorem eval_muxOneHotCircuit {m k : ℕ} (sel vals : Fin k → Circuit signature m 1)
    (x : Fin m → Bool) (idx : Fin k)
    (hoh : ∀ j : Fin k, (sel j).eval interpretation x 0 = decide (j = idx)) :
    (muxOneHotCircuit sel vals).eval interpretation x 0 = (vals idx).eval interpretation x 0 := by
  apply Bool.eq_iff_iff.mpr
  unfold muxOneHotCircuit
  rw [eval_orListCircuit_eq_true]
  constructor
  · rintro ⟨c, hc, hce⟩
    rw [List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    simp only [Circuit.eval_comp, eval_and2Gate, Circuit.eval_append, fin_append_zero,
      fin_append_one, Bool.and_eq_true, hoh j, decide_eq_true_eq] at hce
    obtain ⟨rfl, hv⟩ := hce
    exact hv
  · intro hv
    refine ⟨and2Gate.comp ((sel idx).append (vals idx)), List.mem_ofFn.mpr ⟨idx, rfl⟩, ?_⟩
    simp [Circuit.eval_comp, eval_and2Gate, Circuit.eval_append, fin_append_zero, fin_append_one,
      hoh idx, hv]

/-- When every selector wire of `muxOneHotCircuit` evaluates to `false`, the output is `false`. -/
theorem eval_muxOneHotCircuit_all_false {m k : ℕ} (sel vals : Fin k → Circuit signature m 1)
    (x : Fin m → Bool)
    (hfalse : ∀ j : Fin k, (sel j).eval interpretation x 0 = false) :
    (muxOneHotCircuit sel vals).eval interpretation x 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  unfold muxOneHotCircuit at htrue
  rw [eval_orListCircuit_eq_true] at htrue
  obtain ⟨c, hc, hce⟩ := htrue
  rw [List.mem_ofFn] at hc
  obtain ⟨j, rfl⟩ := hc
  simp [Circuit.eval_comp, eval_and2Gate, Circuit.eval_append, fin_append_zero, fin_append_one,
    hfalse j] at hce

/-- Polynomial-time code generation for `muxOneHotCircuit`. -/
theorem computableCircuitCode_muxOneHot {α : Type} {enc : α ↪ List Bool}
    {m k : α → ℕ}
    {sel vals : (a : α) → Fin (k a) → Circuit signature (m a) 1}
    (hm : ComputableInPolyTime m enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hsel : Circuit.ComputableCircuitCode (fun q : Σ a, Fin (k a) => sel q.1 q.2)
      (Circuit.encWithFinUnary enc k) Boolean.encOp)
    (hvals : Circuit.ComputableCircuitCode (fun q : Σ a, Fin (k a) => vals q.1 q.2)
      (Circuit.encWithFinUnary enc k) Boolean.encOp) :
    Circuit.ComputableCircuitCode (fun a => muxOneHotCircuit (sel a) (vals a))
      enc Boolean.encOp := by
  unfold muxOneHotCircuit orListCircuit
  apply Circuit.computableCircuitCode_balanced hm
    (Circuit.computableCircuitCode_const or2Gate) (computableCircuitCode_constBit false hm)
  have hleaves : ComputableInPolyTime
      (fun a => List.ofFn fun j : Fin (k a) => (and2Gate.comp ((sel a j).append (vals a j))).code)
      enc (encList Boolean.encCode) := by
    apply Circuit.computableInPolyTime_ofFn_unary hk
    let encQ := Circuit.encWithFinUnary enc k
    have hmQ : ComputableInPolyTime (fun q : Σ a, Fin (k a) => m q.1) encQ encNat :=
      hm.comp (Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn := encQ)))
    have hc : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (k a) => and2Gate.comp ((sel q.1 q.2).append (vals q.1 q.2)))
        encQ Boolean.encOp :=
      Circuit.computableCircuitCode_comp hmQ (Circuit.computableCircuitCode_const and2Gate)
        (Circuit.computableCircuitCode_append hmQ hsel hvals)
    exact hc.computableInPolyTime
  refine hleaves.of_enc_eq fun a => ?_
  congr 1
  simp [List.map_ofFn]
  rfl

/-- Address equality test: checks that the `b` input wires `bits 0, ..., bits (b - 1)` match
the binary expansion of `target`. -/
@[expose] def addrEqCircuit (m b target : ℕ) (bits : Fin b → Fin m) : Circuit signature m 1 :=
  andListCircuit m (List.ofFn fun k : Fin b =>
    if target.testBit k.val then Circuit.wiring signature (fun _ => bits k)
    else not1Gate.comp (Circuit.wiring signature fun _ => bits k))

/-- Balanced-`AND` expansion of `addrEqCircuit`. -/
theorem addrEqCircuit_eq (m b target : ℕ) (bits : Fin b → Fin m) :
    addrEqCircuit m b target bits =
      Circuit.balanced and2Gate (constBitCircuit m true) (List.ofFn fun k : Fin b =>
        if target.testBit k.val then Circuit.wiring signature (fun _ => bits k)
        else not1Gate.comp (Circuit.wiring signature fun _ => bits k)) := rfl

/-- Evaluation of `addrEqCircuit` against a `b`-bit binary address. -/
theorem eval_addrEqCircuit {m b target a : ℕ} {bits : Fin b → Fin m}
    (x : Fin m → Bool) (ha : a < 2 ^ b) (ht : target < 2 ^ b)
    (hbits : ∀ k : Fin b, x (bits k) = a.testBit k.val) :
    (addrEqCircuit m b target bits).eval interpretation x 0 = decide (a = target) := by
  apply Bool.eq_iff_iff.mpr
  unfold addrEqCircuit
  rw [eval_andListCircuit_eq_true, decide_eq_true_eq, ← eq_iff_forall_testBit_lt ha ht]
  constructor
  · intro hall k
    have hk := hall _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    by_cases htbit : target.testBit k.val = true
    · simp only [htbit, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply, hbits k] at hk
      rw [hk, htbit]
    · have htf : target.testBit k.val = false := Bool.eq_false_iff.mpr htbit
      simp only [htf, Bool.false_eq_true, ↓reduceIte, Circuit.eval_comp, eval_not1Gate,
        Circuit.eval_wiring, Function.comp_apply, hbits k, Bool.not_eq_true'] at hk
      rw [hk, htf]
  · intro hall c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨k, rfl⟩ := hc
    have hbit := hall k
    by_cases htbit : target.testBit k.val = true
    · simp [htbit, Circuit.eval_wiring, hbits k, hbit]
    · simp [htbit, Circuit.eval_comp, eval_not1Gate, Circuit.eval_wiring, hbits k, hbit]

/-! ### Hardware State Layout and Constant Gate-Level Control Gadgets -/

/-- Total number of bits in the fixed-width hardware state `(S, M, mPtr, aPtr, Q, qPtr)`. -/
@[expose] def stateWidth (n s W : ℕ) : ℕ :=
  W + (n + s) + (s + 1) + (s + 2) + s + (s + 1)

/-- Closed formula for `stateWidth`. -/
theorem stateWidth_eq (n s W : ℕ) :
    stateWidth n s W = W + (n + s) + (s + 1) + (s + 2) + s + (s + 1) := rfl

/-- Bit-vector encoding of an abstract `StackMachineState` into `Fin (stateWidth n s W) → Bool`. -/
@[expose] def encodeHState (n s W : ℕ) (st : StackMachineState)
    (idx : Fin (stateWidth n s W)) : Bool :=
  if idx.val < W then
    st.stack.getD idx.val false
  else if idx.val < W + (n + s) then
    st.mem.getD (idx.val - W) false
  else if idx.val < W + (n + s) + (s + 1) then
    decide (idx.val - (W + (n + s)) = st.mPtr)
  else if idx.val < W + (n + s) + (s + 1) + (s + 2) then
    decide (idx.val - (W + (n + s) + (s + 1)) = st.aPtr)
  else if idx.val < W + (n + s) + (s + 1) + (s + 2) + s then
    st.qBuf.getD (idx.val - (W + (n + s) + (s + 1) + (s + 2))) false
  else
    decide (idx.val - (W + (n + s) + (s + 1) + (s + 2) + s) = st.qBuf.length)

/-- Piecewise formula for `encodeHState`. -/
theorem encodeHState_eq (n s W : ℕ) (st : StackMachineState)
    (idx : Fin (stateWidth n s W)) :
    encodeHState n s W st idx =
      if idx.val < W then st.stack.getD idx.val false
      else if idx.val < W + (n + s) then st.mem.getD (idx.val - W) false
      else if idx.val < W + (n + s) + (s + 1) then
        decide (idx.val - (W + (n + s)) = st.mPtr)
      else if idx.val < W + (n + s) + (s + 1) + (s + 2) then
        decide (idx.val - (W + (n + s) + (s + 1)) = st.aPtr)
      else if idx.val < W + (n + s) + (s + 1) + (s + 2) + s then
        st.qBuf.getD (idx.val - (W + (n + s) + (s + 1) + (s + 2))) false
      else
        decide (idx.val - (W + (n + s) + (s + 1) + (s + 2) + s) = st.qBuf.length) := rfl

/-- Input width of `stepLogicCircuit n s W`: 4 opcode bits, `(s + 1) * ⌈log₂(n + s)⌉` address
bits, `stateWidth n s W` state bits, and 1 oracle-answer bit. -/
@[expose] def stepInWidth (n s W : ℕ) : ℕ :=
  4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W + 1

/-- Closed formula for `stepInWidth`. -/
theorem stepInWidth_eq (n s W : ℕ) :
    stepInWidth n s W = 4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W + 1 := rfl

/-- Stack-register projection of `encodeHState`. -/
theorem encodeHState_S {n s W : ℕ} (st : StackMachineState) (i : ℕ) (hi : i < W) :
    encodeHState n s W st ⟨i, by unfold stateWidth; omega⟩ = st.stack.getD i false := by
  simp [encodeHState, hi]

/-- Memory-register projection of `encodeHState`. -/
theorem encodeHState_M {n s W : ℕ} (st : StackMachineState) (i : ℕ) (hi : i < n + s) :
    encodeHState n s W st ⟨W + i, by unfold stateWidth; omega⟩ = st.mem.getD i false := by
  have h1 : ¬W + i < W := by omega
  have h2 : W + i < W + (n + s) := by omega
  simp [encodeHState, h1, h2]

/-- One-hot `mPtr` projection of `encodeHState`. -/
theorem encodeHState_mPtr {n s W : ℕ} (st : StackMachineState) (j : ℕ) (hj : j < s + 1) :
    encodeHState n s W st ⟨W + (n + s) + j, by unfold stateWidth; omega⟩ =
      decide (j = st.mPtr) := by
  have h1 : ¬W + (n + s) + j < W := by omega
  have h2 : ¬W + (n + s) + j < W + (n + s) := by omega
  have h3 : W + (n + s) + j < W + (n + s) + (s + 1) := by omega
  simp [encodeHState, h1, h2, h3]

/-- One-hot `aPtr` projection of `encodeHState`. -/
theorem encodeHState_aPtr {n s W : ℕ} (st : StackMachineState) (j : ℕ) (hj : j < s + 2) :
    encodeHState n s W st ⟨W + (n + s) + (s + 1) + j, by unfold stateWidth; omega⟩ =
      decide (j = st.aPtr) := by
  have h1 : ¬W + (n + s) + (s + 1) + j < W := by omega
  have h2 : ¬W + (n + s) + (s + 1) + j < W + (n + s) := by omega
  have h3 : ¬W + (n + s) + (s + 1) + j < W + (n + s) + (s + 1) := by omega
  have h4 : W + (n + s) + (s + 1) + j < W + (n + s) + (s + 1) + (s + 2) := by omega
  simp [encodeHState, h1, h2, h3, h4]

/-- Query-buffer projection of `encodeHState`. -/
theorem encodeHState_Q {n s W : ℕ} (st : StackMachineState) (j : ℕ) (hj : j < s) :
    encodeHState n s W st ⟨W + (n + s) + (s + 1) + (s + 2) + j, by unfold stateWidth; omega⟩ =
      st.qBuf.getD j false := by
  have h1 : ¬W + (n + s) + (s + 1) + (s + 2) + j < W := by omega
  have h2 : ¬W + (n + s) + (s + 1) + (s + 2) + j < W + (n + s) := by omega
  have h3 : ¬W + (n + s) + (s + 1) + (s + 2) + j < W + (n + s) + (s + 1) := by omega
  have h4 : ¬W + (n + s) + (s + 1) + (s + 2) + j < W + (n + s) + (s + 1) + (s + 2) := by omega
  have h5 : W + (n + s) + (s + 1) + (s + 2) + j < W + (n + s) + (s + 1) + (s + 2) + s := by omega
  simp [encodeHState, h1, h2, h3, h4, h5]

/-- One-hot `qPtr` projection of `encodeHState`. -/
theorem encodeHState_qPtr {n s W : ℕ} (st : StackMachineState) (j : ℕ) (hj : j < s + 1) :
    encodeHState n s W st
      ⟨W + (n + s) + (s + 1) + (s + 2) + s + j, by unfold stateWidth; omega⟩ =
      decide (j = st.qBuf.length) := by
  have h1 : ¬W + (n + s) + (s + 1) + (s + 2) + s + j < W := by omega
  have h2 : ¬W + (n + s) + (s + 1) + (s + 2) + s + j < W + (n + s) := by omega
  have h3 : ¬W + (n + s) + (s + 1) + (s + 2) + s + j < W + (n + s) + (s + 1) := by omega
  have h4 : ¬W + (n + s) + (s + 1) + (s + 2) + s + j <
      W + (n + s) + (s + 1) + (s + 2) := by omega
  have h5 : ¬W + (n + s) + (s + 1) + (s + 2) + s + j <
      W + (n + s) + (s + 1) + (s + 2) + s := by omega
  simp [encodeHState, h1, h2, h3, h4, h5]

/-! #### Constant-Size Boolean Control & Register-Update Core Circuits -/

/-- Helper to build a 1-output circuit from a `Formula signature k`. -/
private abbrev fIn {k : ℕ} (i : Fin k) : Formula signature k := Formula.input i
private abbrev fLit {k : ℕ} (i : Fin k) (pos : Bool) : Formula signature k :=
  if pos then fIn i else (fIn i).not

/-- 4-bit opcode match indicator formula on inputs `(0, 1, 2, 3)` (LSB to MSB). -/
private def opMatchFormula (op : StackOp) : Formula signature 7 :=
  ((fLit 0 (encodeStackOp4 op 0)).and (fLit 1 (encodeStackOp4 op 1))).and
    ((fLit 2 (encodeStackOp4 op 2)).and (fLit 3 (encodeStackOp4 op 3)))

private theorem eval_opMatchFormula (op op' : StackOp) (s0 s1 ores : Bool) :
    (opMatchFormula op).eval interpretation
      ![encodeStackOp4 op' 0, encodeStackOp4 op' 1, encodeStackOp4 op' 2, encodeStackOp4 op' 3,
        s0, s1, ores] = decide (op' = op) := by
  simp only [opMatchFormula, Formula.eval_and]
  cases op <;> cases op' <;> rfl

/-- Constant 7-input, 15-output control-signal circuit.
Inputs: `(op0, op1, op2, op3, s0, s1, oracleRes)`. -/
def baseSignalsCore : Circuit signature 7 15 :=
  let isL := opMatchFormula .load
  let isCF := opMatchFormula .constFalse
  let isCT := opMatchFormula .constTrue
  let isN := opMatchFormula .not
  let isA := opMatchFormula .and
  let isO := opMatchFormula .or
  let isQA := opMatchFormula .qarg
  let isQC := opMatchFormula .qcall
  let isW := (((isCF.or isCT).or (isN.or isA)).or (isO.or isQC))
  let isPush := (isL.or isCF).or (isCT.or isQC)
  let isPop := (isA.or isO).or isQA
  let s0 := fIn 4
  let s1 := fIn 5
  let ores := fIn 6
  let wv := ((isCT.or (isN.and s0.not)).or ((isA.and (s1.and s0)).or (isO.and (s1.or s0)))).or
    (isQC.and ores)
  let fs : Fin 15 → Formula signature 7 :=
    ![isL, isCF, isCT, isN, isA, isO, isQA, isQC, isW, isPush, isPop, wv, s0, s1,
      Formula.const false]
  Circuit.pi fun j => (fs j).toCircuit

/-- Constant 2-way mux formula: `if c then a else b`. -/
private def iteF {k : ℕ} (c a b : Formula signature k) : Formula signature k :=
  (c.and a).or (c.not.and b)

/-- Constant circuit for `nextS[0]` from 7 wires `(isLoad, isWrite, isQarg, loadedBit, writeVal,
s0, s1)`. -/
def nextS0Core : Circuit signature 7 1 :=
  (iteF (fIn 0) (fIn 3) (iteF (fIn 1) (fIn 4) (iteF (fIn 2) (fIn 6) (fIn 5)))).toCircuit

/-- Constant circuit for `nextS[i]` (`i ≥ 1`) from 5 wires `(isPush, isPop, sPrev, sCur, sNext)`. -/
def nextSCore : Circuit signature 5 1 :=
  (iteF (fIn 0) (fIn 2) (iteF (fIn 1) (fIn 4) (fIn 3))).toCircuit

/-- Constant circuit for `nextM[n + j]` from 4 wires `(isWrite, mPtr_j, writeVal, curM)`. -/
def nextMGateCore : Circuit signature 4 1 :=
  (iteF ((fIn 0).and (fIn 1)) (fIn 2) (fIn 3)).toCircuit

/-- Constant circuit for 1-bit conditional shift `(en, prev, cur)`. -/
def shiftOnCore : Circuit signature 3 1 :=
  (iteF (fIn 0) (fIn 1) (fIn 2)).toCircuit

/-- Constant circuit for `nextQ[j]` from 5 wires `(isQcall, isQarg, qPtr_j, s0, curQ)`. -/
def nextQCore : Circuit signature 5 1 :=
  (iteF (fIn 0) (Formula.const false) (iteF ((fIn 1).and (fIn 2)) (fIn 3) (fIn 4))).toCircuit

/-- Constant circuit for `nextQPtr[j]` from 5 wires `(isQcall, isQarg, resetVal, prev, cur)`. -/
def nextQPtrCore : Circuit signature 5 1 :=
  (iteF (fIn 0) (fIn 2) (iteF (fIn 1) (fIn 3) (fIn 4))).toCircuit

private theorem eval_nextS0Core (isL isW isQA lb wv s0 s1 : Bool) :
    nextS0Core.eval interpretation ![isL, isW, isQA, lb, wv, s0, s1] 0 =
      if isL then lb else if isW then wv else if isQA then s1 else s0 := by
  simp only [nextS0Core, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases isL <;> cases isW <;> cases isQA <;> simp

private theorem eval_nextSCore (isPush isPop sp sc sn : Bool) :
    nextSCore.eval interpretation ![isPush, isPop, sp, sc, sn] 0 =
      if isPush then sp else if isPop then sn else sc := by
  simp only [nextSCore, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases isPush <;> cases isPop <;> simp

private theorem eval_nextMGateCore (isW mp wv cm : Bool) :
    nextMGateCore.eval interpretation ![isW, mp, wv, cm] 0 =
      if isW && mp then wv else cm := by
  simp only [nextMGateCore, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases isW <;> cases mp <;> simp

private theorem eval_shiftOnCore (en prev cur : Bool) :
    shiftOnCore.eval interpretation ![en, prev, cur] 0 = if en then prev else cur := by
  simp only [shiftOnCore, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases en <;> simp

private theorem eval_nextQCore (isQC isQA qp s0 cq : Bool) :
    nextQCore.eval interpretation ![isQC, isQA, qp, s0, cq] 0 =
      if isQC then false else if isQA && qp then s0 else cq := by
  simp only [nextQCore, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Formula.eval_const, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  cases isQC <;> cases isQA <;> cases qp <;> simp

private theorem eval_nextQPtrCore (isQC isQA rv prev cur : Bool) :
    nextQPtrCore.eval interpretation ![isQC, isQA, rv, prev, cur] 0 =
      if isQC then rv else if isQA then prev else cur := by
  simp only [nextQPtrCore, Formula.eval_toCircuit, iteF, fIn, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  cases isQC <;> cases isQA <;> simp

/-! ### Stage A: Control Bus and Address-Tape Memory Read (`stepBusCircuit`) -/

/-- Compute the current `⌈log₂(n + s)⌉`-bit address selected by one-hot `aPtr`. -/
@[expose] def curAddrCircuit (n s W : ℕ) :
    Circuit signature (stepInWidth n s W) (Nat.clog 2 (n + s)) :=
  let b := Nat.clog 2 (n + s)
  let stOff := 4 + (s + 1) * b
  let aPtrOff := stOff + W + (n + s) + (s + 1)
  Circuit.pi fun k : Fin b =>
    muxOneHotCircuit
      (fun j : Fin (s + 1) =>
        Circuit.wiring signature fun _ =>
          ⟨aPtrOff + j.val, by
            dsimp only [aPtrOff, stOff, b]; unfold stepInWidth stateWidth; omega⟩)
      (fun j : Fin (s + 1) =>
        Circuit.wiring signature fun _ =>
          ⟨4 + j.val * b + k.val, by
            have h1 : j.val * b + k.val < (s + 1) * b := by
              calc j.val * b + k.val < j.val * b + b := Nat.add_lt_add_left k.isLt _
                _ = (j.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ (s + 1) * b := Nat.mul_le_mul_right b (by omega)
            dsimp only [b] at h1 ⊢
            unfold stepInWidth; omega⟩)

/-- Read `M[addr]` given a `⌈log₂(n + s)⌉`-bit address and the `n + s` memory bits. -/
@[expose] def readMemCircuit (n s : ℕ) :
    Circuit signature (Nat.clog 2 (n + s) + (n + s)) 1 :=
  let b := Nat.clog 2 (n + s)
  muxOneHotCircuit
    (fun i : Fin (n + s) =>
      addrEqCircuit (b + (n + s)) b i.val (Fin.castAdd (n + s)))
    (fun i : Fin (n + s) =>
      Circuit.wiring signature fun _ => Fin.natAdd b i)

/-- Compute `loadedBit = M[addrs[aPtr]]` from the step inputs. -/
@[expose] def loadedBitCircuit (n s W : ℕ) : Circuit signature (stepInWidth n s W) 1 :=
  let b := Nat.clog 2 (n + s)
  let mOff := 4 + (s + 1) * b + W
  let projM : Circuit signature (stepInWidth n s W) (n + s) :=
    Circuit.wiring signature fun i : Fin (n + s) =>
      ⟨mOff + i.val, by dsimp only [mOff, b]; unfold stepInWidth stateWidth; omega⟩
  (readMemCircuit n s).comp ((curAddrCircuit n s W).append projM)

/-- Compute the 17-bit bus: 15 control signals (wires `0..14`), `loadedBit` (wire `15`),
and constant `true` (wire `16`). -/
@[expose] def stepBusCircuit (n s W : ℕ) : Circuit signature (stepInWidth n s W) 17 :=
  let b := Nat.clog 2 (n + s)
  let stOff := 4 + (s + 1) * b
  let oOff := stOff + stateWidth n s W
  let sel0 : Circuit signature (stepInWidth n s W) 1 :=
    if h0 : 0 < W then
      Circuit.wiring signature fun _ =>
        ⟨stOff, by dsimp only [stOff, b]; unfold stepInWidth stateWidth; omega⟩
    else constBitCircuit _ false
  let sel1 : Circuit signature (stepInWidth n s W) 1 :=
    if h1 : 1 < W then
      Circuit.wiring signature fun _ =>
        ⟨stOff + 1, by dsimp only [stOff, b]; unfold stepInWidth stateWidth; omega⟩
    else constBitCircuit _ false
  let op4 : Circuit signature (stepInWidth n s W) 4 :=
    Circuit.wiring signature fun i : Fin 4 => ⟨i.val, by unfold stepInWidth; omega⟩
  let ores : Circuit signature (stepInWidth n s W) 1 :=
    Circuit.wiring signature fun _ =>
      ⟨oOff, by dsimp only [oOff, stOff, b]; unfold stepInWidth; omega⟩
  let in7 : Circuit signature (stepInWidth n s W) 7 :=
    ((op4.append sel0).append sel1).append ores
  let sig15 : Circuit signature (stepInWidth n s W) 15 := baseSignalsCore.comp in7
  (sig15.append (loadedBitCircuit n s W)).append (constBitCircuit _ true)

/-! ### Stage B: Next-State Register Update (`nextStateBitCircuit` & `stepLogicCircuit`) -/

/-- Compute output bit `idx` of the next hardware state from `(17-bit bus, current state)`. -/
@[expose] def nextStateBitCircuit (n s W : ℕ) (idx : Fin (stateWidth n s W)) :
    Circuit signature (17 + stateWidth n s W) 1 :=
  let tot := 17 + stateWidth n s W
  let w (k : ℕ) (hk : k < tot) : Fin tot := ⟨k, hk⟩
  let stW (k : ℕ) (hk : k < stateWidth n s W) : Fin tot := ⟨17 + k, by omega⟩
  let falseW : Fin tot := ⟨14, by omega⟩
  let trueW : Fin tot := ⟨16, by omega⟩
  if hS : idx.val < W then
    if h0 : idx.val = 0 then
      nextS0Core.comp (Circuit.wiring signature
        ![w 0 (by omega), w 8 (by omega), w 6 (by omega), w 15 (by omega),
          w 11 (by omega), w 12 (by omega), w 13 (by omega)])
    else
      let sPrev := stW (idx.val - 1) (by unfold stateWidth; omega)
      let sCur := stW idx.val (by unfold stateWidth; omega)
      let sNext := if hN : idx.val + 1 < W then stW (idx.val + 1) (by unfold stateWidth; omega)
        else falseW
      nextSCore.comp (Circuit.wiring signature
        ![w 9 (by omega), w 10 (by omega), sPrev, sCur, sNext])
  else if hM : idx.val < W + (n + s) then
    let i := idx.val - W
    if hi : i < n then
      Circuit.wiring signature fun _ => stW idx.val idx.isLt
    else
      let j := i - n
      let mpW := stW (W + (n + s) + j) (by unfold stateWidth; omega)
      nextMGateCore.comp (Circuit.wiring signature
        ![w 8 (by omega), mpW, w 11 (by omega), stW idx.val idx.isLt])
  else if hMP : idx.val < W + (n + s) + (s + 1) then
    let j := idx.val - (W + (n + s))
    let prevW := if hj : j = 0 then falseW
      else stW (W + (n + s) + (j - 1)) (by unfold stateWidth; omega)
    shiftOnCore.comp (Circuit.wiring signature ![w 8 (by omega), prevW, stW idx.val idx.isLt])
  else if hAP : idx.val < W + (n + s) + (s + 1) + (s + 2) then
    let j := idx.val - (W + (n + s) + (s + 1))
    let prevW := if hj : j = 0 then falseW
      else stW (W + (n + s) + (s + 1) + (j - 1)) (by unfold stateWidth; omega)
    shiftOnCore.comp (Circuit.wiring signature ![w 0 (by omega), prevW, stW idx.val idx.isLt])
  else if hQ : idx.val < W + (n + s) + (s + 1) + (s + 2) + s then
    let j := idx.val - (W + (n + s) + (s + 1) + (s + 2))
    let qpW := stW (W + (n + s) + (s + 1) + (s + 2) + s + j) (by unfold stateWidth; omega)
    nextQCore.comp (Circuit.wiring signature
      ![w 7 (by omega), w 6 (by omega), qpW, w 12 (by omega), stW idx.val idx.isLt])
  else
    let j := idx.val - (W + (n + s) + (s + 1) + (s + 2) + s)
    let resetW := if j = 0 then trueW else falseW
    let prevW := if hj : j = 0 then falseW
      else stW (W + (n + s) + (s + 1) + (s + 2) + s + (j - 1))
        (by have := idx.isLt; unfold stateWidth at this ⊢; omega)
    nextQPtrCore.comp (Circuit.wiring signature
      ![w 7 (by omega), w 6 (by omega), resetW, prevW, stW idx.val idx.isLt])

/-- Pure De Morgan one-step hardware circuit for the stack machine. -/
@[expose] def stepLogicCircuit (n s W : ℕ) :
    Circuit signature (stepInWidth n s W) (stateWidth n s W) :=
  let b := Nat.clog 2 (n + s)
  let stOff := 4 + (s + 1) * b
  let projSt : Circuit signature (stepInWidth n s W) (stateWidth n s W) :=
    Circuit.wiring signature fun i : Fin (stateWidth n s W) =>
      ⟨stOff + i.val, by dsimp only [stOff, b]; unfold stepInWidth; omega⟩
  (Circuit.pi (nextStateBitCircuit n s W)).comp ((stepBusCircuit n s W).append projSt)

/-- Structural expansion of `curAddrCircuit`. -/
theorem curAddrCircuit_eq (n s W : ℕ) :
    curAddrCircuit n s W =
      Circuit.pi fun k : Fin (Nat.clog 2 (n + s)) =>
        muxOneHotCircuit
          (fun j : Fin (s + 1) =>
            Circuit.wiring signature fun _ =>
              ⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + (n + s) + (s + 1) + j.val,
                by unfold stepInWidth stateWidth; omega⟩)
          (fun j : Fin (s + 1) =>
            Circuit.wiring signature fun _ =>
              ⟨4 + j.val * Nat.clog 2 (n + s) + k.val, by
                have h1 : j.val * Nat.clog 2 (n + s) + k.val < (s + 1) * Nat.clog 2 (n + s) := by
                  calc j.val * Nat.clog 2 (n + s) + k.val
                      < j.val * Nat.clog 2 (n + s) + Nat.clog 2 (n + s) :=
                        Nat.add_lt_add_left k.isLt _
                    _ = (j.val + 1) * Nat.clog 2 (n + s) := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ (s + 1) * Nat.clog 2 (n + s) := Nat.mul_le_mul_right _ (by omega)
                unfold stepInWidth; omega⟩) := rfl

/-- Structural expansion of `readMemCircuit`. -/
theorem readMemCircuit_eq (n s : ℕ) :
    readMemCircuit n s =
      muxOneHotCircuit
        (fun i : Fin (n + s) =>
          addrEqCircuit (Nat.clog 2 (n + s) + (n + s)) (Nat.clog 2 (n + s)) i.val
            (Fin.castAdd (n + s)))
        (fun i : Fin (n + s) =>
          Circuit.wiring signature fun _ => Fin.natAdd (Nat.clog 2 (n + s)) i) := rfl

/-- Structural expansion of `loadedBitCircuit`. -/
theorem loadedBitCircuit_eq (n s W : ℕ) :
    loadedBitCircuit n s W =
      (readMemCircuit n s).comp ((curAddrCircuit n s W).append
        (Circuit.wiring signature fun i : Fin (n + s) =>
          ⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + i.val,
            by unfold stepInWidth stateWidth; omega⟩)) := rfl

/-- Structural expansion of `stepBusCircuit`. -/
theorem stepBusCircuit_eq (n s W : ℕ) :
    stepBusCircuit n s W =
      ((baseSignalsCore.comp
        ((((Circuit.wiring signature fun i : Fin 4 =>
              (⟨i.val, by unfold stepInWidth; omega⟩ : Fin (stepInWidth n s W))).append
            (if h0 : 0 < W then
              Circuit.wiring signature fun _ : Fin 1 =>
                ⟨4 + (s + 1) * Nat.clog 2 (n + s), by unfold stepInWidth stateWidth; omega⟩
            else constBitCircuit _ false)).append
          (if h1 : 1 < W then
            Circuit.wiring signature fun _ : Fin 1 =>
              ⟨4 + (s + 1) * Nat.clog 2 (n + s) + 1, by unfold stepInWidth stateWidth; omega⟩
          else constBitCircuit _ false)).append
        (Circuit.wiring signature fun _ : Fin 1 =>
          ⟨4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W,
            by unfold stepInWidth; omega⟩))).append
        (loadedBitCircuit n s W)).append (constBitCircuit _ true) := rfl

/-- Structural expansion of `nextStateBitCircuit`. -/
theorem nextStateBitCircuit_eq (n s W : ℕ) (idx : Fin (stateWidth n s W)) :
    nextStateBitCircuit n s W idx =
      if hS : idx.val < W then
        if h0 : idx.val = 0 then
          nextS0Core.comp (Circuit.wiring signature
            ![⟨0, by omega⟩, ⟨8, by omega⟩, ⟨6, by omega⟩, ⟨15, by omega⟩,
              ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩])
        else
          nextSCore.comp (Circuit.wiring signature
            ![⟨9, by omega⟩, ⟨10, by omega⟩,
              ⟨17 + (idx.val - 1), by unfold stateWidth; omega⟩,
              ⟨17 + idx.val, by unfold stateWidth; omega⟩,
              if hN : idx.val + 1 < W then ⟨17 + (idx.val + 1), by unfold stateWidth; omega⟩
              else ⟨14, by omega⟩])
      else if hM : idx.val < W + (n + s) then
        if hi : idx.val - W < n then
          Circuit.wiring signature fun _ => ⟨17 + idx.val, by have := idx.isLt; omega⟩
        else
          nextMGateCore.comp (Circuit.wiring signature
            ![⟨8, by omega⟩, ⟨17 + (W + (n + s) + (idx.val - W - n)), by unfold stateWidth; omega⟩,
              ⟨11, by omega⟩, ⟨17 + idx.val, by have := idx.isLt; omega⟩])
      else if hMP : idx.val < W + (n + s) + (s + 1) then
        shiftOnCore.comp (Circuit.wiring signature
          ![⟨8, by omega⟩,
            if _ : idx.val - (W + (n + s)) = 0 then ⟨14, by omega⟩
            else ⟨17 + (W + (n + s) + (idx.val - (W + (n + s)) - 1)), by unfold stateWidth; omega⟩,
            ⟨17 + idx.val, by have := idx.isLt; omega⟩])
      else if hAP : idx.val < W + (n + s) + (s + 1) + (s + 2) then
        shiftOnCore.comp (Circuit.wiring signature
          ![⟨0, by omega⟩,
            if _ : idx.val - (W + (n + s) + (s + 1)) = 0 then ⟨14, by omega⟩
            else ⟨17 + (W + (n + s) + (s + 1) + (idx.val - (W + (n + s) + (s + 1)) - 1)),
              by unfold stateWidth; omega⟩,
            ⟨17 + idx.val, by have := idx.isLt; omega⟩])
      else if hQ : idx.val < W + (n + s) + (s + 1) + (s + 2) + s then
        nextQCore.comp (Circuit.wiring signature
          ![⟨7, by omega⟩, ⟨6, by omega⟩,
            ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s +
              (idx.val - (W + (n + s) + (s + 1) + (s + 2)))), by unfold stateWidth; omega⟩,
            ⟨12, by omega⟩, ⟨17 + idx.val, by have := idx.isLt; omega⟩])
      else
        nextQPtrCore.comp (Circuit.wiring signature
          ![⟨7, by omega⟩, ⟨6, by omega⟩,
            if idx.val - (W + (n + s) + (s + 1) + (s + 2) + s) = 0 then ⟨16, by omega⟩
            else ⟨14, by omega⟩,
            if _ : idx.val - (W + (n + s) + (s + 1) + (s + 2) + s) = 0 then ⟨14, by omega⟩
            else ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s +
              (idx.val - (W + (n + s) + (s + 1) + (s + 2) + s) - 1)),
              by have := idx.isLt; unfold stateWidth at this ⊢; omega⟩,
            ⟨17 + idx.val, by have := idx.isLt; omega⟩]) := rfl

/-- Structural expansion of `stepLogicCircuit`. -/
theorem stepLogicCircuit_eq (n s W : ℕ) :
    stepLogicCircuit n s W =
      (Circuit.pi (nextStateBitCircuit n s W)).comp
        ((stepBusCircuit n s W).append
          (Circuit.wiring signature fun i : Fin (stateWidth n s W) =>
            ⟨4 + (s + 1) * Nat.clog 2 (n + s) + i.val, by unfold stepInWidth; omega⟩)) := rfl

/-! ### Exact One-Step Semantics of `stepLogicCircuit` -/

/-- Pack the input vector to `stepLogicCircuit n s W`: 4 opcode bits, address tape, hardware state,
and 1-bit oracle answer. -/
@[expose] def packStepIn (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) (idx : Fin (stepInWidth n s W)) : Bool :=
  let b := Nat.clog 2 (n + s)
  if h0 : idx.val < 4 then
    encodeStackOp4 op ⟨idx.val, h0⟩
  else if h1 : idx.val < 4 + (s + 1) * b then
    let pos := idx.val - 4
    (addrs (pos / b)).testBit (pos % b)
  else if h2 : idx.val < 4 + (s + 1) * b + stateWidth n s W then
    encodeHState n s W st ⟨idx.val - (4 + (s + 1) * b), by omega⟩
  else
    oracleRes

/-- Piecewise formula for `packStepIn`. -/
theorem packStepIn_eq (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) (idx : Fin (stepInWidth n s W)) :
    packStepIn n s W op addrs st oracleRes idx =
      let b := Nat.clog 2 (n + s)
      if h0 : idx.val < 4 then encodeStackOp4 op ⟨idx.val, h0⟩
      else if h1 : idx.val < 4 + (s + 1) * b then
        let pos := idx.val - 4
        (addrs (pos / b)).testBit (pos % b)
      else if h2 : idx.val < 4 + (s + 1) * b + stateWidth n s W then
        encodeHState n s W st ⟨idx.val - (4 + (s + 1) * b), by omega⟩
      else oracleRes := rfl

private theorem packStepIn_op (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) (k : Fin 4) :
    packStepIn n s W op addrs st oracleRes ⟨k.val, by unfold stepInWidth; omega⟩ =
      encodeStackOp4 op k := by
  dsimp only [packStepIn]
  simp [k.isLt]

private theorem packStepIn_addr (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) (j : ℕ) (hj : j < s + 1)
    (k : Fin (Nat.clog 2 (n + s))) :
    packStepIn n s W op addrs st oracleRes
      ⟨4 + j * Nat.clog 2 (n + s) + k.val, by
        have hpos : j * Nat.clog 2 (n + s) + k.val < (s + 1) * Nat.clog 2 (n + s) := by
          calc j * Nat.clog 2 (n + s) + k.val
              < j * Nat.clog 2 (n + s) + Nat.clog 2 (n + s) := Nat.add_lt_add_left k.isLt _
            _ = (j + 1) * Nat.clog 2 (n + s) := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (s + 1) * Nat.clog 2 (n + s) := Nat.mul_le_mul_right _ (by omega)
        unfold stepInWidth; omega⟩ = (addrs j).testBit k.val := by
  have hpos : j * Nat.clog 2 (n + s) + k.val < (s + 1) * Nat.clog 2 (n + s) := by
    calc j * Nat.clog 2 (n + s) + k.val
        < j * Nat.clog 2 (n + s) + Nat.clog 2 (n + s) := Nat.add_lt_add_left k.isLt _
      _ = (j + 1) * Nat.clog 2 (n + s) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (s + 1) * Nat.clog 2 (n + s) := Nat.mul_le_mul_right _ (by omega)
  have hc1 : ¬4 + j * Nat.clog 2 (n + s) + k.val < 4 := by omega
  have hc2 : 4 + j * Nat.clog 2 (n + s) + k.val < 4 + (s + 1) * Nat.clog 2 (n + s) := by omega
  unfold packStepIn
  dsimp only
  simp only [hc1, hc2, ↓reduceDIte]
  have hsub : 4 + j * Nat.clog 2 (n + s) + k.val - 4 = j * Nat.clog 2 (n + s) + k.val := by omega
  have hbpos : 0 < Nat.clog 2 (n + s) := Nat.pos_of_ne_zero fun hb0 => by have := k.isLt; omega
  rw [hsub, Nat.mul_comm j (Nat.clog 2 (n + s)), Nat.mul_add_div hbpos, Nat.div_eq_of_lt k.isLt,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

private theorem packStepIn_state (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) (i : Fin (stateWidth n s W)) :
    packStepIn n s W op addrs st oracleRes
      ⟨4 + (s + 1) * Nat.clog 2 (n + s) + i.val, by unfold stepInWidth; omega⟩ =
      encodeHState n s W st i := by
  have hc1 : ¬4 + (s + 1) * Nat.clog 2 (n + s) + i.val < 4 := by omega
  have hc2 : ¬4 + (s + 1) * Nat.clog 2 (n + s) + i.val < 4 + (s + 1) * Nat.clog 2 (n + s) := by
    omega
  have hc3 : 4 + (s + 1) * Nat.clog 2 (n + s) + i.val <
      4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := by omega
  unfold packStepIn
  dsimp only
  simp only [hc1, hc2, hc3, ↓reduceDIte]
  exact congrArg (encodeHState n s W st) (Fin.ext (by dsimp only; omega))

private theorem packStepIn_oracle (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool) :
    packStepIn n s W op addrs st oracleRes
      ⟨4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W, by unfold stepInWidth; omega⟩ =
      oracleRes := by
  have hc1 : ¬4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W < 4 := by omega
  have hc2 : ¬4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W <
      4 + (s + 1) * Nat.clog 2 (n + s) := by omega
  have hc3 : ¬4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W <
      4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := by omega
  unfold packStepIn
  dsimp only
  simp only [hc1, hc2, hc3, ↓reduceDIte]

private theorem eval_loadedBitCircuit (n s W : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (oracleRes : Bool)
    (haddr : ∀ j < s + 1, addrs j < n + s) (haPtr : st.aPtr < s + 1) :
    (loadedBitCircuit n s W).eval interpretation (packStepIn n s W op addrs st oracleRes) 0 =
      st.mem.getD (addrs st.aPtr) false := by
  set b := Nat.clog 2 (n + s)
  set inp := packStepIn n s W op addrs st oracleRes
  have hpow : n + s ≤ 2 ^ b := Nat.le_pow_clog (by decide) (n + s)
  have hcur : ∀ k : Fin b,
      (curAddrCircuit n s W).eval interpretation inp k = (addrs st.aPtr).testBit k.val := by
    intro k
    unfold curAddrCircuit
    rw [Circuit.eval_pi]
    dsimp only
    have hoh : ∀ j : Fin (s + 1),
        (Circuit.wiring signature fun _ : Fin 1 =>
          (⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + (n + s) + (s + 1) + j.val,
            by unfold stepInWidth stateWidth; omega⟩ :
            Fin (stepInWidth n s W))).eval
          interpretation inp 0 = decide (j = ⟨st.aPtr, haPtr⟩) := by
      intro j
      rw [Circuit.eval_wiring]
      simp only [Function.comp_apply, inp]
      have hidx : (⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + (n + s) + (s + 1) + j.val,
          by unfold stepInWidth stateWidth; omega⟩ : Fin (stepInWidth n s W)) =
          ⟨4 + (s + 1) * Nat.clog 2 (n + s) + (W + (n + s) + (s + 1) + j.val),
            by unfold stepInWidth stateWidth; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, packStepIn_state n s W op addrs st oracleRes
        ⟨W + (n + s) + (s + 1) + j.val, by unfold stateWidth; omega⟩,
        encodeHState_aPtr st j.val (by omega)]
      simp [Fin.ext_iff]
    rw [eval_muxOneHotCircuit _ _ inp ⟨st.aPtr, haPtr⟩ hoh, Circuit.eval_wiring]
    simp only [Function.comp_apply, inp]
    exact packStepIn_addr n s W op addrs st oracleRes st.aPtr haPtr k
  unfold loadedBitCircuit
  rw [Circuit.eval_comp]
  set mid := ((curAddrCircuit n s W).append
    (Circuit.wiring signature fun i : Fin (n + s) =>
      ⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + i.val,
        by unfold stepInWidth stateWidth; omega⟩)).eval
    interpretation inp
  have hmidL : ∀ k : Fin b, mid (Fin.castAdd (n + s) k) = (addrs st.aPtr).testBit k.val := by
    intro k
    simp only [mid, Circuit.eval_append, Fin.append_left]
    exact hcur k
  have hmidR : ∀ i : Fin (n + s), mid (Fin.natAdd b i) = st.mem.getD i.val false := by
    intro i
    simp only [mid, Circuit.eval_append]
    rw [Fin.append_right, Circuit.eval_wiring, Function.comp_apply]
    simp only [inp]
    have hidx : (⟨4 + (s + 1) * Nat.clog 2 (n + s) + W + i.val,
        by unfold stepInWidth stateWidth; omega⟩ : Fin (stepInWidth n s W)) =
        ⟨4 + (s + 1) * Nat.clog 2 (n + s) + (W + i.val),
          by unfold stepInWidth stateWidth; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, packStepIn_state n s W op addrs st oracleRes
      ⟨W + i.val, by unfold stateWidth; omega⟩, encodeHState_M st i.val i.isLt]
  have haddrLt : addrs st.aPtr < n + s := haddr st.aPtr haPtr
  unfold readMemCircuit
  rw [eval_muxOneHotCircuit _ _ mid ⟨addrs st.aPtr, haddrLt⟩ (fun i => by
    rw [eval_addrEqCircuit mid (lt_of_lt_of_le haddrLt hpow) (lt_of_lt_of_le i.isLt hpow) hmidL]
    simp [Fin.ext_iff, eq_comm]), Circuit.eval_wiring]
  exact hmidR ⟨addrs st.aPtr, haddrLt⟩

private theorem headD_bool_eq_getD (l : List Bool) : l.headD false = l.getD 0 false := by
  cases l <;> rfl

private theorem getD_set_bool {l : List Bool} {val : Bool} {i j : ℕ} (hi : i < l.length) :
    (l.set i val).getD j false = if j = i then val else l.getD j false := by
  by_cases hji : j = i
  · subst hji
    simp [List.getElem?_eq_getElem (show j < (l.set j val).length by simp [hi])]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < l.length
    · simp [List.getElem?_eq_getElem (show j < (l.set i val).length by simp [hj]),
        List.getElem?_eq_getElem hj, List.getElem_set_ne (Ne.symm hji)]
    · simp [List.getElem?_eq_none (show (l.set i val).length ≤ j by simp; omega),
        List.getElem?_eq_none (show l.length ≤ j by omega)]

private theorem getD_tail_bool (l : List Bool) (i : ℕ) :
    l.tail.getD i false = l.getD (i + 1) false := by
  cases l <;> simp

private theorem getD_drop_two_bool (l : List Bool) (i : ℕ) :
    (l.drop 2).getD i false = l.getD (i + 2) false := by
  cases l with
  | nil => simp
  | cons a t => cases t <;> simp

private theorem getD_append_singleton_bool (l : List Bool) (v : Bool) (i : ℕ) :
    (l ++ [v]).getD i false = if i = l.length then v else l.getD i false := by
  by_cases hi : i < l.length
  · have hne : i ≠ l.length := by omega
    simp [hne, List.getElem?_append_left hi]
  · by_cases heq : i = l.length
    · subst heq; simp
    · simp [heq, List.getElem?_eq_none (show (l ++ [v]).length ≤ i by simp; omega),
        List.getElem?_eq_none (show l.length ≤ i by omega)]

/-- **Main one-step hardware correctness theorem**: `stepLogicCircuit n s W` computes
`encodeHState n s W (execStackOp A n addrs op st)` whenever `StackStepSafe W s op st` holds,
`st.mem.length = n + s`, all addresses are `< n + s`, and `oracleRes` matches the oracle
evaluation on `st.qBuf` when `op = .qcall`. -/
theorem eval_stepLogicCircuit (A : Language Bool) (n s W : ℕ) (op : StackOp)
    (addrs : ℕ → ℕ) (st : StackMachineState) (oracleRes : Bool)
    (hmem : st.mem.length = n + s)
    (haddr : ∀ j < s + 1, addrs j < n + s)
    (hsafe : StackStepSafe W s op st)
    (horacle : op = .qcall → oracleRes = A.slice st.qBuf.length fun i => st.qBuf[i.val]) :
    (stepLogicCircuit n s W).eval interpretation (packStepIn n s W op addrs st oracleRes) =
      encodeHState n s W (execStackOp A n addrs op st) := by
  set b := Nat.clog 2 (n + s)
  set inp := packStepIn n s W op addrs st oracleRes
  have hS0 : (if h0 : 0 < W then
        (Circuit.wiring signature fun _ : Fin 1 =>
          (⟨4 + (s + 1) * b, by dsimp only [b]; unfold stepInWidth stateWidth; omega⟩ :
            Fin (stepInWidth n s W)))
      else constBitCircuit _ false).eval interpretation inp 0 = st.stack.getD 0 false := by
    by_cases h0 : 0 < W
    · simp only [h0, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply, inp]
      have hidx : (⟨4 + (s + 1) * b,
          by dsimp only [b]; unfold stepInWidth stateWidth; omega⟩ : Fin (stepInWidth n s W)) =
          ⟨4 + (s + 1) * Nat.clog 2 (n + s) + (⟨0, by unfold stateWidth; omega⟩ :
            Fin (stateWidth n s W)).val, by unfold stepInWidth; omega⟩ :=
        Fin.ext (by dsimp only [b]; omega)
      rw [hidx, packStepIn_state n s W op addrs st oracleRes ⟨0, by unfold stateWidth; omega⟩,
        encodeHState_S st 0 h0]
    · simp only [h0, ↓reduceDIte, eval_constBitCircuit]
      have hnil : st.stack.length = 0 := by have := hsafe.1; omega
      simp [List.getElem?_eq_none (show st.stack.length ≤ 0 by omega)]
  have hS1 : (if h1 : 1 < W then
        (Circuit.wiring signature fun _ : Fin 1 =>
          (⟨4 + (s + 1) * b + 1, by dsimp only [b]; unfold stepInWidth stateWidth; omega⟩ :
            Fin (stepInWidth n s W)))
      else constBitCircuit _ false).eval interpretation inp 0 = st.stack.getD 1 false := by
    by_cases h1 : 1 < W
    · simp only [h1, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply, inp]
      have hidx : (⟨4 + (s + 1) * b + 1,
          by dsimp only [b]; unfold stepInWidth stateWidth; omega⟩ : Fin (stepInWidth n s W)) =
          ⟨4 + (s + 1) * Nat.clog 2 (n + s) + (⟨1, by unfold stateWidth; omega⟩ :
            Fin (stateWidth n s W)).val, by unfold stepInWidth; omega⟩ :=
        Fin.ext rfl
      rw [hidx, packStepIn_state n s W op addrs st oracleRes ⟨1, by unfold stateWidth; omega⟩,
        encodeHState_S st 1 h1]
    · simp only [h1, ↓reduceDIte, eval_constBitCircuit]
      have hle : st.stack.length ≤ 1 := by have := hsafe.1; omega
      simp [List.getElem?_eq_none hle]
  set bus := (stepBusCircuit n s W).eval interpretation inp
  have hbus_base : ∀ j : Fin 15,
      bus ⟨j.val, by omega⟩ =
        baseSignalsCore.eval interpretation
          ![encodeStackOp4 op 0, encodeStackOp4 op 1, encodeStackOp4 op 2, encodeStackOp4 op 3,
            st.stack.getD 0 false, st.stack.getD 1 false, oracleRes] j := by
    intro j
    simp only [bus, stepBusCircuit, Circuit.eval_append]
    rw [fin_append_val_lt _ _ ⟨j.val, by omega⟩ (by dsimp only; omega),
      fin_append_val_lt _ _ ⟨j.val, by omega⟩ j.isLt, Circuit.eval_comp]
    congr 1
    funext k
    fin_cases k
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_lt _ _ _ (by decide),
        fin_append_val_lt _ _ _ (by decide), Circuit.eval_wiring, Function.comp_apply]
      exact packStepIn_op n s W op addrs st oracleRes 0
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_lt _ _ _ (by decide),
        fin_append_val_lt _ _ _ (by decide), Circuit.eval_wiring, Function.comp_apply]
      exact packStepIn_op n s W op addrs st oracleRes 1
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_lt _ _ _ (by decide),
        fin_append_val_lt _ _ _ (by decide), Circuit.eval_wiring, Function.comp_apply]
      exact packStepIn_op n s W op addrs st oracleRes 2
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_lt _ _ _ (by decide),
        fin_append_val_lt _ _ _ (by decide), Circuit.eval_wiring, Function.comp_apply]
      exact packStepIn_op n s W op addrs st oracleRes 3
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_lt _ _ _ (by decide),
        fin_append_val_ge _ _ _ (by decide)]
      exact hS0
    · simp only [Circuit.eval_append]
      rw [fin_append_val_lt _ _ _ (by decide), fin_append_val_ge _ _ _ (by decide)]
      exact hS1
    · simp only [Circuit.eval_append]
      rw [fin_append_val_ge _ _ _ (by decide), Circuit.eval_wiring, Function.comp_apply]
      exact packStepIn_oracle n s W op addrs st oracleRes
  have hbus15 : op = .load → bus 15 = st.mem.getD (addrs st.aPtr) false := by
    intro hop
    have haPtr : st.aPtr < s + 1 := (hsafe.2.2.2.2.1 hop).1
    simp only [bus, stepBusCircuit, Circuit.eval_append]
    rw [fin_append_val_lt _ _ 15 (by decide), fin_append_val_ge _ _ _ (by decide)]
    exact eval_loadedBitCircuit n s W op addrs st oracleRes haddr haPtr
  have hbus16 : bus 16 = true := by
    simp only [bus, stepBusCircuit, Circuit.eval_append]
    rw [fin_append_val_ge _ _ 16 (by decide)]
    exact eval_constBitCircuit _ true inp
  have hb : ∀ (j : Fin 15) (k : Fin 17), k.val = j.val →
      bus k = baseSignalsCore.eval interpretation
        ![encodeStackOp4 op 0, encodeStackOp4 op 1, encodeStackOp4 op 2, encodeStackOp4 op 3,
          st.stack.getD 0 false, st.stack.getD 1 false, oracleRes] j := fun j k hk => by
    have hkeq : k = ⟨j.val, by omega⟩ := Fin.ext hk
    rw [hkeq]
    exact hbus_base j
  have hsig :
      bus 0 = decide (op = .load) ∧
      bus 6 = decide (op = .qarg) ∧
      bus 7 = decide (op = .qcall) ∧
      bus 8 = decide (op = .constFalse ∨ op = .constTrue ∨ op = .not ∨ op = .and ∨
        op = .or ∨ op = .qcall) ∧
      bus 9 = decide (op = .load ∨ op = .constFalse ∨ op = .constTrue ∨ op = .qcall) ∧
      bus 10 = decide (op = .and ∨ op = .or ∨ op = .qarg) ∧
      bus 11 = (match op with
        | .constFalse => false
        | .constTrue => true
        | .not => !(st.stack.getD 0 false)
        | .and => st.stack.getD 1 false && st.stack.getD 0 false
        | .or => st.stack.getD 1 false || st.stack.getD 0 false
        | .qcall => oracleRes
        | _ => false) ∧
      bus 12 = st.stack.getD 0 false ∧
      bus 13 = st.stack.getD 1 false ∧
      bus 14 = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb 0 0 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        eval_opMatchFormula]
    · rw [hb 6 6 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        eval_opMatchFormula]
    · rw [hb 7 7 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        eval_opMatchFormula]
    · rw [hb 8 8 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        eval_opMatchFormula, Formula.eval_or]
    · rw [hb 9 9 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        eval_opMatchFormula, Formula.eval_or]
    · rw [hb 10 10 rfl]; cases op <;> simp [baseSignalsCore, Circuit.eval_pi,
        Formula.eval_toCircuit, eval_opMatchFormula, Formula.eval_or]
    · rw [hb 11 11 rfl]
      cases op <;>
        simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit, eval_opMatchFormula,
          Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input]
    · rw [hb 12 12 rfl]; simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit]
    · rw [hb 13 13 rfl]; simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit]
    · rw [hb 14 14 rfl]; simp [baseSignalsCore, Circuit.eval_pi, Formula.eval_toCircuit,
        Formula.eval_const]
  obtain ⟨h0, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hsig
  set mid := ((stepBusCircuit n s W).append
    (Circuit.wiring signature fun i : Fin (stateWidth n s W) =>
      ⟨4 + (s + 1) * b + i.val, by dsimp only [b]; unfold stepInWidth; omega⟩)).eval
    interpretation inp
  have hmidBus : ∀ (k : Fin (17 + stateWidth n s W)) (hk : k.val < 17),
      mid k = bus ⟨k.val, hk⟩ := fun k hk => by
    simp only [mid, bus, Circuit.eval_append]
    exact fin_append_val_lt _ _ k hk
  have hmidBusVal : ∀ (k : ℕ) (hk : k < 17),
      mid ⟨k, by omega⟩ = bus ⟨k, hk⟩ := fun k hk => hmidBus ⟨k, by omega⟩ hk
  have hmid0 : mid 0 = bus 0 := hmidBusVal 0 (by omega)
  have hmid14 : mid ⟨14, by omega⟩ = false := (hmidBusVal 14 (by omega)).trans h14
  have hmid16 : mid ⟨16, by omega⟩ = true := (hmidBusVal 16 (by omega)).trans hbus16
  have hmidSt : ∀ i : Fin (stateWidth n s W),
      mid ⟨17 + i.val, by omega⟩ = encodeHState n s W st i := fun i => by
    have : (⟨17 + i.val, by omega⟩ : Fin (17 + stateWidth n s W)) = Fin.natAdd 17 i := rfl
    rw [this]
    simp only [mid, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring, Function.comp_apply,
      inp]
    exact packStepIn_state n s W op addrs st oracleRes i
  clear hS0 hS1 hbus_base hb hmidBus
  funext idx
  have hsw : stateWidth n s W = W + (n + s) + (s + 1) + (s + 2) + s + (s + 1) := rfl
  have hidxLt : idx.val < W + (n + s) + (s + 1) + (s + 2) + s + (s + 1) := idx.isLt
  unfold stepLogicCircuit
  rw [Circuit.eval_comp, Circuit.eval_pi]
  change (nextStateBitCircuit n s W idx).eval interpretation mid 0 = _
  unfold nextStateBitCircuit
  by_cases hS : idx.val < W
  · simp only [hS, ↓reduceDIte]
    by_cases hIdx0 : idx.val = 0
    · simp only [hIdx0, ↓reduceDIte, Circuit.eval_comp]
      have hvec : (Circuit.wiring signature
          ![⟨0, by omega⟩, ⟨8, by omega⟩, ⟨6, by omega⟩, ⟨15, by omega⟩,
            ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩]).eval interpretation mid =
          ![bus 0, bus 8, bus 6, bus 15, bus 11, bus 12, bus 13] := by
        funext r; fin_cases r <;> simp [Circuit.eval_wiring, hmid0, hmidBusVal]
      rw [hvec, eval_nextS0Core]
      have hidxEq : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidxEq, encodeHState_S _ 0 (by omega)]
      cases op with
      | nop => simp [h0, h6, h8, h12, execStackOp_eq]
      | load => simp [h0, hbus15 rfl, execStackOp_eq]
      | constFalse => simp [h0, h8, h11, execStackOp_eq]
      | constTrue => simp [h0, h8, h11, execStackOp_eq]
      | not =>
        rw [h0, h8, h11]
        simp only [execStackOp_eq, List.getD_cons_zero, headD_bool_eq_getD]
        rfl
      | and => simp [h0, h8, h11, execStackOp_eq]
      | or => simp [h0, h8, h11, execStackOp_eq]
      | qarg => simp [h0, h6, h8, h13, execStackOp_eq]
      | qcall => simp [h0, h8, h11, horacle rfl, execStackOp_eq]
    · simp only [hIdx0, ↓reduceDIte, Circuit.eval_comp]
      have hprev : mid ⟨17 + (idx.val - 1), by omega⟩ = st.stack.getD (idx.val - 1) false := by
        rw [hmidSt ⟨idx.val - 1, by omega⟩, encodeHState_S _ _ (by omega)]
      have hcur : mid ⟨17 + idx.val, by omega⟩ = st.stack.getD idx.val false := by
        rw [hmidSt ⟨idx.val, by omega⟩, encodeHState_S _ _ hS]
      have hnext : mid (if hN : idx.val + 1 < W then
          ⟨17 + (idx.val + 1), by omega⟩ else ⟨14, by omega⟩) =
          st.stack.getD (idx.val + 1) false := by
        by_cases hN : idx.val + 1 < W
        · simp only [hN, ↓reduceDIte]
          rw [hmidSt ⟨idx.val + 1, by omega⟩, encodeHState_S _ _ hN]
        · simp only [hN, ↓reduceDIte, hmid14]
          have hle : st.stack.length ≤ idx.val + 1 := by have := hsafe.1; omega
          simp [List.getElem?_eq_none hle]
      have hvec : (Circuit.wiring signature
          ![⟨9, by omega⟩, ⟨10, by omega⟩,
            ⟨17 + (idx.val - 1), by omega⟩, ⟨17 + idx.val, by omega⟩,
            if hN : idx.val + 1 < W then ⟨17 + (idx.val + 1), by omega⟩ else ⟨14, by omega⟩]).eval
          interpretation mid =
          ![bus 9, bus 10, st.stack.getD (idx.val - 1) false, st.stack.getD idx.val false,
            st.stack.getD (idx.val + 1) false] := by
        funext r
        fin_cases r
        · simp [Circuit.eval_wiring, hmidBusVal]
        · simp [Circuit.eval_wiring, hmidBusVal]
        · simp [Circuit.eval_wiring, hprev]
        · simp [Circuit.eval_wiring, hcur]
        · simpa [Circuit.eval_wiring] using hnext
      rw [hvec, eval_nextSCore]
      have hidxEq : idx = ⟨idx.val, by omega⟩ := Fin.ext rfl
      rw [hidxEq, encodeHState_S _ idx.val hS]
      obtain ⟨j, hj⟩ : ∃ j, idx.val = j + 1 := ⟨idx.val - 1, by omega⟩
      cases op with
      | nop => simp [h9, h10, execStackOp_eq]
      | load => simp [h9, execStackOp_eq, hj]
      | constFalse => simp [h9, execStackOp_eq, hj]
      | constTrue => simp [h9, execStackOp_eq, hj]
      | not => simp [h9, h10, execStackOp_eq, hj]
      | and =>
        rw [h9, h10]
        simp only [execStackOp_eq, hj, List.getD_cons_succ, getD_drop_two_bool]
        rfl
      | or =>
        rw [h9, h10]
        simp only [execStackOp_eq, hj, List.getD_cons_succ, getD_drop_two_bool]
        rfl
      | qarg => simp [h9, h10, execStackOp_eq]
      | qcall => simp [h9, execStackOp_eq, hj]
  · simp only [hS, ↓reduceDIte]
    by_cases hM : idx.val < W + (n + s)
    · simp only [hM, ↓reduceDIte]
      set i := idx.val - W with hiDef
      have hiLt : i < n + s := by omega
      have hidxEq : idx = ⟨W + i, by omega⟩ := Fin.ext (by dsimp only; omega)
      by_cases hi : i < n
      · simp only [← hiDef, hi, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply, hmidSt idx]
        rw [hidxEq, encodeHState_M _ i hiLt, encodeHState_M _ i hiLt]
        cases op with
        | nop | load | qarg => simp [execStackOp_eq]
        | constFalse | constTrue | not | and | or | qcall =>
          have hmLt : st.mPtr < s := by
            cases hsafe with
            | intro _ hrest =>
              rcases hrest with ⟨_, _, _, _, hcf, hna, _, hqc⟩
              first | exact (hcf (Or.inl rfl)).1 | exact (hcf (Or.inr rfl)).1
                    | exact hna (Or.inl rfl) | exact hna (Or.inr (Or.inl rfl))
                    | exact hna (Or.inr (Or.inr rfl)) | exact (hqc rfl).1
          simp only [execStackOp_eq]
          rw [getD_set_bool (by omega)]
          have hne : i ≠ n + st.mPtr := by omega
          simp [hne]
      · simp only [← hiDef, hi, ↓reduceDIte, Circuit.eval_comp]
        set j := i - n
        have hjLt : j < s := by omega
        have hmp : mid ⟨17 + (W + (n + s) + j), by omega⟩ = decide (j = st.mPtr) := by
          rw [hmidSt ⟨W + (n + s) + j, by omega⟩, encodeHState_mPtr _ j (by omega)]
        have hcm : mid ⟨17 + idx.val, by omega⟩ = st.mem.getD i false := by
          rw [hmidSt idx, hidxEq, encodeHState_M _ i hiLt]
        have hvec : (Circuit.wiring signature
            ![⟨8, by omega⟩, ⟨17 + (W + (n + s) + j), by omega⟩, ⟨11, by omega⟩,
              ⟨17 + idx.val, by omega⟩]).eval interpretation mid =
            ![bus 8, decide (j = st.mPtr), bus 11, st.mem.getD i false] := by
          funext r; fin_cases r <;> simp [Circuit.eval_wiring, hmidBusVal, hmp, hcm]
        rw [hvec, eval_nextMGateCore, hidxEq, encodeHState_M _ i hiLt]
        have hjeq : (i = n + st.mPtr) ↔ (j = st.mPtr) := by omega
        cases op with
        | nop | load | qarg => simp [h8, execStackOp_eq]
        | constFalse =>
          have hmLt : st.mPtr < s := (hsafe.2.2.2.2.2.1 (Or.inl rfl)).1
          simp only [h8, h11, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length)]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
        | constTrue =>
          have hmLt : st.mPtr < s := (hsafe.2.2.2.2.2.1 (Or.inr rfl)).1
          simp only [h8, h11, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length)]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
        | not =>
          have hmLt : st.mPtr < s := hsafe.2.2.2.2.2.2.1 (Or.inl rfl)
          simp only [h8, h11, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length), headD_bool_eq_getD]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
        | and =>
          have hmLt : st.mPtr < s := hsafe.2.2.2.2.2.2.1 (Or.inr (Or.inl rfl))
          simp only [h8, h11, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length)]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
        | or =>
          have hmLt : st.mPtr < s := hsafe.2.2.2.2.2.2.1 (Or.inr (Or.inr rfl))
          simp only [h8, h11, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length)]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
        | qcall =>
          have hmLt : st.mPtr < s := (hsafe.2.2.2.2.2.2.2.2 rfl).1
          simp only [h8, h11, horacle rfl, execStackOp_eq]
          rw [getD_set_bool (by omega : n + st.mPtr < st.mem.length)]
          by_cases h : j = st.mPtr <;> simp [h, hjeq]
    · simp only [hM, ↓reduceDIte]
      by_cases hMP : idx.val < W + (n + s) + (s + 1)
      · simp only [hMP, ↓reduceDIte, Circuit.eval_comp]
        set j := idx.val - (W + (n + s))
        have hjLt : j < s + 1 := by omega
        have hidxEq : idx = ⟨W + (n + s) + j, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hprev : mid (if hj : j = 0 then ⟨14, by omega⟩
            else ⟨17 + (W + (n + s) + (j - 1)), by omega⟩) = decide (j = st.mPtr + 1) := by
          by_cases hj0 : j = 0
          · simp [hj0, hmid14]
          · simp only [hj0, ↓reduceDIte]
            rw [hmidSt ⟨W + (n + s) + (j - 1), by omega⟩, encodeHState_mPtr _ (j - 1) (by omega)]
            simp only [decide_eq_decide]; omega
        have hcur : mid ⟨17 + idx.val, by omega⟩ = decide (j = st.mPtr) := by
          rw [hmidSt idx, hidxEq, encodeHState_mPtr _ j hjLt]
        have hvec : (Circuit.wiring signature
            ![⟨8, by omega⟩,
              if hj : j = 0 then ⟨14, by omega⟩ else ⟨17 + (W + (n + s) + (j - 1)), by omega⟩,
              ⟨17 + idx.val, by omega⟩]).eval interpretation mid =
            ![bus 8, decide (j = st.mPtr + 1), decide (j = st.mPtr)] := by
          funext r
          fin_cases r
          · simp [Circuit.eval_wiring, hmidBusVal]
          · simpa [Circuit.eval_wiring] using hprev
          · simp [Circuit.eval_wiring, hcur]
        rw [hvec, eval_shiftOnCore, hidxEq, encodeHState_mPtr _ j hjLt, h8]
        clear hbus15 hbus16 hmidBusVal hmid0 hmid14 hmid16 hmidSt hprev hcur hvec
        cases op <;> rfl
      · simp only [hMP, ↓reduceDIte]
        by_cases hAP : idx.val < W + (n + s) + (s + 1) + (s + 2)
        · simp only [hAP, ↓reduceDIte, Circuit.eval_comp]
          set j := idx.val - (W + (n + s) + (s + 1))
          have hjLt : j < s + 2 := by omega
          have hidxEq : idx = ⟨W + (n + s) + (s + 1) + j, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hprev : mid (if hj : j = 0 then ⟨14, by omega⟩
              else ⟨17 + (W + (n + s) + (s + 1) + (j - 1)), by omega⟩) =
              decide (j = st.aPtr + 1) := by
            by_cases hj0 : j = 0
            · simp [hj0, hmid14]
            · simp only [hj0, ↓reduceDIte]
              rw [hmidSt ⟨W + (n + s) + (s + 1) + (j - 1), by omega⟩,
                encodeHState_aPtr _ (j - 1) (by omega)]
              simp only [decide_eq_decide]; omega
          have hcur : mid ⟨17 + idx.val, by omega⟩ = decide (j = st.aPtr) := by
            rw [hmidSt idx, hidxEq, encodeHState_aPtr _ j hjLt]
          have hvec : (Circuit.wiring signature
              ![⟨0, by omega⟩,
                if hj : j = 0 then ⟨14, by omega⟩
                else ⟨17 + (W + (n + s) + (s + 1) + (j - 1)), by omega⟩,
                ⟨17 + idx.val, by omega⟩]).eval interpretation mid =
              ![bus 0, decide (j = st.aPtr + 1), decide (j = st.aPtr)] := by
            funext r
            fin_cases r
            · simp [Circuit.eval_wiring, hmid0]
            · simpa [Circuit.eval_wiring] using hprev
            · simp [Circuit.eval_wiring, hcur]
          rw [hvec, eval_shiftOnCore, hidxEq, encodeHState_aPtr _ j hjLt, h0]
          clear hbus15 hbus16 hmidBusVal hmid0 hmid14 hmid16 hmidSt hprev hcur hvec
          cases op <;> rfl
        · simp only [hAP, ↓reduceDIte]
          by_cases hQ : idx.val < W + (n + s) + (s + 1) + (s + 2) + s
          · simp only [hQ, ↓reduceDIte, Circuit.eval_comp]
            set j := idx.val - (W + (n + s) + (s + 1) + (s + 2))
            have hjLt : j < s := by omega
            have hidxEq : idx = ⟨W + (n + s) + (s + 1) + (s + 2) + j, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hqp : mid ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s + j), by omega⟩ =
                decide (j = st.qBuf.length) := by
              rw [hmidSt ⟨W + (n + s) + (s + 1) + (s + 2) + s + j, by omega⟩,
                encodeHState_qPtr _ j (by omega)]
            have hcq : mid ⟨17 + idx.val, by omega⟩ = st.qBuf.getD j false := by
              rw [hmidSt idx, hidxEq, encodeHState_Q _ j hjLt]
            have hvec : (Circuit.wiring signature
                ![⟨7, by omega⟩, ⟨6, by omega⟩,
                  ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s + j), by omega⟩,
                  ⟨12, by omega⟩, ⟨17 + idx.val, by omega⟩]).eval interpretation mid =
                ![bus 7, bus 6, decide (j = st.qBuf.length), bus 12, st.qBuf.getD j false] := by
              funext r; fin_cases r <;> simp [Circuit.eval_wiring, hmidBusVal, hqp, hcq]
            rw [hvec, eval_nextQCore, hidxEq, encodeHState_Q _ j hjLt]
            cases op with
            | qarg =>
              simp only [h6, h7, h12, execStackOp_eq, decide_true, decide_false, Bool.false_eq_true,
                ↓reduceIte, Bool.true_and, reduceCtorEq]
              rw [getD_append_singleton_bool, headD_bool_eq_getD]
              by_cases h : j = st.qBuf.length <;> simp [h]
            | nop | load | constFalse | constTrue | not | and | or | qcall =>
              simp [h6, h7, execStackOp_eq]
          · simp only [hQ, ↓reduceDIte, Circuit.eval_comp]
            set j := idx.val - (W + (n + s) + (s + 1) + (s + 2) + s)
            have hjLt : j < s + 1 := by omega
            have hidxEq : idx = ⟨W + (n + s) + (s + 1) + (s + 2) + s + j, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hreset : mid (if j = 0 then ⟨16, by omega⟩ else ⟨14, by omega⟩) =
                decide (j = 0) := by
              by_cases hj0 : j = 0
              · simp [hj0, hmid16]
              · simp [hj0, hmid14]
            have hprev : mid (if hj : j = 0 then ⟨14, by omega⟩
                else ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s + (j - 1)), by omega⟩) =
                decide (j = st.qBuf.length + 1) := by
              by_cases hj0 : j = 0
              · simp [hj0, hmid14]
              · simp only [hj0, ↓reduceDIte]
                rw [hmidSt ⟨W + (n + s) + (s + 1) + (s + 2) + s + (j - 1), by omega⟩,
                  encodeHState_qPtr _ (j - 1) (by omega)]
                simp only [decide_eq_decide]; omega
            have hcur : mid ⟨17 + idx.val, by omega⟩ = decide (j = st.qBuf.length) := by
              rw [hmidSt idx, hidxEq, encodeHState_qPtr _ j hjLt]
            have hvec : (Circuit.wiring signature
                ![⟨7, by omega⟩, ⟨6, by omega⟩,
                  if j = 0 then ⟨16, by omega⟩ else ⟨14, by omega⟩,
                  if hj : j = 0 then ⟨14, by omega⟩
                  else ⟨17 + (W + (n + s) + (s + 1) + (s + 2) + s + (j - 1)), by omega⟩,
                  ⟨17 + idx.val, by omega⟩]).eval interpretation mid =
                ![bus 7, bus 6, decide (j = 0), decide (j = st.qBuf.length + 1),
                  decide (j = st.qBuf.length)] := by
              funext r
              fin_cases r
              · simp [Circuit.eval_wiring, hmidBusVal]
              · simp [Circuit.eval_wiring, hmidBusVal]
              · simpa [Circuit.eval_wiring] using hreset
              · simpa [Circuit.eval_wiring] using hprev
              · simp [Circuit.eval_wiring, hcur]
            rw [hvec, eval_nextQPtrCore, hidxEq, encodeHState_qPtr _ j hjLt, h6, h7]
            clear hbus15 hbus16 hmidBusVal hmid0 hmid14 hmid16 hmidSt hreset hprev hcur hvec
            cases op with
            | qarg => simp [execStackOp_eq]
            | qcall =>
              simp only [execStackOp_eq, List.length_nil, decide_true, ↓reduceIte]
              by_cases h : j = 0 <;> simp [h]
            | nop | load | constFalse | constTrue | not | and | or => rfl

end Papers.arxiv_2310_17762
