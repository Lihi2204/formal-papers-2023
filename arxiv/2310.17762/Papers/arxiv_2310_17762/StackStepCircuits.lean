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

public import Papers.arxiv_2310_17762.StackHardware
import Papers.arxiv_2310_17762.OracleCircuit
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.FinCases

/-!
# Relativized and Plain Stack-Machine Step Circuits and Uniform Code Generation

Builds the relativized (`oracleStepCore`) and plain (`plainStepCore`) one-step transition circuits
from `stepLogicCircuit`, proves their exact one-step semantics against `execStackOp`, and
establishes uniform polynomial-time circuit-code generation in unary `(n, s)`.

## Main definitions

* `oracleStepInWidth`, `oracleQueryCircuit`, `oracleStepCore`, `packOracleStepIn`: relativized
  one-step transition circuit over `oracleSignature`.
* `plainStepInWidth`, `plainStepCore`, `packPlainStepIn`: plain De Morgan one-step transition
  circuit over `signature` with 3-bit opcodes.

## Main results

* `eval_oracleStepCore`, `eval_plainStepCore`: exact one-step semantic agreement with
  `execStackOp` whenever `StackStepSafe` holds.
* `computableCircuitCode_stepLogicCircuit`, `computableCircuitCode_oracleStepCore`,
  `computableCircuitCode_plainStepCore`: uniform polynomial-time circuit-code generation.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Relativized (`oracleStepCore`) and Plain (`plainStepCore`) Step Cores -/

/-- Input width of `oracleStepCore n s`: 4 opcode bits + address tape + hardware state. -/
@[expose] def oracleStepInWidth (n s : ℕ) : ℕ :=
  4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s (stackOracleSteps s)

/-- Oracle query multiplexer: evaluates `A` on `Q[0..q-1]` for each `q ≤ s` and selects by
one-hot `qPtr`. -/
def oracleQueryCircuit (n s : ℕ) : Circuit oracleSignature (oracleStepInWidth n s) 1 :=
  let W := stackOracleSteps s
  let b := Nat.clog 2 (n + s)
  let stOff := 4 + (s + 1) * b
  let qOff := stOff + W + (n + s) + (s + 1) + (s + 2)
  let qPtrOff := qOff + s
  let qGates : Circuit oracleSignature (oracleStepInWidth n s) (s + 1) :=
    Circuit.pi fun q : Fin (s + 1) =>
      Circuit.oneGate (σ := oracleSignature) (.query q.val) fun i : Fin q.val =>
        ⟨qOff + i.val, by
          dsimp only [qOff, stOff, b, W]; unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩
  let qPtrWires : Circuit oracleSignature (oracleStepInWidth n s) (s + 1) :=
    Circuit.wiring oracleSignature fun q : Fin (s + 1) =>
      ⟨qPtrOff + q.val, by
        dsimp only [qPtrOff, qOff, stOff, b, W]
        unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩
  let muxBool : Circuit signature ((s + 1) + (s + 1)) 1 :=
    muxOneHotCircuit
      (fun q : Fin (s + 1) => Circuit.wiring signature fun _ => Fin.castAdd (s + 1) q)
      (fun q : Fin (s + 1) => Circuit.wiring signature fun _ => Fin.natAdd (s + 1) q)
  (muxBool.mapOp toOracle).comp (qPtrWires.append qGates)

/-- Relativized one-step transition circuit over `oracleSignature`. -/
def oracleStepCore (n s : ℕ) :
    Circuit oracleSignature (oracleStepInWidth n s) (stateWidth n s (stackOracleSteps s)) :=
  ((stepLogicCircuit n s (stackOracleSteps s)).mapOp toOracle).comp
    ((Circuit.id oracleSignature (oracleStepInWidth n s)).append (oracleQueryCircuit n s))

/-- Input width of `plainStepCore n s`: 3 opcode bits + address tape + hardware state. -/
@[expose] def plainStepInWidth (n s : ℕ) : ℕ :=
  3 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s (stackPlainSteps s)

/-- Plain De Morgan one-step transition circuit over `signature` (3-bit opcodes, no oracle). -/
def plainStepCore (n s : ℕ) :
    Circuit signature (plainStepInWidth n s) (stateWidth n s (stackPlainSteps s)) :=
  let b := Nat.clog 2 (n + s)
  let W := stackPlainSteps s
  let inW := plainStepInWidth n s
  let op3 : Circuit signature inW 3 :=
    Circuit.wiring signature fun i : Fin 3 =>
      ⟨i.val, by dsimp only [inW]; unfold plainStepInWidth; omega⟩
  let rest : Circuit signature inW ((s + 1) * b + stateWidth n s W) :=
    Circuit.wiring signature fun i : Fin ((s + 1) * b + stateWidth n s W) =>
      ⟨3 + i.val, by dsimp only [inW, b, W]; unfold plainStepInWidth; omega⟩
  let pad :=
    (((op3.append (constBitCircuit inW false)).append rest).append (constBitCircuit inW false))
  (stepLogicCircuit n s W).comp ((Circuit.wiring signature (Fin.cast (by
    dsimp only [b, W]; rw [stepInWidth_eq]; omega))).comp pad)

/-- Pack the input vector to `oracleStepCore n s`. -/
@[expose] def packOracleStepIn (n s : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (idx : Fin (oracleStepInWidth n s)) : Bool :=
  let b := Nat.clog 2 (n + s)
  if h0 : idx.val < 4 then
    encodeStackOp4 op ⟨idx.val, h0⟩
  else if h1 : idx.val < 4 + (s + 1) * b then
    let pos := idx.val - 4
    (addrs (pos / b)).testBit (pos % b)
  else
    encodeHState n s (stackOracleSteps s) st ⟨idx.val - (4 + (s + 1) * b), by
      have hlt := idx.isLt
      unfold oracleStepInWidth at hlt
      dsimp only [b] at h1 ⊢
      omega⟩

/-- Piecewise formula for `packOracleStepIn`. -/
theorem packOracleStepIn_eq (n s : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (idx : Fin (oracleStepInWidth n s)) :
    packOracleStepIn n s op addrs st idx =
      let b := Nat.clog 2 (n + s)
      if h0 : idx.val < 4 then encodeStackOp4 op ⟨idx.val, h0⟩
      else if h1 : idx.val < 4 + (s + 1) * b then
        let pos := idx.val - 4
        (addrs (pos / b)).testBit (pos % b)
      else
        encodeHState n s (stackOracleSteps s) st ⟨idx.val - (4 + (s + 1) * b), by
          have hlt := idx.isLt; unfold oracleStepInWidth at hlt; dsimp only [b] at h1 ⊢; omega⟩ :=
  rfl

/-- Pack the input vector to `plainStepCore n s` (3-bit opcodes). -/
@[expose] def packPlainStepIn (n s : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (idx : Fin (plainStepInWidth n s)) : Bool :=
  let b := Nat.clog 2 (n + s)
  if h0 : idx.val < 3 then
    encodeStackOp3 op ⟨idx.val, h0⟩
  else if h1 : idx.val < 3 + (s + 1) * b then
    let pos := idx.val - 3
    (addrs (pos / b)).testBit (pos % b)
  else
    encodeHState n s (stackPlainSteps s) st ⟨idx.val - (3 + (s + 1) * b), by
      have hlt := idx.isLt
      unfold plainStepInWidth at hlt
      dsimp only [b] at h1 ⊢
      omega⟩

/-- Piecewise formula for `packPlainStepIn`. -/
theorem packPlainStepIn_eq (n s : ℕ) (op : StackOp) (addrs : ℕ → ℕ)
    (st : StackMachineState) (idx : Fin (plainStepInWidth n s)) :
    packPlainStepIn n s op addrs st idx =
      let b := Nat.clog 2 (n + s)
      if h0 : idx.val < 3 then encodeStackOp3 op ⟨idx.val, h0⟩
      else if h1 : idx.val < 3 + (s + 1) * b then
        let pos := idx.val - 3
        (addrs (pos / b)).testBit (pos % b)
      else
        encodeHState n s (stackPlainSteps s) st ⟨idx.val - (3 + (s + 1) * b), by
          have hlt := idx.isLt; unfold plainStepInWidth at hlt; dsimp only [b] at h1 ⊢; omega⟩ :=
  rfl

/-- Exact one-step correctness of `oracleStepCore n s` under `oracleInterpretation A`. -/
theorem eval_oracleStepCore (A : Language Bool) (n s : ℕ) (op : StackOp)
    (addrs : ℕ → ℕ) (st : StackMachineState)
    (hmem : st.mem.length = n + s)
    (haddr : ∀ j < s + 1, addrs j < n + s)
    (hsafe : StackStepSafe (stackOracleSteps s) s op st) :
    (oracleStepCore n s).eval (oracleInterpretation A) (packOracleStepIn n s op addrs st) =
      encodeHState n s (stackOracleSteps s) (execStackOp A n addrs op st) := by
  set W := stackOracleSteps s
  set b := Nat.clog 2 (n + s)
  set inp := packOracleStepIn n s op addrs st
  have hqVal : (oracleQueryCircuit n s).eval (oracleInterpretation A) inp 0 =
      A.slice st.qBuf.length fun i => st.qBuf[i.val] := by
    unfold oracleQueryCircuit
    rw [Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation) (J := oracleInterpretation A)]
    have hqLe : st.qBuf.length < s + 1 := by have := hsafe.2.2.2.1; omega
    set mid := ((Circuit.wiring oracleSignature fun q : Fin (s + 1) =>
        (⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + s + q.val,
          by dsimp only [b, W]; unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩ :
          Fin (oracleStepInWidth n s))).append
      (Circuit.pi fun q : Fin (s + 1) =>
        Circuit.oneGate (σ := oracleSignature) (.query q.val) fun i : Fin q.val =>
          ⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + i.val,
            by dsimp only [b, W]; unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩)).eval
      (oracleInterpretation A) inp
    have hoh : ∀ q : Fin (s + 1),
        (Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (s + 1) q).eval
          interpretation mid 0 = decide (q = ⟨st.qBuf.length, hqLe⟩) := by
      intro q
      simp only [Circuit.eval_wiring, mid, Circuit.eval_append, Fin.append_left,
        Function.comp_apply]
      change packOracleStepIn n s op addrs st
        ⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + s + q.val, _⟩ = _
      unfold packOracleStepIn
      have hc1 : ¬4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + s + q.val < 4 := by omega
      have hc2 : ¬4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + s + q.val <
          4 + (s + 1) * Nat.clog 2 (n + s) := by dsimp only [b]; omega
      simp only [hc1, hc2, ↓reduceDIte]
      have hfin : (⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + s + q.val -
          (4 + (s + 1) * Nat.clog 2 (n + s)),
            by dsimp only [b, W]; rw [stateWidth_eq]; omega⟩ :
          Fin (stateWidth n s (stackOracleSteps s))) =
          ⟨W + (n + s) + (s + 1) + (s + 2) + s + q.val,
            by dsimp only [W]; rw [stateWidth_eq]; omega⟩ :=
        Fin.ext (by dsimp only [b, W]; omega)
      rw [hfin, encodeHState_qPtr st q.val q.isLt]
      simp [Fin.ext_iff]
    rw [eval_muxOneHotCircuit _ _ mid ⟨st.qBuf.length, hqLe⟩ hoh, Circuit.eval_wiring]
    simp only [mid, Circuit.eval_append, Function.comp_apply, Fin.append_right, Circuit.eval_pi,
      Circuit.eval_oneGate]
    change A.slice st.qBuf.length _ = A.slice st.qBuf.length _
    congr 1
    funext i
    change packOracleStepIn n s op addrs st
      ⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + i.val, _⟩ = _
    unfold packOracleStepIn
    have hc1 : ¬4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + i.val < 4 := by omega
    have hc2 : ¬4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + i.val <
        4 + (s + 1) * Nat.clog 2 (n + s) := by dsimp only [b]; omega
    simp only [hc1, hc2, ↓reduceDIte]
    have hiLt : i.val < s := by
      have hi : i.val < st.qBuf.length := i.isLt
      omega
    have hfin : (⟨4 + (s + 1) * b + W + (n + s) + (s + 1) + (s + 2) + i.val -
        (4 + (s + 1) * Nat.clog 2 (n + s)), by dsimp only [b, W]; rw [stateWidth_eq]; omega⟩ :
        Fin (stateWidth n s (stackOracleSteps s))) =
        ⟨W + (n + s) + (s + 1) + (s + 2) + i.val, by dsimp only [W]; rw [stateWidth_eq]; omega⟩ :=
      Fin.ext (by dsimp only [b, W]; omega)
    rw [hfin, encodeHState_Q st i.val hiLt]
    simp
  have hcomp : (oracleStepCore n s).eval (oracleInterpretation A) inp =
      (stepLogicCircuit n s W).eval interpretation
        (((Circuit.id oracleSignature (oracleStepInWidth n s)).append
          (oracleQueryCircuit n s)).eval (oracleInterpretation A) inp) := by
    unfold oracleStepCore
    refine (Circuit.eval_comp _ _ _).trans ?_
    rw [Circuit.eval_mapOp (I := interpretation) (J := oracleInterpretation A)]
    rfl
  rw [hcomp]
  have hinEq : ((Circuit.id oracleSignature (oracleStepInWidth n s)).append
      (oracleQueryCircuit n s)).eval (oracleInterpretation A) inp =
      (packStepIn n s W op addrs st (A.slice st.qBuf.length fun i => st.qBuf[i.val]) :
        Fin (oracleStepInWidth n s + 1) → Bool) := by
    funext idx
    by_cases hlt : idx.val < oracleStepInWidth n s
    · have hcast : idx = Fin.castAdd 1 ⟨idx.val, hlt⟩ := Fin.ext rfl
      rw [hcast, Circuit.eval_append, Fin.append_left, Circuit.id, Circuit.eval_wiring]
      simp only [Function.comp_apply, id_eq, inp]
      change packOracleStepIn n s op addrs st ⟨idx.val, hlt⟩ =
        packStepIn n s W op addrs st (A.slice st.qBuf.length fun i => st.qBuf[i.val])
          ⟨idx.val, by rw [stepInWidth_eq]; unfold oracleStepInWidth at hlt; dsimp only [W]; omega⟩
      rw [packStepIn_eq]
      dsimp only [packOracleStepIn]
      by_cases h0 : idx.val < 4
      · simp [h0]
      · by_cases h1 : idx.val < 4 + (s + 1) * Nat.clog 2 (n + s)
        · simp [h0, h1]
        · have h2 : idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := by
            dsimp only [W]; unfold oracleStepInWidth at hlt; omega
          simp only [h0, h1, h2, ↓reduceDIte]
          rfl
    · have hcast : idx = Fin.natAdd (oracleStepInWidth n s) 0 := by
        apply Fin.ext
        have hidxLt := idx.isLt
        simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        omega
      rw [hcast, Circuit.eval_append, Fin.append_right, hqVal]
      change A.slice st.qBuf.length _ =
        packStepIn n s W op addrs st (A.slice st.qBuf.length _)
          ⟨oracleStepInWidth n s,
            by rw [stepInWidth_eq]; unfold oracleStepInWidth; dsimp only [W]; omega⟩
      rw [packStepIn_eq]
      dsimp only
      have h0 : ¬oracleStepInWidth n s < 4 := by unfold oracleStepInWidth; omega
      have h1 : ¬oracleStepInWidth n s < 4 + (s + 1) * Nat.clog 2 (n + s) := by
        unfold oracleStepInWidth; omega
      have h2 : ¬oracleStepInWidth n s < 4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := by
        dsimp only [W]; unfold oracleStepInWidth; omega
      simp [h0, h1, h2]
  rw [hinEq]
  exact eval_stepLogicCircuit A n s W op addrs st _ hmem haddr hsafe fun _ => rfl

/-- Exact one-step correctness of `plainStepCore n s` on plain instructions. -/
theorem eval_plainStepCore (n s : ℕ) (op : StackOp) (hplain : op.isPlain = true)
    (addrs : ℕ → ℕ) (st : StackMachineState)
    (hmem : st.mem.length = n + s)
    (haddr : ∀ j < s + 1, addrs j < n + s)
    (hsafe : StackStepSafe (stackPlainSteps s) s op st) :
    (plainStepCore n s).eval interpretation (packPlainStepIn n s op addrs st) =
      encodeHState n s (stackPlainSteps s) (execStackOp (0 : Language Bool) n addrs op st) := by
  set W := stackPlainSteps s
  set b := Nat.clog 2 (n + s)
  set inp := packPlainStepIn n s op addrs st
  have h4eq : ∀ k : Fin 4,
      (if hk : k.val < 3 then encodeStackOp3 op ⟨k.val, hk⟩ else false) = encodeStackOp4 op k := by
    intro k
    cases op <;> simp [StackOp.isPlain_eq] at hplain <;> fin_cases k <;> rfl
  unfold plainStepCore
  rw [Circuit.eval_comp]
  have hinEq : ((Circuit.wiring signature (Fin.cast (by
      dsimp only [b, W]; rw [stepInWidth_eq]; omega))).comp
      ((((Circuit.wiring signature fun i : Fin 3 =>
          (⟨i.val, by unfold plainStepInWidth; omega⟩ : Fin (plainStepInWidth n s))).append
          (constBitCircuit (plainStepInWidth n s) false)).append
        (Circuit.wiring signature fun i : Fin ((s + 1) * b + stateWidth n s W) =>
          ⟨3 + i.val, by dsimp only [b, W]; unfold plainStepInWidth; omega⟩)).append
        (constBitCircuit (plainStepInWidth n s) false))).eval interpretation inp =
      packStepIn n s W op addrs st false := by
    have hcastEq : stepInWidth n s W = 3 + 1 + ((s + 1) * b + stateWidth n s W) + 1 := by
      dsimp only [b, W]; rw [stepInWidth_eq]; omega
    funext idx
    rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
    by_cases hlt : idx.val < 4 + (s + 1) * b + stateWidth n s W
    · have h1 : Fin.cast hcastEq idx = Fin.castAdd 1 ⟨idx.val, by omega⟩ := Fin.ext rfl
      rw [h1, Circuit.eval_append, Fin.append_left]
      by_cases h0 : idx.val < 4
      · have h2 : (⟨idx.val, by omega⟩ : Fin (3 + 1 + ((s + 1) * b + stateWidth n s W))) =
            Fin.castAdd _ ⟨idx.val, h0⟩ := Fin.ext rfl
        rw [h2, Circuit.eval_append, Fin.append_left]
        by_cases h03 : idx.val < 3
        · have h3 : (⟨idx.val, h0⟩ : Fin (3 + 1)) = Fin.castAdd 1 ⟨idx.val, h03⟩ := Fin.ext rfl
          rw [h3, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring, Function.comp_apply]
          simp only [inp]
          rw [packStepIn_eq]
          dsimp only [packPlainStepIn]
          simp only [h0, h03, ↓reduceDIte]
          have := h4eq ⟨idx.val, h0⟩
          simpa [h03] using this
        · have h3 : (⟨idx.val, h0⟩ : Fin (3 + 1)) = Fin.natAdd 3 0 :=
            Fin.ext (by simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero]; omega)
          rw [h3, Circuit.eval_append, Fin.append_right, eval_constBitCircuit]
          rw [packStepIn_eq]
          dsimp only
          simp only [h0, ↓reduceDIte]
          have := h4eq ⟨idx.val, h0⟩
          simpa [h03] using this
      · have h2 : (⟨idx.val, by omega⟩ : Fin (3 + 1 + ((s + 1) * b + stateWidth n s W))) =
            Fin.natAdd (3 + 1) ⟨idx.val - 4, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_natAdd]; omega)
        rw [h2, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring, Function.comp_apply]
        simp only [inp]
        rw [packStepIn_eq]
        dsimp only [packPlainStepIn]
        simp only [h0, ↓reduceDIte]
        have hc3 : ¬3 + (idx.val - 4) < 3 := by omega
        by_cases h1 : idx.val < 4 + (s + 1) * Nat.clog 2 (n + s)
        · have hc4 : 3 + (idx.val - 4) < 3 + (s + 1) * Nat.clog 2 (n + s) := by omega
          simp only [hc3, hc4, h1, ↓reduceDIte]
          have hsub : 3 + (idx.val - 4) - 3 = idx.val - 4 := by omega
          rw [hsub]
        · have hc4 : ¬3 + (idx.val - 4) < 3 + (s + 1) * Nat.clog 2 (n + s) := by omega
          have hlt' : idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := hlt
          simp only [hc3, hc4, h1, hlt', ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
    · have h1 : Fin.cast hcastEq idx =
          Fin.natAdd (3 + 1 + ((s + 1) * b + stateWidth n s W)) 0 := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        have hidxLt := idx.isLt
        have := stepInWidth_eq n s W
        dsimp only [b, W] at hidxLt hlt this ⊢
        omega
      rw [h1, Circuit.eval_append, Fin.append_right, eval_constBitCircuit]
      rw [packStepIn_eq]
      dsimp only
      have h0 : ¬idx.val < 4 := by omega
      have h1' : ¬idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) := by dsimp only [b] at hlt; omega
      have h2' : ¬idx.val < 4 + (s + 1) * Nat.clog 2 (n + s) + stateWidth n s W := hlt
      simp [h0, h1', h2']
  rw [hinEq]
  exact eval_stepLogicCircuit (0 : Language Bool) n s W op addrs st false hmem haddr hsafe
    fun hq => by rw [hq] at hplain; simp [StackOp.isPlain_eq] at hplain

/-! ### Uniform Polynomial-Time Code Generation (`ComputableCircuitCode`) -/

private theorem computableInPolyTime_stateWidth {α : Type} {enc : α ↪ List Bool}
    {n s W : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun a => stateWidth (n a) (s a) (W a)) enc encUnary := by
  simp_rw [stateWidth_eq]; fun_prop

private theorem computableInPolyTime_clog_ns {α : Type} {enc : α ↪ List Bool}
    {n s : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => Nat.clog 2 (n a + s a)) enc encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp (ComputableInPolyTime.unary_add' hn hs)

private theorem computableInPolyTime_stepInWidth {α : Type} {enc : α ↪ List Bool}
    {n s W : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun a => stepInWidth (n a) (s a) (W a)) enc encUnary := by
  have hb := computableInPolyTime_clog_ns hn hs
  have hst := computableInPolyTime_stateWidth hn hs hW
  simp_rw [stepInWidth_eq]; fun_prop

private theorem computableInPolyTime_min_nat {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => min (f a) (g a)) enc encNat :=
  (by fun_prop : ComputableInPolyTime (fun a => f a - (f a - g a)) enc encNat).of_enc_eq fun a =>
    by congr 1; omega

private theorem computableCircuitCode_stepBusCircuit {α : Type} {enc : α ↪ List Bool}
    {n s W : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => stepBusCircuit (n a) (s a) (W a))
      enc Boolean.encOp := by
  have hb := computableInPolyTime_clog_ns hn hs
  have hstU := computableInPolyTime_stateWidth hn hs hW
  have hinU := computableInPolyTime_stepInWidth hn hs hW
  have hinB : ComputableInPolyTime (fun a => stepInWidth (n a) (s a) (W a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hinU
  have hnB : ComputableInPolyTime n enc encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hsB : ComputableInPolyTime s enc encNat := ComputableInPolyTime.unary_to_binary.comp hs
  have hWB : ComputableInPolyTime W enc encNat := ComputableInPolyTime.unary_to_binary.comp hW
  have hbB : ComputableInPolyTime (fun a => Nat.clog 2 (n a + s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hb
  have hstB : ComputableInPolyTime (fun a => stateWidth (n a) (s a) (W a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hstU
  -- 1. `curAddrCircuit`
  have hcurAddr : Circuit.ComputableCircuitCode (fun a => curAddrCircuit (n a) (s a) (W a))
      enc Boolean.encOp := by
    simp_rw [curAddrCircuit_eq]
    apply Circuit.computableCircuitCode_pi hinB hb
    let encK := Circuit.encWithFinUnary enc fun a => Nat.clog 2 (n a + s a)
    have hfstK := Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.id' (encIn :=
      encK))
    have hkB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encK))
    have hs1K : ComputableInPolyTime (fun q : Σ a, Fin (Nat.clog 2 (n a + s a)) => s q.1 + 1)
        encK encUnary := ComputableInPolyTime.unary_add' (hs.comp hfstK) (.const 1)
    apply computableCircuitCode_muxOneHot (hinB.comp hfstK) hs1K
    · let encJ := Circuit.encWithFinUnary encK fun q => s q.1 + 1
      have hfstJ := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encJ))
      have hjB := Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := encJ))
      apply Circuit.computableCircuitCode_wiring (.const 1)
      let encI := Circuit.encWithFinUnary encJ fun _ => 1
      have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encI))
      have hBase := hfstK.comp (hfstJ.comp hfstI)
      have h1 := hsB.comp hBase
      have h2 := hbB.comp hBase
      have h3 := hWB.comp hBase
      have h4 := hnB.comp hBase
      have h5 := hjB.comp hfstI
      dsimp only
      fun_prop
    · let encJ := Circuit.encWithFinUnary encK fun q => s q.1 + 1
      have hfstJ := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encJ))
      have hjB := Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := encJ))
      apply Circuit.computableCircuitCode_wiring (.const 1)
      let encI := Circuit.encWithFinUnary encJ fun _ => 1
      have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encI))
      have hBase := hfstK.comp (hfstJ.comp hfstI)
      have h1 := hbB.comp hBase
      have h2 := hkB.comp (hfstJ.comp hfstI)
      have h3 := hjB.comp hfstI
      dsimp only
      fun_prop
  -- 2. `readMemCircuit`
  have hreadMem : Circuit.ComputableCircuitCode (fun a => readMemCircuit (n a) (s a))
      enc Boolean.encOp := by
    simp_rw [readMemCircuit_eq]
    have hnsU := ComputableInPolyTime.unary_add' hn hs
    have hrmInB : ComputableInPolyTime (fun a => Nat.clog 2 (n a + s a) + (n a + s a))
        enc encNat := by fun_prop
    apply computableCircuitCode_muxOneHot hrmInB hnsU
    · let encI := Circuit.encWithFinUnary enc fun a => n a + s a
      have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encI))
      have hiU := Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.id' (encIn :=
        encI))
      have hmI := hrmInB.comp hfstI
      have hbI := hb.comp hfstI
      simp_rw [addrEqCircuit_eq]
      apply Circuit.computableCircuitCode_balanced hmI
        (Circuit.computableCircuitCode_const and2Gate) (computableCircuitCode_constBit true hmI)
      have hleaves : ComputableInPolyTime
          (fun q : Σ a, Fin (n a + s a) => List.ofFn fun k : Fin (Nat.clog 2 (n q.1 + s q.1)) =>
            (if q.2.val.testBit k.val then
              Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (n q.1 + s q.1) k
            else not1Gate.comp (Circuit.wiring signature fun _ : Fin 1 =>
              Fin.castAdd (n q.1 + s q.1) k)).code)
          encI (encList Boolean.encCode) := by
        apply Circuit.computableInPolyTime_ofFn_unary hbI
        let encK := Circuit.encWithFinUnary encI fun q => Nat.clog 2 (n q.1 + s q.1)
        have hfstK := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := encK))
        have hkU := Circuit.computableInPolyTime_withFinUnary_val
          (ComputableInPolyTime.id' (encIn :=
          encK))
        have hkB := Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn := encK))
        have hcond : ComputableInPolyTime
            (fun r : Σ q : Σ a, Fin (n a + s a), Fin (Nat.clog 2 (n q.1 + s q.1)) =>
              decide (r.1.2.val.testBit r.2.val = true)) encK encBool := by
          have htb := ComputableInPolyTime.unary_testBit' (hiU.comp hfstK) hkU
          exact htb.of_enc_eq fun r => by simp
        have hwire : Circuit.ComputableCircuitCode
            (fun r : Σ q : Σ a, Fin (n a + s a), Fin (Nat.clog 2 (n q.1 + s q.1)) =>
              Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (n r.1.1 + s r.1.1) r.2)
            encK Boolean.encOp := by
          apply Circuit.computableCircuitCode_wiring (.const 1)
          let enc1 := Circuit.encWithFinUnary encK fun _ => 1
          have hfst1 :=
            Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.id' (encIn := enc1))
          exact (hkB.comp hfst1).of_enc_eq fun _ => rfl
        have hnot : Circuit.ComputableCircuitCode
            (fun r : Σ q : Σ a, Fin (n a + s a), Fin (Nat.clog 2 (n q.1 + s q.1)) =>
              not1Gate.comp (Circuit.wiring signature fun _ : Fin 1 =>
                Fin.castAdd (n r.1.1 + s r.1.1) r.2)) encK Boolean.encOp :=
          Circuit.computableCircuitCode_comp (hmI.comp hfstK)
            (Circuit.computableCircuitCode_const not1Gate) hwire
        exact (Circuit.computableCircuitCode_ite hcond hwire hnot).computableInPolyTime
      refine hleaves.of_enc_eq fun q => by congr 1; simp [List.map_ofFn]; rfl
    · let encI := Circuit.encWithFinUnary enc fun a => n a + s a
      have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encI))
      have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := encI))
      apply Circuit.computableCircuitCode_wiring (.const 1)
      let enc1 := Circuit.encWithFinUnary encI fun _ => 1
      have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        enc1))
      have h1 := hbB.comp (hfstI.comp hfst1)
      have h2 := hiB.comp hfst1
      dsimp only [Fin.val_natAdd]
      fun_prop
  -- 3. `loadedBitCircuit` and `stepBusCircuit`
  have hloaded : Circuit.ComputableCircuitCode (fun a => loadedBitCircuit (n a) (s a) (W a))
      enc Boolean.encOp := by
    simp_rw [loadedBitCircuit_eq]
    have hprojM : Circuit.ComputableCircuitCode
        (fun a => Circuit.wiring signature fun i : Fin (n a + s a) =>
          (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + W a + i.val,
            by rw [stepInWidth_eq, stateWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a))))
        enc Boolean.encOp := by
      apply Circuit.computableCircuitCode_wiring (ComputableInPolyTime.unary_add' hn hs)
      let encI := Circuit.encWithFinUnary enc fun a => n a + s a
      have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encI))
      have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := encI))
      have h1 := hsB.comp hfstI
      have h2 := hbB.comp hfstI
      have h3 := hWB.comp hfstI
      dsimp only
      fun_prop
    exact Circuit.computableCircuitCode_comp hinB hreadMem
      (Circuit.computableCircuitCode_append hinB hcurAddr hprojM)
  have hbus : Circuit.ComputableCircuitCode (fun a => stepBusCircuit (n a) (s a) (W a))
      enc Boolean.encOp := by
    simp_rw [stepBusCircuit_eq]
    have hcond0 : ComputableInPolyTime (fun a => decide (0 < W a)) enc encBool := by
      have h1 := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hW)
      exact h1.of_enc_eq fun _ => rfl
    have hcond1 : ComputableInPolyTime (fun a => decide (1 < W a)) enc encBool := by
      have h1 := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 1).prod hW)
      exact h1.of_enc_eq fun _ => rfl
    have hsel0 : Circuit.ComputableCircuitCode
        (fun a => if h0 : 0 < W a then
          Circuit.wiring signature fun _ : Fin 1 =>
            (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a),
              by rw [stepInWidth_eq, stateWidth_eq]; omega⟩ :
              Fin (stepInWidth (n a) (s a) (W a)))
        else constBitCircuit (stepInWidth (n a) (s a) (W a)) false) enc Boolean.encOp := by
      have hthen : Circuit.ComputableCircuitCode
          (fun a => Circuit.wiring signature fun _ : Fin 1 =>
            (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a),
              by rw [stepInWidth_eq, stateWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a))))
          enc Boolean.encOp := by
        apply Circuit.computableCircuitCode_wiring (.const 1)
        let enc1 := Circuit.encWithFinUnary enc fun _ => 1
        have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := enc1))
        have h1 := hsB.comp hfst1; have h2 := hbB.comp hfst1
        dsimp only; fun_prop
      have hite := Circuit.computableCircuitCode_ite hcond0 hthen
        (computableCircuitCode_constBit false hinB)
      refine Circuit.computableCircuitCode_of_computableInPolyTime
        (hite.computableInPolyTime.of_enc_eq fun a => ?_)
      by_cases h0 : 0 < W a <;> simp [h0]
    have hsel1 : Circuit.ComputableCircuitCode
        (fun a => if h1 : 1 < W a then
          Circuit.wiring signature fun _ : Fin 1 =>
            (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + 1,
              by rw [stepInWidth_eq, stateWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a)))
        else constBitCircuit (stepInWidth (n a) (s a) (W a)) false) enc Boolean.encOp := by
      have hthen : Circuit.ComputableCircuitCode
          (fun a => Circuit.wiring signature fun _ : Fin 1 =>
            (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + 1,
              by rw [stepInWidth_eq, stateWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a))))
          enc Boolean.encOp := by
        apply Circuit.computableCircuitCode_wiring (.const 1)
        let enc1 := Circuit.encWithFinUnary enc fun _ => 1
        have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := enc1))
        have h1 := hsB.comp hfst1; have h2 := hbB.comp hfst1
        dsimp only; fun_prop
      have hite := Circuit.computableCircuitCode_ite hcond1 hthen
        (computableCircuitCode_constBit false hinB)
      refine Circuit.computableCircuitCode_of_computableInPolyTime
        (hite.computableInPolyTime.of_enc_eq fun a => ?_)
      by_cases h1 : 1 < W a <;> simp [h1]
    have hop4 : Circuit.ComputableCircuitCode
        (fun a => Circuit.wiring signature fun i : Fin 4 =>
          (⟨i.val, by rw [stepInWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a))))
        enc Boolean.encOp := by
      apply Circuit.computableCircuitCode_wiring (.const 4)
      let enc4 := Circuit.encWithFinUnary enc fun _ => 4
      exact (Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := enc4))).of_enc_eq fun _ => rfl
    have hores : Circuit.ComputableCircuitCode
        (fun a => Circuit.wiring signature fun _ : Fin 1 =>
          (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + stateWidth (n a) (s a) (W a),
            by rw [stepInWidth_eq]; omega⟩ : Fin (stepInWidth (n a) (s a) (W a))))
        enc Boolean.encOp := by
      apply Circuit.computableCircuitCode_wiring (.const 1)
      let enc1 := Circuit.encWithFinUnary enc fun _ => 1
      have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        enc1))
      have h1 := hsB.comp hfst1; have h2 := hbB.comp hfst1; have h3 := hstB.comp hfst1
      dsimp only; fun_prop
    exact Circuit.computableCircuitCode_append hinB
      (Circuit.computableCircuitCode_append hinB
        (Circuit.computableCircuitCode_comp hinB
          (Circuit.computableCircuitCode_const baseSignalsCore)
          (Circuit.computableCircuitCode_append hinB
            (Circuit.computableCircuitCode_append hinB
              (Circuit.computableCircuitCode_append hinB hop4 hsel0) hsel1) hores))
        hloaded)
      (computableCircuitCode_constBit true hinB)
  exact hbus

private theorem computableCircuitCode_nextStatePi {α : Type} {enc : α ↪ List Bool}
    {n s W : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    Circuit.ComputableCircuitCode
      (fun a => Circuit.pi (nextStateBitCircuit (n a) (s a) (W a))) enc Boolean.encOp := by
  have hstU := computableInPolyTime_stateWidth hn hs hW
  have hnB : ComputableInPolyTime n enc encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hsB : ComputableInPolyTime s enc encNat := ComputableInPolyTime.unary_to_binary.comp hs
  have hWB : ComputableInPolyTime W enc encNat := ComputableInPolyTime.unary_to_binary.comp hW
  have hstB : ComputableInPolyTime (fun a => stateWidth (n a) (s a) (W a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hstU
  -- 4. `Circuit.pi (nextStateBitCircuit ...)`
  have hnextSt : Circuit.ComputableCircuitCode
      (fun a => Circuit.pi (nextStateBitCircuit (n a) (s a) (W a))) enc Boolean.encOp := by
    have htotB : ComputableInPolyTime (fun a => 17 + stateWidth (n a) (s a) (W a))
        enc encNat := by fun_prop
    apply Circuit.computableCircuitCode_pi htotB hstU
    let encQ := Circuit.encWithFinUnary enc fun a => stateWidth (n a) (s a) (W a)
    have hfstQ := Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.id' (encIn :=
      encQ))
    have hidxU := Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.id' (encIn :=
      encQ))
    have hidxB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encQ))
    have hnU := hn.comp hfstQ; have hsU := hs.comp hfstQ; have hWU := hW.comp hfstQ
    have hnBQ := hnB.comp hfstQ; have hsBQ := hsB.comp hfstQ; have hWBQ := hWB.comp hfstQ
    have hstBQ := hstB.comp hfstQ
    have htotBQ := htotB.comp hfstQ
    have mkConstWire : ∀ (k : ℕ) (core : Circuit signature k 1)
        (sel : (q : Σ a, Fin (stateWidth (n a) (s a) (W a))) → Fin k →
          Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))),
        (∀ j : Fin k, ComputableInPolyTime (fun q => (sel q j).val) encQ encNat) →
        Circuit.ComputableCircuitCode
          (fun q => core.comp (Circuit.wiring signature (sel q))) encQ Boolean.encOp := by
      intro k core sel hsel
      apply Circuit.computableCircuitCode_comp htotBQ (Circuit.computableCircuitCode_const core)
      apply Circuit.computableCircuitCode_wiring (.const k)
      let encJ := Circuit.encWithFinUnary encQ fun _ => k
      have hfstJ := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encJ))
      have hjU := Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.id' (encIn :=
        encJ))
      have hstep : ∀ (m : ℕ) (hm : m ≤ k), ComputableInPolyTime
          (fun r : Σ q : Σ a, Fin (stateWidth (n a) (s a) (W a)), Fin k =>
            if r.2.val < m then (sel r.1 r.2).val else 0) encJ encNat := by
        intro m
        induction m with
        | zero =>
          intro _
          exact (ComputableInPolyTime.const (encOut := encNat) 0).of_enc_eq fun _ => by simp
        | succ m ihm =>
          intro hm
          have hprev := ihm (by omega)
          have hbeq : ComputableInPolyTime
              (fun r : Σ q : Σ a, Fin (stateWidth (n a) (s a) (W a)), Fin k =>
                r.2.val == m) encJ encBool :=
            ComputableInPolyTime.unary_beq hjU (.const m)
          have hcur := (hsel ⟨m, hm⟩).comp hfstJ
          have hite := ComputableInPolyTime.ite' hbeq hcur hprev
          refine hite.of_enc_eq fun r => ?_
          dsimp only [Function.comp_apply]
          by_cases heq : r.2.val = m
          · have hfin : r.2 = ⟨m, hm⟩ := Fin.ext heq
            simp [hfin]
          · have hlt : (r.2.val < m + 1) ↔ (r.2.val < m) := by omega
            simp [beq_false_of_ne heq, hlt]
      exact (hstep k le_rfl).of_enc_eq fun r => by simp [r.2.isLt]
    have hltU : ∀ {f g : (Σ a, Fin (stateWidth (n a) (s a) (W a))) → ℕ},
        ComputableInPolyTime f encQ encUnary → ComputableInPolyTime g encQ encUnary →
        ComputableInPolyTime (fun q => decide (f q < g q)) encQ encBool := fun hf hg =>
      (ComputableInPolyTime.unary_lt.comp (hf.prod hg)).of_enc_eq fun _ => rfl
    have heq0U : ∀ {f : (Σ a, Fin (stateWidth (n a) (s a) (W a))) → ℕ},
        ComputableInPolyTime f encQ encUnary →
        ComputableInPolyTime (fun q => decide (f q = 0)) encQ encBool := fun {f} hf =>
      (ComputableInPolyTime.unary_beq hf (.const 0)).of_enc_eq fun q =>
        congrArg encBool (by cases h : f q == 0 <;> simp_all)
    have hOffMU := ComputableInPolyTime.unary_add' hWU (ComputableInPolyTime.unary_add' hnU hsU)
    have hOffMPU := ComputableInPolyTime.unary_add' hOffMU
      (ComputableInPolyTime.unary_add' hsU (.const 1))
    have hOffAPU := ComputableInPolyTime.unary_add' hOffMPU
      (ComputableInPolyTime.unary_add' hsU (.const 2))
    have hOffQU := ComputableInPolyTime.unary_add' hOffAPU hsU
    have hOffMB := ComputableInPolyTime.binary_add' hWBQ
      (ComputableInPolyTime.binary_add' hnBQ hsBQ)
    have hOffMPB := ComputableInPolyTime.binary_add' hOffMB
      (ComputableInPolyTime.binary_add' hsBQ (.const 1))
    have hOffAPB := ComputableInPolyTime.binary_add' hOffMPB
      (ComputableInPolyTime.binary_add' hsBQ (.const 2))
    have hOffQB := ComputableInPolyTime.binary_add' hOffAPB hsBQ
    have hStM1B := ComputableInPolyTime.binary_sub' hstBQ (.const 1)
    have h17Idx := ComputableInPolyTime.binary_add' (.const 17) hidxB
    have hB0 : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          nextS0Core.comp (Circuit.wiring signature
            (![⟨0, by omega⟩, ⟨8, by omega⟩, ⟨6, by omega⟩, ⟨15, by omega⟩,
              ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩] :
              Fin 7 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 7 nextS0Core _ fun j => by fin_cases j <;> exact ComputableInPolyTime.const _
    have hBS : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          nextSCore.comp (Circuit.wiring signature
            (![⟨9, by omega⟩, ⟨10, by omega⟩,
              ⟨17 + (q.2.val - 1), by have := q.2.isLt; omega⟩,
              ⟨17 + q.2.val, by have := q.2.isLt; omega⟩,
              if h : q.2.val + 1 < W q.1 then
                ⟨17 + (q.2.val + 1), by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩
              else ⟨14, by omega⟩] :
              Fin 5 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 5 nextSCore _ fun j => by
        fin_cases j
        · exact .const 9
        · exact .const 10
        · exact ComputableInPolyTime.binary_add' (.const 17)
            (ComputableInPolyTime.binary_sub' hidxB (.const 1))
        · exact h17Idx
        · have hc : ComputableInPolyTime
              (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
                decide (q.2.val + 1 < W q.1)) encQ encBool :=
            hltU (ComputableInPolyTime.unary_add' hidxU (.const 1)) hWU
          have ht := ComputableInPolyTime.binary_add' (.const 17)
            (ComputableInPolyTime.binary_add' hidxB (.const 1))
          exact (ComputableInPolyTime.ite' hc ht (.const 14)).of_enc_eq fun q => by
            by_cases h : q.2.val + 1 < W q.1 <;> simp [h]
    have hBM0 : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          Circuit.wiring signature fun _ : Fin 1 =>
            (⟨17 + q.2.val, by have := q.2.isLt; omega⟩ :
              Fin (17 + stateWidth (n q.1) (s q.1) (W q.1)))) encQ Boolean.encOp := by
      apply Circuit.computableCircuitCode_wiring (.const 1)
      let enc1 := Circuit.encWithFinUnary encQ fun _ => 1
      have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn := enc1))
      exact h17Idx.comp hfst1
    have hBM1 : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          nextMGateCore.comp (Circuit.wiring signature
            (![⟨8, by omega⟩,
              ⟨17 + min (W q.1 + (n q.1 + s q.1) + (q.2.val - W q.1 - n q.1))
                (stateWidth (n q.1) (s q.1) (W q.1) - 1),
                by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩,
              ⟨11, by omega⟩, ⟨17 + q.2.val, by have := q.2.isLt; omega⟩] :
              Fin 4 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 4 nextMGateCore _ fun j => by
        fin_cases j
        · exact .const 8
        · have harg := ComputableInPolyTime.binary_add' hOffMB
            (ComputableInPolyTime.binary_sub'
              (ComputableInPolyTime.binary_sub' hidxB hWBQ) hnBQ)
          exact ComputableInPolyTime.binary_add' (.const 17)
            (computableInPolyTime_min_nat harg hStM1B)
        · exact .const 11
        · exact h17Idx
    have hBMP : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          shiftOnCore.comp (Circuit.wiring signature
            (![⟨8, by omega⟩,
              if q.2.val - (W q.1 + (n q.1 + s q.1)) = 0 then ⟨14, by omega⟩
              else ⟨17 + min (W q.1 + (n q.1 + s q.1) + (q.2.val - (W q.1 + (n q.1 + s q.1)) - 1))
                (stateWidth (n q.1) (s q.1) (W q.1) - 1),
                by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩,
              ⟨17 + q.2.val, by have := q.2.isLt; omega⟩] :
              Fin 3 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 3 shiftOnCore _ fun j => by
        fin_cases j
        · exact .const 8
        · have hc := heq0U (ComputableInPolyTime.unary_sub' hidxU hOffMU)
          have harg := ComputableInPolyTime.binary_add' hOffMB
            (ComputableInPolyTime.binary_sub'
              (ComputableInPolyTime.binary_sub' hidxB hOffMB) (.const 1))
          have he := ComputableInPolyTime.binary_add' (.const 17)
            (computableInPolyTime_min_nat harg hStM1B)
          exact (ComputableInPolyTime.ite' hc (.const 14) he).of_enc_eq fun q => by
            by_cases h : q.2.val - (W q.1 + (n q.1 + s q.1)) = 0 <;> simp [h]
        · exact h17Idx
    have hBAP : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          shiftOnCore.comp (Circuit.wiring signature
            (![⟨0, by omega⟩,
              if q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) = 0 then ⟨14, by omega⟩
              else ⟨17 + min (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) +
                  (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) - 1))
                (stateWidth (n q.1) (s q.1) (W q.1) - 1),
                by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩,
              ⟨17 + q.2.val, by have := q.2.isLt; omega⟩] :
              Fin 3 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 3 shiftOnCore _ fun j => by
        fin_cases j
        · exact .const 0
        · have hc := heq0U (ComputableInPolyTime.unary_sub' hidxU hOffMPU)
          have harg := ComputableInPolyTime.binary_add' hOffMPB
            (ComputableInPolyTime.binary_sub'
              (ComputableInPolyTime.binary_sub' hidxB hOffMPB) (.const 1))
          have he := ComputableInPolyTime.binary_add' (.const 17)
            (computableInPolyTime_min_nat harg hStM1B)
          exact (ComputableInPolyTime.ite' hc (.const 14) he).of_enc_eq fun q => by
            by_cases h : q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) = 0 <;> simp [h]
        · exact h17Idx
    have hBQ : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          nextQCore.comp (Circuit.wiring signature
            (![⟨7, by omega⟩, ⟨6, by omega⟩,
              ⟨17 + min (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 +
                  (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2))))
                (stateWidth (n q.1) (s q.1) (W q.1) - 1),
                by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩,
              ⟨12, by omega⟩, ⟨17 + q.2.val, by have := q.2.isLt; omega⟩] :
              Fin 5 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 5 nextQCore _ fun j => by
        fin_cases j
        · exact .const 7
        · exact .const 6
        · have harg := ComputableInPolyTime.binary_add' hOffQB
            (ComputableInPolyTime.binary_sub' hidxB hOffAPB)
          exact ComputableInPolyTime.binary_add' (.const 17)
            (computableInPolyTime_min_nat harg hStM1B)
        · exact .const 12
        · exact h17Idx
    have hBQP : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (stateWidth (n a) (s a) (W a)) =>
          nextQPtrCore.comp (Circuit.wiring signature
            (![⟨7, by omega⟩, ⟨6, by omega⟩,
              if q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) = 0 then
                ⟨16, by omega⟩
              else ⟨14, by omega⟩,
              if q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) = 0 then
                ⟨14, by omega⟩
              else ⟨17 + min (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 +
                  (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) - 1))
                (stateWidth (n q.1) (s q.1) (W q.1) - 1),
                by have := stateWidth_eq (n q.1) (s q.1) (W q.1); omega⟩,
              ⟨17 + q.2.val, by have := q.2.isLt; omega⟩] :
              Fin 5 → Fin (17 + stateWidth (n q.1) (s q.1) (W q.1))))) encQ Boolean.encOp :=
      mkConstWire 5 nextQPtrCore _ fun j => by
        fin_cases j
        · exact .const 7
        · exact .const 6
        · have hc := heq0U (ComputableInPolyTime.unary_sub' hidxU hOffQU)
          exact (ComputableInPolyTime.ite' hc
            (.const (encOut := encNat) 16) (.const (encOut := encNat) 14)).of_enc_eq fun q => by
            by_cases h : q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) = 0
              <;> simp [h]
        · have hc := heq0U (ComputableInPolyTime.unary_sub' hidxU hOffQU)
          have harg := ComputableInPolyTime.binary_add' hOffQB
            (ComputableInPolyTime.binary_sub'
              (ComputableInPolyTime.binary_sub' hidxB hOffQB) (.const 1))
          have he := ComputableInPolyTime.binary_add' (.const 17)
            (computableInPolyTime_min_nat harg hStM1B)
          exact (ComputableInPolyTime.ite' hc (.const 14) he).of_enc_eq fun q => by
            by_cases h : q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) = 0
              <;> simp [h]
        · exact h17Idx
    have hcS := hltU hidxU hWU
    have hc0 := heq0U hidxU
    have hcM := hltU hidxU hOffMU
    have hcMi := hltU (ComputableInPolyTime.unary_sub' hidxU hWU) hnU
    have hcMP := hltU hidxU hOffMPU
    have hcAP := hltU hidxU hOffAPU
    have hcQ := hltU hidxU hOffQU
    have hcomb := Circuit.computableCircuitCode_ite hcS
      (Circuit.computableCircuitCode_ite hc0 hB0 hBS)
      (Circuit.computableCircuitCode_ite hcM
        (Circuit.computableCircuitCode_ite hcMi hBM0 hBM1)
        (Circuit.computableCircuitCode_ite hcMP hBMP
          (Circuit.computableCircuitCode_ite hcAP hBAP
            (Circuit.computableCircuitCode_ite hcQ hBQ hBQP))))
    refine Circuit.computableCircuitCode_of_computableInPolyTime
      (hcomb.computableInPolyTime.of_enc_eq fun q => ?_)
    have hminEq : ∀ {x y : ℕ}, x ≤ y → min x y = x := fun h => Nat.min_eq_left h
    have hswQ := stateWidth_eq (n q.1) (s q.1) (W q.1)
    rw [nextStateBitCircuit_eq]
    simp only [Function.comp_apply]
    by_cases h1 : q.2.val < W q.1
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : q.2.val = 0 <;> simp [h2]
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : q.2.val < W q.1 + (n q.1 + s q.1)
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        by_cases h3 : q.2.val - W q.1 < n q.1
        · simp [h3]
        · simp only [h3, ↓reduceDIte, ↓reduceIte]
          have hle : W q.1 + (n q.1 + s q.1) + (q.2.val - W q.1 - n q.1) ≤
              stateWidth (n q.1) (s q.1) (W q.1) - 1 := by omega
          congr 4; funext j; fin_cases j <;> simp [hminEq hle]
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        by_cases h3 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1)
        · simp only [h3, ↓reduceDIte, ↓reduceIte]
          by_cases h4 : q.2.val - (W q.1 + (n q.1 + s q.1)) = 0
          · simp [h4]
          · have hle : W q.1 + (n q.1 + s q.1) + (q.2.val - (W q.1 + (n q.1 + s q.1)) - 1) ≤
                stateWidth (n q.1) (s q.1) (W q.1) - 1 := by omega
            congr 4; funext j; fin_cases j <;> simp [h4, hminEq hle]
        · simp only [h3, ↓reduceDIte, ↓reduceIte]
          by_cases h4 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2)
          · simp only [h4, ↓reduceDIte, ↓reduceIte]
            by_cases h5 : q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) = 0
            · simp [h5]
            · have hle : W q.1 + (n q.1 + s q.1) + (s q.1 + 1) +
                  (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1)) - 1) ≤
                  stateWidth (n q.1) (s q.1) (W q.1) - 1 := by omega
              congr 4; funext j; fin_cases j <;> simp [h5, hminEq hle]
          · simp only [h4, ↓reduceDIte, ↓reduceIte]
            by_cases h5 : q.2.val < W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1
            · simp only [h5, ↓reduceDIte, ↓reduceIte]
              have hle : W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 +
                  (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2))) ≤
                  stateWidth (n q.1) (s q.1) (W q.1) - 1 := by omega
              congr 4; funext j; fin_cases j <;> simp [hminEq hle]
            · simp only [h5, ↓reduceDIte, ↓reduceIte]
              by_cases h6 : q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) +
                  s q.1) = 0
              · simp [h6]
              · have hle : W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1 +
                    (q.2.val - (W q.1 + (n q.1 + s q.1) + (s q.1 + 1) + (s q.1 + 2) + s q.1) - 1) ≤
                    stateWidth (n q.1) (s q.1) (W q.1) - 1 := by
                  have := q.2.isLt; omega
                congr 4; funext j; fin_cases j <;> simp [h6, hminEq hle]
  exact hnextSt

/-- Uniform polynomial-time circuit-code generation for `stepLogicCircuit`. -/
theorem computableCircuitCode_stepLogicCircuit {α : Type} {enc : α ↪ List Bool}
    {n s W : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => stepLogicCircuit (n a) (s a) (W a))
      enc Boolean.encOp := by
  have hb := computableInPolyTime_clog_ns hn hs
  have hstU := computableInPolyTime_stateWidth hn hs hW
  have hinU := computableInPolyTime_stepInWidth hn hs hW
  have hinB : ComputableInPolyTime (fun a => stepInWidth (n a) (s a) (W a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hinU
  have hsB : ComputableInPolyTime s enc encNat := ComputableInPolyTime.unary_to_binary.comp hs
  have hbB : ComputableInPolyTime (fun a => Nat.clog 2 (n a + s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hb
  have hbus := computableCircuitCode_stepBusCircuit hn hs hW
  have hnextSt := computableCircuitCode_nextStatePi hn hs hW
  -- 5. Combine `stepBusCircuit` and `nextStateBitCircuit`
  simp_rw [stepLogicCircuit_eq]
  have hprojSt : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring signature fun i : Fin (stateWidth (n a) (s a) (W a)) =>
        (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + i.val, by rw [stepInWidth_eq]; omega⟩ :
          Fin (stepInWidth (n a) (s a) (W a)))) enc Boolean.encOp := by
    apply Circuit.computableCircuitCode_wiring hstU
    let encI := Circuit.encWithFinUnary enc fun a => stateWidth (n a) (s a) (W a)
    have hfstI := Circuit.computableInPolyTime_withFinUnary_fst (ComputableInPolyTime.id' (encIn :=
      encI))
    have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encI))
    have h1 := hsB.comp hfstI; have h2 := hbB.comp hfstI
    dsimp only; fun_prop
  exact Circuit.computableCircuitCode_comp hinB hnextSt
    (Circuit.computableCircuitCode_append hinB hbus hprojSt)

/-- Uniform polynomial-time circuit-code generation for `oracleStepCore`. -/
theorem computableCircuitCode_oracleStepCore {α : Type} {enc : α ↪ List Bool}
    {n s : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => oracleStepCore (n a) (s a)) enc encOracleOp := by
  have hW : ComputableInPolyTime (fun a => stackOracleSteps (s a)) enc encUnary := by
    simp_rw [stackOracleSteps_eq]; fun_prop
  have hb := computableInPolyTime_clog_ns hn hs
  have hstU := computableInPolyTime_stateWidth hn hs hW
  have hinU : ComputableInPolyTime (fun a => oracleStepInWidth (n a) (s a)) enc encUnary := by
    unfold oracleStepInWidth; fun_prop
  have hinB : ComputableInPolyTime (fun a => oracleStepInWidth (n a) (s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hinU
  have hs1U : ComputableInPolyTime (fun a => s a + 1) enc encUnary := by fun_prop
  have hnB : ComputableInPolyTime n enc encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hsB : ComputableInPolyTime s enc encNat := ComputableInPolyTime.unary_to_binary.comp hs
  have hWB : ComputableInPolyTime (fun a => stackOracleSteps (s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hW
  have hbB : ComputableInPolyTime (fun a => Nat.clog 2 (n a + s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hb
  have hquery : Circuit.ComputableCircuitCode (fun a => oracleQueryCircuit (n a) (s a))
      enc encOracleOp := by
    unfold oracleQueryCircuit
    have hqGates : Circuit.ComputableCircuitCode
        (fun a => Circuit.pi fun q : Fin (s a + 1) =>
          Circuit.oneGate (σ := oracleSignature) (.query q.val) fun i : Fin q.val =>
            (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + stackOracleSteps (s a) + (n a + s a) +
                (s a + 1) + (s a + 2) + i.val,
              by unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩ :
              Fin (oracleStepInWidth (n a) (s a)))) enc encOracleOp := by
      apply Circuit.computableCircuitCode_pi hinB hs1U
      let encQ := Circuit.encWithFinUnary enc fun a => s a + 1
      have hfstQ := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encQ))
      have hqU := Circuit.computableInPolyTime_withFinUnary_val (ComputableInPolyTime.id' (encIn :=
        encQ))
      have hqOp : ComputableInPolyTime
          (fun p : Σ a, Fin (s a + 1) => OracleOp.query p.2.val) encQ encOracleOp :=
        computableInPolyTime_sumToOracleOp.comp
          ((ComputableInPolyTime.sumInr encOp encUnary).comp hqU)
      have hwires : ComputableInPolyTime
          (fun p : Σ a, Fin (s a + 1) => List.ofFn fun i : Fin p.2.val =>
            4 + (s p.1 + 1) * Nat.clog 2 (n p.1 + s p.1) + stackOracleSteps (s p.1) +
              (n p.1 + s p.1) + (s p.1 + 1) + (s p.1 + 2) + i.val)
          encQ (encList encNat) := by
        apply Circuit.computableInPolyTime_ofFn_unary hqU
        let encI := Circuit.encWithFinUnary encQ fun p => p.2.val
        have hfstI := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := encI))
        have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn := encI))
        have hBase := hfstQ.comp hfstI
        have h1 := hsB.comp hBase; have h2 := hbB.comp hBase
        have h3 := hWB.comp hBase; have h4 := hnB.comp hBase
        fun_prop
      have hcode : ComputableInPolyTime
          (fun p : Σ a, Fin (s a + 1) =>
            ([(OracleOp.query p.2.val, List.ofFn fun i : Fin p.2.val =>
                4 + (s p.1 + 1) * Nat.clog 2 (n p.1 + s p.1) + stackOracleSteps (s p.1) +
                  (n p.1 + s p.1) + (s p.1 + 1) + (s p.1 + 2) + i.val)],
             [oracleStepInWidth (n p.1) (s p.1)])) encQ encOracleCode :=
        ((hqOp.prod hwires).cons' (.const [])).prod ((hinB.comp hfstQ).cons' (.const []))
      refine Circuit.computableCircuitCode_of_computableInPolyTime (hcode.of_enc_eq fun p => ?_)
      congr 1
    have hqPtr : Circuit.ComputableCircuitCode
        (fun a => Circuit.wiring oracleSignature fun q : Fin (s a + 1) =>
          (⟨4 + (s a + 1) * Nat.clog 2 (n a + s a) + stackOracleSteps (s a) + (n a + s a) +
              (s a + 1) + (s a + 2) + s a + q.val,
            by unfold oracleStepInWidth; rw [stateWidth_eq]; omega⟩ :
            Fin (oracleStepInWidth (n a) (s a)))) enc encOracleOp := by
      apply Circuit.computableCircuitCode_wiring hs1U
      let encQ := Circuit.encWithFinUnary enc fun a => s a + 1
      have hfstQ := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn :=
        encQ))
      have hqB := Circuit.computableInPolyTime_withFinUnary_val_binary
        (ComputableInPolyTime.id' (encIn := encQ))
      have h1 := hsB.comp hfstQ; have h2 := hbB.comp hfstQ
      have h3 := hWB.comp hfstQ; have h4 := hnB.comp hfstQ
      dsimp only; fun_prop
    have hmux : Circuit.ComputableCircuitCode
        (fun a => (muxOneHotCircuit
          (fun q : Fin (s a + 1) => Circuit.wiring signature fun _ : Fin 1 =>
            Fin.castAdd (s a + 1) q)
          (fun q : Fin (s a + 1) => Circuit.wiring signature fun _ : Fin 1 =>
            Fin.natAdd (s a + 1) q)).mapOp toOracle) enc encOracleOp := by
      apply computableCircuitCode_mapOp_toOracle
      apply computableCircuitCode_muxOneHot (by fun_prop) hs1U
      · let encQ := Circuit.encWithFinUnary enc fun a => s a + 1
        have hqB := Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn := encQ))
        apply Circuit.computableCircuitCode_wiring (.const 1)
        let enc1 := Circuit.encWithFinUnary encQ fun _ => 1
        have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := enc1))
        exact (hqB.comp hfst1).of_enc_eq fun _ => rfl
      · let encQ := Circuit.encWithFinUnary enc fun a => s a + 1
        have hfstQ := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := encQ))
        have hqB := Circuit.computableInPolyTime_withFinUnary_val_binary
          (ComputableInPolyTime.id' (encIn := encQ))
        apply Circuit.computableCircuitCode_wiring (.const 1)
        let enc1 := Circuit.encWithFinUnary encQ fun _ => 1
        have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
          (ComputableInPolyTime.id' (encIn := enc1))
        have h1 := hsB.comp (hfstQ.comp hfst1)
        have h2 := hqB.comp hfst1
        dsimp only [Fin.val_natAdd]; fun_prop
    exact Circuit.computableCircuitCode_comp hinB hmux
      (Circuit.computableCircuitCode_append hinB hqPtr hqGates)
  unfold oracleStepCore
  exact Circuit.computableCircuitCode_comp hinB
    (computableCircuitCode_mapOp_toOracle (computableCircuitCode_stepLogicCircuit hn hs hW))
    (Circuit.computableCircuitCode_append hinB (Circuit.computableCircuitCode_id hinU) hquery)

/-- Uniform polynomial-time circuit-code generation for `plainStepCore`. -/
theorem computableCircuitCode_plainStepCore {α : Type} {enc : α ↪ List Bool}
    {n s : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => plainStepCore (n a) (s a)) enc Boolean.encOp := by
  have hW : ComputableInPolyTime (fun a => stackPlainSteps (s a)) enc encUnary := by
    simp_rw [stackPlainSteps_eq]; fun_prop
  have hb := computableInPolyTime_clog_ns hn hs
  have hstU := computableInPolyTime_stateWidth hn hs hW
  have hinU : ComputableInPolyTime (fun a => plainStepInWidth (n a) (s a)) enc encUnary := by
    unfold plainStepInWidth; fun_prop
  have hinB : ComputableInPolyTime (fun a => plainStepInWidth (n a) (s a)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hinU
  have hstepU := computableInPolyTime_stepInWidth hn hs hW
  unfold plainStepCore
  have hop3 : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring signature fun i : Fin 3 =>
        (⟨i.val, by unfold plainStepInWidth; omega⟩ : Fin (plainStepInWidth (n a) (s a))))
      enc Boolean.encOp := by
    apply Circuit.computableCircuitCode_wiring (.const 3)
    let enc3 := Circuit.encWithFinUnary enc fun _ => 3
    exact (Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := enc3))).of_enc_eq fun _ => rfl
  have hrestU : ComputableInPolyTime
      (fun a => (s a + 1) * Nat.clog 2 (n a + s a) + stateWidth (n a) (s a) (stackPlainSteps (s a)))
      enc encUnary := by fun_prop
  have hrest : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring signature fun i : Fin ((s a + 1) * Nat.clog 2 (n a + s a) +
          stateWidth (n a) (s a) (stackPlainSteps (s a))) =>
        (⟨3 + i.val, by unfold plainStepInWidth; omega⟩ : Fin (plainStepInWidth (n a) (s a))))
      enc Boolean.encOp := by
    apply Circuit.computableCircuitCode_wiring hrestU
    let encI := Circuit.encWithFinUnary enc fun a =>
      (s a + 1) * Nat.clog 2 (n a + s a) + stateWidth (n a) (s a) (stackPlainSteps (s a))
    have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encI))
    dsimp only; fun_prop
  have hcast : Circuit.ComputableCircuitCode
      (fun a => Circuit.wiring signature
        (Fin.cast (by rw [stepInWidth_eq]; omega :
          stepInWidth (n a) (s a) (stackPlainSteps (s a)) =
            3 + 1 + ((s a + 1) * Nat.clog 2 (n a + s a) +
              stateWidth (n a) (s a) (stackPlainSteps (s a))) + 1))) enc Boolean.encOp := by
    apply Circuit.computableCircuitCode_wiring hstepU
    let encI := Circuit.encWithFinUnary enc fun a =>
      stepInWidth (n a) (s a) (stackPlainSteps (s a))
    have hiB := Circuit.computableInPolyTime_withFinUnary_val_binary
      (ComputableInPolyTime.id' (encIn := encI))
    exact hiB.of_enc_eq fun _ => rfl
  exact Circuit.computableCircuitCode_comp hinB (computableCircuitCode_stepLogicCircuit hn hs hW)
    (Circuit.computableCircuitCode_comp hinB hcast
      (Circuit.computableCircuitCode_append hinB
        (Circuit.computableCircuitCode_append hinB
          (Circuit.computableCircuitCode_append hinB hop3
            (computableCircuitCode_constBit false hinB))
          hrest)
        (computableCircuitCode_constBit false hinB)))

end Papers.arxiv_2310_17762
