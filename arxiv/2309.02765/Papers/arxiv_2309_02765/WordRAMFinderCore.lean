module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.FinderDP
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Word RAM Finder Core: Layout, Subprograms, and Phases 0–2 (Theorem 4)

Defines the 16-register layout, dynamic workspace bounds, structured `Cslib.WordRAM` subprograms,
and execution proofs for Phases 0–2 (table initialization, Fibonacci table generation, greedy
Fibonacci extraction, and forward layered-DAG DP) of the `O(log n)`-time representation finder
for **Theorem 4 & Remark 5** (`main.tex:325-341`).

## Main definitions

- `Papers.arxiv_2309_02765.finderDynBase`, `finderFitConst`:
  memory layout and word-size capacity constant parameterized by a `CompDFA Bool`.
- `Papers.arxiv_2309_02765.initTablesCode`, `fibGenCode`, `greedyCode`, `dpRunCode`:
  structured Word RAM subprograms for Phases 0–2.

## Main results

- `Papers.arxiv_2309_02765.initTablesCode_exec`, `fibGenCode_exec`, `greedyCode_exec`,
  `dpRunCode_exec`: execution and invariant certificates for Phases 0–2.
-/

public section

namespace Papers.arxiv_2309_02765

open Cslib.WordRAM

/-! ## Registers and fixed memory layout -/

/-- Register holding constant `0`. -/
abbrev rZero : Fin 16 := 0
/-- Register holding constant `1`. -/
abbrev rOne : Fin 16 := 1
/-- Register holding input `n`, greedy remainder, or emitted output length. -/
abbrev rN : Fin 16 := 2
/-- Register holding `m = fibLen n`. -/
abbrev rM : Fin 16 := 3
/-- Register holding `L = M.numStates + fibLen n`. -/
abbrev rL : Fin 16 := 4
/-- Register holding base address of the padded greedy bit array `y`. -/
abbrev rYBase : Fin 16 := 5
/-- Register holding base address of the `(L + 1) * K` DP parent table. -/
abbrev rDPBase : Fin 16 := 6
/-- Register holding base address of the reversed output buffer. -/
abbrev rRevBase : Fin 16 := 7
/-- Output register holding the address of the length-prefixed bit array. -/
abbrev finderOutReg : Fin 16 := 8
/-- Loop index register. -/
abbrev rIdx : Fin 16 := 9
/-- State index register. -/
abbrev rS : Fin 16 := 10
/-- Action / active state register. -/
abbrev rAct : Fin 16 := 11
/-- Loop limit register (`K = finderWidth M` or next Fibonacci value). -/
abbrev rLim : Fin 16 := 12
/-- Scratch register 0. -/
abbrev rT0 : Fin 16 := 13
/-- Scratch register 1. -/
abbrev rT1 : Fin 16 := 14
/-- Scratch register 2. -/
abbrev rT2 : Fin 16 := 15

/-- Base address of the dynamic workspace (immediately after the `7 * K` static table words). -/
@[expose]
def finderDynBase (M : CompDFA Bool) : ℕ :=
  2 + 7 * finderWidth M

/-- Word-size capacity constant `C` for a fixed `CompDFA Bool` `M`: every memory address and
intermediate value touched on input `n` is `≤ finderFitConst M * (n + 2)`. -/
@[expose]
def finderFitConst (M : CompDFA Bool) : ℕ :=
  20 * (finderWidth M + 6) * (M.numStates + 4)

/-- Total DP depth `L = M.numStates + fibLen n`. -/
abbrev finderL (M : CompDFA Bool) (n : ℕ) : ℕ := M.numStates + fibLen n
/-- Base address of the padded greedy bit array `y`. -/
abbrev finderYBase (M : CompDFA Bool) (n : ℕ) : ℕ := finderDynBase M + fibLen n
/-- Base address of the DP parent table. -/
abbrev finderDPBase (M : CompDFA Bool) (n : ℕ) : ℕ := finderYBase M n + finderL M n
/-- Base address of the reversed backtrack buffer. -/
abbrev finderRevBase (M : CompDFA Bool) (n : ℕ) : ℕ :=
  finderDPBase M n + (finderL M n + 1) * finderWidth M
/-- Base address of the length-prefixed final output array. -/
abbrev finderOutBase (M : CompDFA Bool) (n : ℕ) : ℕ := finderRevBase M n + finderL M n
/-- Padded greedy word `0^S ++ greedyBits n` fed into the layered-DAG DP. -/
abbrev finderYWord (M : CompDFA Bool) (n : ℕ) : List Bool :=
  List.replicate M.numStates false ++ greedyBits n

/-! ## Structured Word RAM subprograms -/

/-- Write a compile-time constant list `vals` into contiguous memory starting at `base`. -/
private def writeListCode : ℕ → List ℕ → Code .standard 16
  | _, [] => ram[ rT0 ← #0 ]
  | base, v :: vs =>
      .seq (ram[ rT0 ← #base; rT1 ← #v; *rT0 ← rT1 ]) (writeListCode (base + 1) vs)

/-- Phase 0: load input `n = mem[1]` and populate the static transition and acceptance tables. -/
def initTablesCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (writeListCode 2 (finderTransTable M ++ finderAccTable M))
    (ram[ rZero ← #0; rOne ← #1; rN ← *rOne ])

private def fibGenBody (M : CompDFA Bool) : Code .standard 16 := ram[
  rT0 ← #(finderDynBase M);
  rT0 ← rT0 + rM;
  *rT0 ← rAct;
  rT1 ← rAct + rLim;
  rAct ← rLim;
  rLim ← rT1;
  rM ← rM + rOne ]

/-- Phase 1a: generate `F_2, ..., F_{m+1} ≤ n` at `[dynBase, dynBase + m)` and set `rM = m`. -/
def fibGenCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (ram[ rT2 ← rN + rOne; rAct ← #1; rLim ← #2; rM ← #0 ])
    (.loop (.lt rAct rT2) (fibGenBody M))

private def setupBasesCode (M : CompDFA Bool) : Code .standard 16 := ram[
  rT0 ← #(M.numStates);
  rL ← rM + rT0;
  rT0 ← #(finderDynBase M);
  rYBase ← rT0 + rM;
  rDPBase ← rYBase + rL;
  rT0 ← rL + rOne;
  rT1 ← #(finderWidth M);
  rT0 ← rT0 * rT1;
  rRevBase ← rDPBase + rT0;
  finderOutReg ← rRevBase + rL;
  rIdx ← #0 ]

private def greedyBody (M : CompDFA Bool) : Code .standard 16 := ram[
  rT0 ← rM - rOne;
  rT0 ← rT0 - rIdx;
  rT1 ← #(finderDynBase M);
  rT0 ← rT1 + rT0;
  rT0 ← *rT0;
  if rN < rT0 then [
    rT1 ← #0
  ] else [
    rN ← rN - rT0;
    rT1 ← #1
  ];
  rT0 ← #(M.numStates);
  rT0 ← rYBase + rT0;
  rT0 ← rT0 + rIdx;
  *rT0 ← rT1;
  rIdx ← rIdx + rOne ]

/-- Phase 1b: compute all dynamic array base pointers and extract greedy Fibonacci bits into
`[yBase + S, yBase + S + m)`. -/
def greedyCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (setupBasesCode M) (.loop (.lt rIdx rM) (greedyBody M))

private def dpEdgeRead (a : Fin 3) : Code .standard 16 := ram[
  rT0 ← #6;
  rT0 ← rT0 * rS;
  rT1 ← #3;
  rT1 ← rT1 * rT2;
  rT0 ← rT0 + rT1;
  rT1 ← #(2 + a.val);
  rT0 ← rT0 + rT1;
  rT0 ← *rT0 ]

private def dpEdgeWrite (a : Fin 3) : Code .standard 16 := ram[
  if rT0 < rLim then [
    rT1 ← rIdx + rOne;
    rT1 ← rT1 * rLim;
    rT1 ← rT1 + rDPBase;
    rT1 ← rT1 + rT0;
    rAct ← #3;
    rAct ← rAct * rS;
    rT0 ← #(1 + a.val);
    rAct ← rAct + rT0;
    *rT1 ← rAct
  ] else [
    rT0 ← #0
  ] ]

private def dpEdgeCode (a : Fin 3) : Code .standard 16 :=
  .seq (dpEdgeRead a) (dpEdgeWrite a)

private def dpThreeEdges : Code .standard 16 :=
  .seq (dpEdgeCode ⟨0, by omega⟩)
    (.seq (dpEdgeCode ⟨1, by omega⟩) (dpEdgeCode ⟨2, by omega⟩))

private def dpStateBody : Code .standard 16 :=
  .seq (ram[
    rT0 ← rIdx * rLim;
    rT0 ← rT0 + rDPBase;
    rT0 ← rT0 + rS;
    rT0 ← *rT0 ])
    (.seq (.branch (.lt rZero rT0) dpThreeEdges (ram[ rT0 ← #0 ]))
      (ram[ rS ← rS + rOne ]))

private def dpLayerBody : Code .standard 16 :=
  .seq (ram[ rT0 ← rYBase + rIdx; rT2 ← *rT0; rS ← #0 ])
    (.seq (.loop (.lt rS rLim) dpStateBody) (ram[ rIdx ← rIdx + rOne ]))

/-- Phase 2: run the forward layered-DAG DP over layers `0 .. L - 1`. -/
def dpRunCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (ram[
    rT0 ← #(finderStart M).val;
    rT0 ← rDPBase + rT0;
    *rT0 ← rOne;
    rLim ← #(finderWidth M);
    rIdx ← #0 ])
    (.loop (.lt rIdx rL) dpLayerBody)

/-! ## Shared invariant predicates and word-size capacity helpers -/

/-- Fixed base-pointer register invariant preserved after `setupBasesCode`. -/
structure FinderBaseRegs (M : CompDFA Bool) (n : ℕ) (x : Data 16) : Prop where
  /-- `rZero = 0`. -/
  zero_eq : x.regs rZero = 0
  /-- `rOne = 1`. -/
  one_eq : x.regs rOne = 1
  /-- `rM = fibLen n`. -/
  m_eq : x.regs rM = fibLen n
  /-- `rL = finderL M n`. -/
  l_eq : x.regs rL = finderL M n
  /-- `rYBase = finderYBase M n`. -/
  y_eq : x.regs rYBase = finderYBase M n
  /-- `rDPBase = finderDPBase M n`. -/
  dp_eq : x.regs rDPBase = finderDPBase M n
  /-- `rRevBase = finderRevBase M n`. -/
  rev_eq : x.regs rRevBase = finderRevBase M n
  /-- `finderOutReg = finderOutBase M n`. -/
  out_eq : x.regs finderOutReg = finderOutBase M n

/-- Updating any scratch or loop register `r ≥ 9` preserves `FinderBaseRegs`. -/
theorem FinderBaseRegs.set_of_ge9 {M : CompDFA Bool} {n : ℕ} {x : Data 16}
    (h : FinderBaseRegs M n x) {r : Fin 16} (hr : 9 ≤ r.val) (v : ℕ) :
    FinderBaseRegs M n (x.set r v) := by
  have hne : ∀ q : Fin 16, q.val < 9 → q ≠ r := fun q hq he ↦ by rw [he] at hq; omega
  exact ⟨by simp [Data.set_regs, Function.update_of_ne (hne rZero (by decide)), h.zero_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rOne (by decide)), h.one_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rM (by decide)), h.m_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rL (by decide)), h.l_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rYBase (by decide)), h.y_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rDPBase (by decide)), h.dp_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne rRevBase (by decide)), h.rev_eq],
    by simp [Data.set_regs, Function.update_of_ne (hne finderOutReg (by decide)), h.out_eq]⟩

/-- Updating `rN` preserves `FinderBaseRegs`. -/
theorem FinderBaseRegs.set_rN {M : CompDFA Bool} {n : ℕ} {x : Data 16}
    (h : FinderBaseRegs M n x) (v : ℕ) : FinderBaseRegs M n (x.set rN v) :=
  ⟨by simp [Data.set_regs, Function.update_of_ne (by decide : rZero ≠ rN), h.zero_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rN), h.one_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rM ≠ rN), h.m_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rL ≠ rN), h.l_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rYBase ≠ rN), h.y_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rDPBase ≠ rN), h.dp_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : rRevBase ≠ rN), h.rev_eq],
   by simp [Data.set_regs, Function.update_of_ne (by decide : finderOutReg ≠ rN), h.out_eq]⟩

/-- Memory writes preserve `FinderBaseRegs`. -/
theorem FinderBaseRegs.write_pres {M : CompDFA Bool} {n : ℕ} {x : Data 16}
    (h : FinderBaseRegs M n x) (a v : ℕ) : FinderBaseRegs M n (x.write a v) :=
  ⟨h.zero_eq, h.one_eq, h.m_eq, h.l_eq, h.y_eq, h.dp_eq, h.rev_eq, h.out_eq⟩

/-- Static tables hold `finderTransTable M` at `2` and `finderAccTable M` at `2 + 6 * K`. -/
@[expose]
def FinderTablesHold (M : CompDFA Bool) (mem : ℕ → ℕ) : Prop :=
  (∀ (s : Fin (finderWidth M)) (yBit : Bool) (act : Fin 3),
    mem (2 + 6 * s.val + 3 * yBit.toNat + act.val) = finderStep M s yBit act) ∧
  (∀ s : Fin (finderWidth M), mem (2 + 6 * finderWidth M + s.val) = (finderAccept M s).toNat)

/-- Any write at or above `finderDynBase M` preserves `FinderTablesHold`. -/
theorem FinderTablesHold.update_of_ge {M : CompDFA Bool} {mem : ℕ → ℕ}
    (h : FinderTablesHold M mem) {addr v : ℕ} (hge : finderDynBase M ≤ addr) :
    FinderTablesHold M (Function.update mem addr v) :=
  ⟨fun s yb a ↦ by
     rw [Function.update_of_ne (by unfold finderDynBase at hge; cases yb <;> simp <;> omega)]
     exact h.1 s yb a,
   fun s ↦ by rw [Function.update_of_ne (by unfold finderDynBase at hge; omega)]; exact h.2 s⟩

/-- Frame transfer for `FinderTablesHold` across memories agreeing below `finderDynBase M`. -/
theorem FinderTablesHold.of_frame {M : CompDFA Bool} {mem1 mem2 : ℕ → ℕ}
    (h : FinderTablesHold M mem1) (hfr : ∀ a < finderDynBase M, mem2 a = mem1 a) :
    FinderTablesHold M mem2 :=
  ⟨fun s yb a ↦ by
     rw [hfr _ (by unfold finderDynBase; cases yb <;> simp <;> omega)]; exact h.1 s yb a,
   fun s ↦ by rw [hfr _ (by unfold finderDynBase; omega)]; exact h.2 s⟩

private theorem fibLen_le_two_n_add_two (n : ℕ) : fibLen n ≤ 2 * n + 2 := by
  have h1 := fibLen_le_two_log_add_two n
  have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

/-- Degree-2 word-size capacity bound implied by `Fits w (finderFitConst M * (n + 2))`. -/
theorem finderFit_quad {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) :
    Fits w (20 * (finderWidth M + 6) * (M.numStates + fibLen n + 4)) := by
  apply hw.of_le
  have hm := fibLen_le_two_n_add_two n
  have hq : M.numStates + fibLen n + 4 ≤ (M.numStates + 4) * (n + 2) := by nlinarith
  calc 20 * (finderWidth M + 6) * (M.numStates + fibLen n + 4)
    _ ≤ 20 * (finderWidth M + 6) * ((M.numStates + 4) * (n + 2)) := Nat.mul_le_mul_left _ hq
    _ = finderFitConst M * (n + 2) := by unfold finderFitConst; ring

/-- Linear-in-`n` capacity bound `Fits w (3 * n + 3)`. -/
theorem finderFit_3n {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) : Fits w (3 * n + 3) := by
  apply hw.of_le
  have h1 : 1 ≤ (finderWidth M + 6) * (M.numStates + 4) := by nlinarith [finderWidth_pos M]
  calc 3 * n + 3 ≤ 20 * (n + 2) := by omega
    _ ≤ 20 * ((finderWidth M + 6) * (M.numStates + 4)) * (n + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = finderFitConst M * (n + 2) := by unfold finderFitConst; ring

/-- End-of-output address fits in a `w`-bit word. -/
theorem finderFit_out {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) :
    Fits w (finderOutBase M n + finderL M n + 1) := by
  apply (finderFit_quad M n hw).of_le
  dsimp only [finderOutBase, finderRevBase, finderDPBase, finderYBase, finderL]
  unfold finderDynBase
  nlinarith [finderWidth_pos M]

/-- End-of-DP-table address fits in a `w`-bit word. -/
theorem finderFit_dp {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) :
    Fits w (finderDPBase M n + (finderL M n + 1) * finderWidth M) :=
  (finderFit_out M n hw).of_le (by dsimp only [finderOutBase, finderRevBase]; omega)

/-- End-of-reverse-buffer address fits in a `w`-bit word. -/
theorem finderFit_rev {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) :
    Fits w (finderRevBase M n + finderL M n + 1) :=
  (finderFit_out M n hw).of_le (by dsimp only [finderOutBase]; omega)

/-- Static acceptance-table address is bounded by the end of the DP table. -/
theorem finderAcc_add_le_dpEnd (M : CompDFA Bool) (n k : ℕ) (hk : k ≤ finderWidth M) :
    2 + 6 * finderWidth M + k ≤ finderDPBase M n + (finderL M n + 1) * finderWidth M := by
  dsimp only [finderDPBase, finderYBase, finderL]
  unfold finderDynBase
  omega

/-- Every DP table cell address lies strictly below `finderRevBase M n`. -/
theorem finderDP_add_lt_revBase (M : CompDFA Bool) (n t u : ℕ)
    (ht : t ≤ finderL M n) (hu : u < finderWidth M) :
    finderDPBase M n + t * finderWidth M + u < finderRevBase M n := by
  dsimp only [finderRevBase]
  nlinarith [finderWidth_pos M]

/-- Every reverse-buffer cell address lies strictly below `finderOutBase M n`. -/
theorem finderRev_add_lt_outBase (M : CompDFA Bool) (n j : ℕ) (hj : j < finderL M n) :
    finderRevBase M n + j < finderOutBase M n := by
  dsimp only [finderOutBase]
  omega

/-- Every reverse-buffer cell address is bounded by `finderOutBase M n + finderL M n + 1`. -/
theorem finderRev_add_le_outEnd (M : CompDFA Bool) (n j : ℕ) (hj : j < finderL M n) :
    finderRevBase M n + j ≤ finderOutBase M n + finderL M n + 1 := by
  have := finderRev_add_lt_outBase M n j hj
  omega

/-- Length of `finderYWord M n` equals `finderL M n`. -/
theorem finderYWord_length (M : CompDFA Bool) (n : ℕ) :
    (finderYWord M n).length = finderL M n := by
  simp [length_greedyBits]

private theorem fib_le_three_n (n k : ℕ) (hk : k < fibLen n) :
    Nat.fib (k + 2) ≤ n ∧ Nat.fib (k + 2) + Nat.fib (k + 3) ≤ 3 * n := by
  have h1 : Nat.fib (k + 2) ≤ n := fib_le_of_lt_fibLen hk
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hm : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
  omega

/-! ## Phase 0–2 execution proofs -/

private theorem writeListCode_exec {w : ℕ} (base : ℕ) (vals : List ℕ) (x : Data 16)
    (hfit_addr : Fits w (base + vals.length)) (hfit_vals : ∀ v ∈ vals, Fits w v) :
    ∃ y, ExecWithin w (writeListCode base vals) x y (3 * vals.length + 1) ∧
      (∀ i (hi : i < vals.length), y.mem (base + i) = vals[i]'hi) ∧
      (∀ a, ¬ (base ≤ a ∧ a < base + vals.length) → y.mem a = x.mem a) ∧
      (∀ r : Fin 16, r ≠ rT0 → r ≠ rT1 → y.regs r = x.regs r) := by
  induction vals generalizing base x with
  | nil =>
    refine WP.exists_execWithin ?_
    unfold writeListCode
    have h0 : Fits w 0 := hfit_addr.of_le (by omega)
    wram_exec [h0]
    refine ⟨fun i hi ↦ by simp at hi, fun a _ ↦ by wram_simp, fun r hr0 _ ↦ by
      simp [Data.set_regs, Function.update_of_ne hr0]⟩
  | cons v vs ih =>
    have hfb : Fits w base := hfit_addr.of_le (by simp)
    have hfv : Fits w v := hfit_vals v (by simp)
    let x₁ := ((x.set rT0 base).set rT1 v).write base v
    have h1 : ExecWithin w (ram[ rT0 ← #base; rT1 ← #v; *rT0 ← rT1 ] : Code .standard 16)
        x x₁ 3 := by wram_exec [hfb, hfv]
    obtain ⟨y, hy, hvals, hframe, hregs⟩ := ih (base + 1) x₁
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hfit_addr)
      (fun u hu ↦ hfit_vals u (by simp [hu]))
    refine ⟨y, (h1.seq hy).mono (by simp; omega), ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hframe base (by omega)]
        simp [x₁, Data.write_mem, Function.update_self]
      | succ j =>
        have hidx : base + (j + 1) = (base + 1) + j := by omega
        rw [hidx, hvals j (by simp at hi; omega)]; rfl
    · intro a ha
      rw [hframe a (by simp at ha; omega)]
      simp only [x₁, Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by simp at ha; omega)]
    · intro r hr0 hr1
      rw [hregs r hr0 hr1]
      simp [x₁, Data.write_regs, Data.set_regs,
        Function.update_of_ne hr0, Function.update_of_ne hr1]

/-- Execution proof for Phase 0 (`initTablesCode M`). -/
theorem initTablesCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) :
    ∃ y, ExecWithin w (initTablesCode M) (.init [n]) y (21 * finderWidth M + 4) ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = n ∧
      FinderTablesHold M y.mem ∧
      (∀ a, finderDynBase M ≤ a → y.mem a = 0) := by
  have hfq := finderFit_quad M n hw
  let tbl := finderTransTable M ++ finderAccTable M
  have htbl_len : tbl.length = 7 * finderWidth M := by
    simp [tbl, length_finderTransTable, length_finderAccTable]; omega
  have hfit_addr : Fits w (2 + tbl.length) := hfq.of_le (by
    rw [htbl_len]; nlinarith [finderWidth_pos M])
  have hfit_vals : ∀ v ∈ tbl, Fits w v := by
    intro v hv
    apply hfq.of_le
    simp only [tbl, List.mem_append] at hv
    rcases hv with h1 | h2
    · have hle := mem_finderTransTable_le M h1
      nlinarith [finderWidth_pos M]
    · have hle := mem_finderAccTable_le M h2
      nlinarith [finderWidth_pos M]
  obtain ⟨x1, hx1, hvals, hframe, _⟩ := writeListCode_exec 2 tbl (.init [n]) hfit_addr hfit_vals
  have hx1_1 : x1.mem 1 = n := by rw [hframe 1 (by omega)]; rfl
  have hf0 : Fits w 0 := hfq.of_le (by omega)
  have hf1 : Fits w 1 := hfq.of_le (by nlinarith [finderWidth_pos M])
  let x2 := ((x1.set rZero 0).set rOne 1).set rN n
  have hx2 : ExecWithin w (ram[ rZero ← #0; rOne ← #1; rN ← *rOne ] : Code .standard 16)
      x1 x2 3 := by wram_exec [hf0, hf1, hx1_1]
  refine ⟨x2, (hx1.seq hx2).mono (by rw [htbl_len]; omega),
    by simp +decide [x2], by simp +decide [x2], by simp +decide [x2], ?_, ?_⟩
  · constructor
    · intro s yBit act
      have hi : 6 * s.val + 3 * yBit.toNat + act.val < tbl.length := by
        rw [htbl_len]; cases yBit <;> simp <;> omega
      have haddr : 2 + 6 * s.val + 3 * yBit.toNat + act.val =
          2 + (6 * s.val + 3 * yBit.toNat + act.val) := by omega
      change x1.mem (2 + 6 * s.val + 3 * yBit.toNat + act.val) = _
      rw [haddr, hvals _ hi]
      have hlt : 6 * s.val + 3 * yBit.toNat + act.val < (finderTransTable M).length := by
        rw [length_finderTransTable]; cases yBit <;> simp <;> omega
      simp only [tbl, List.getElem_append_left hlt, getElem_finderTransTable]
    · intro s
      have hi : 6 * finderWidth M + s.val < tbl.length := by rw [htbl_len]; omega
      have haddr : 2 + 6 * finderWidth M + s.val = 2 + (6 * finderWidth M + s.val) := by omega
      change x1.mem (2 + 6 * finderWidth M + s.val) = _
      rw [haddr, hvals _ hi]
      have hge : (finderTransTable M).length ≤ 6 * finderWidth M + s.val := by
        rw [length_finderTransTable]; omega
      simp only [tbl, List.getElem_append_right hge, length_finderTransTable,
        Nat.add_sub_cancel_left, getElem_finderAccTable]
  · intro a ha
    change x1.mem a = 0
    rw [hframe a (by unfold finderDynBase at ha; rw [htbl_len]; omega)]
    have ha2 : 2 ≤ a := by unfold finderDynBase at ha; omega
    cases a with
    | zero => omega
    | succ a' => cases a' with | zero => omega | succ a'' => rfl

/-- Execution proof for Phase 1a (`fibGenCode M`). -/
theorem fibGenCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hn : x.regs rN = n)
    (htbl : FinderTablesHold M x.mem) (hzero : ∀ a, finderDynBase M ≤ a → x.mem a = 0) :
    ∃ y, ExecWithin w (fibGenCode M) x y (9 * fibLen n + 6) ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = n ∧ y.regs rM = fibLen n ∧
      FinderTablesHold M y.mem ∧
      (∀ j < fibLen n, y.mem (finderDynBase M + j) = Nat.fib (j + 2)) ∧
      (∀ a, finderDynBase M + fibLen n ≤ a → y.mem a = 0) := by
  have hfq := finderFit_quad M n hw
  have hf3n := finderFit_3n M n hw
  have hfn1 : Fits w (n + 1) := hf3n.of_le (by omega)
  have hf0 : Fits w 0 := hfq.of_le (by omega)
  have hf1 : Fits w 1 := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf2 : Fits w 2 := hfq.of_le (by nlinarith [finderWidth_pos M])
  let x0 := (((x.set rT2 (n + 1)).set rAct 1).set rLim 2).set rM 0
  have hx0 : ExecWithin w
      (ram[ rT2 ← rN + rOne; rAct ← #1; rLim ← #2; rM ← #0 ] : Code .standard 16) x x0 4 := by
    wram_exec [hn, ho, hfn1, hf0, hf1, hf2]
  let P (s : Data 16) : Prop :=
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rN = n ∧ s.regs rT2 = n + 1 ∧
    s.regs rM ≤ fibLen n ∧
    s.regs rAct = Nat.fib (s.regs rM + 2) ∧
    s.regs rLim = Nat.fib (s.regs rM + 3) ∧
    FinderTablesHold M s.mem ∧
    (∀ j < s.regs rM, s.mem (finderDynBase M + j) = Nat.fib (j + 2)) ∧
    (∀ a, finderDynBase M + s.regs rM ≤ a → s.mem a = 0)
  have hx0_P : P x0 := by
    refine ⟨by simp +decide [x0, hz], by simp +decide [x0, ho], by simp +decide [x0, hn],
      by simp +decide [x0], by simp +decide [x0], by simp +decide [x0, Nat.fib],
      by simp +decide [x0, Nat.fib], htbl, fun j hj ↦ by simp +decide [x0] at hj,
      fun a ha ↦ hzero a (by simp +decide [x0] at ha; omega)⟩
  have hstep : ∀ s, P s → (Cond.lt rAct rT2).Holds s →
      ∃ t, ExecWithin w (fibGenBody M) s t 7 ∧ P t ∧
        fibLen n - t.regs rM < fibLen n - s.regs rM := by
    intro s ⟨sz, so, sn, st2, sm_le, sact, slim, stbl, sfib, szero⟩ hcond
    set k := s.regs rM with hk
    have hlt_n : Nat.fib (k + 2) < n + 1 := by simpa only [Cond.holds_lt, sact, st2] using hcond
    have hk_lt : k < fibLen n := by
      by_contra hge
      have hkeq : k = fibLen n := by omega
      have := lt_fib_fibLen_add_two n; rw [← hkeq] at this; omega
    have hfd : Fits w (finderDynBase M) := hfq.of_le (by
      unfold finderDynBase; nlinarith [finderWidth_pos M])
    have hfaddr : Fits w (finderDynBase M + k) := hfq.of_le (by
      unfold finderDynBase; nlinarith [finderWidth_pos M])
    have ⟨_, hfsum_le⟩ := fib_le_three_n n k hk_lt
    have hfsum : Fits w (Nat.fib (k + 2) + Nat.fib (k + 3)) := hf3n.of_le (by omega)
    have hfk1 : Fits w (k + 1) := hfq.of_le (by nlinarith [finderWidth_pos M])
    refine WP.exists_execWithin ?_
    unfold fibGenBody
    wram_exec [hk.symm, so, sact, slim, hfd, hfaddr, hfsum, hfk1]
    refine ⟨⟨by wram_simp [sz], by wram_simp [so], by wram_simp [sn], by wram_simp [st2],
      by wram_simp [hk.symm]; omega, by wram_simp [hk.symm], ?_, ?_, ?_, ?_⟩,
      by wram_simp [hk.symm]; omega⟩
    · wram_simp
      have hfib4 : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
        rw [show k + 1 + 3 = (k + 2) + 2 by omega, Nat.fib_add_two]
      rw [hfib4, Nat.fib_add_two]
    · simp only [Data.set_mem, Data.write_mem]
      exact stbl.update_of_ge (by omega)
    · intro j hj
      wram_simp at hj
      by_cases hjk : j = k
      · subst hjk; wram_simp
      · wram_simp [hjk, sfib j (by omega)]
    · intro a ha
      wram_simp at ha
      have hne : a ≠ finderDynBase M + k := by omega
      wram_simp [hne, szero a (by omega)]
  obtain ⟨y, hy, ⟨yz, yo, yn, yt2, ym_le, yact, _, ytbl, yfib, yzero⟩, hstop⟩ :=
    ExecWithin.loop_invariant P (fun s ↦ fibLen n - s.regs rM) hstep hx0_P
  have ym_eq : y.regs rM = fibLen n := by
    have hge : n + 1 ≤ Nat.fib (y.regs rM + 2) := by
      simp only [Cond.holds_lt, yact, yt2] at hstop; omega
    by_contra hne
    have := fib_le_of_lt_fibLen (show y.regs rM < fibLen n by omega); omega
  have hx0_m : x0.regs rM = 0 := by simp +decide [x0]
  rw [hx0_m, Nat.sub_zero] at hy
  refine ⟨y, (hx0.seq hy).mono (by omega), yz, yo, yn, ym_eq, ytbl,
    by rwa [ym_eq] at yfib, by rwa [ym_eq] at yzero⟩

/-- Execution proof for Phase 1b (`greedyCode M`). -/
theorem greedyCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hn : x.regs rN = n)
    (hm : x.regs rM = fibLen n) (htbl : FinderTablesHold M x.mem)
    (hfib : ∀ j < fibLen n, x.mem (finderDynBase M + j) = Nat.fib (j + 2))
    (hzero : ∀ a, finderDynBase M + fibLen n ≤ a → x.mem a = 0) :
    ∃ y, ExecWithin w (greedyCode M) x y (17 * fibLen n + 13) ∧
      FinderBaseRegs M n y ∧ FinderTablesHold M y.mem ∧
      (∀ j < (finderYWord M n).length,
        y.mem (y.regs rYBase + j) = ((finderYWord M n).getD j false).toNat) ∧
      (∀ a, y.regs rDPBase ≤ a → y.mem a = 0) := by
  have hfit_out := finderFit_out M n hw
  have hf3n := finderFit_3n M n hw
  have hfit_u : Fits w (finderDynBase M + fibLen n + (M.numStates + fibLen n) +
      (M.numStates + fibLen n + 1) * finderWidth M + (M.numStates + fibLen n) +
      (M.numStates + fibLen n) + 1) := hfit_out
  have hfS : Fits w M.numStates := hfit_u.of_le (by omega)
  have hfK : Fits w (finderWidth M) := hfit_u.of_le (by nlinarith [finderWidth_pos M])
  have hfD : Fits w (finderDynBase M) := hfit_u.of_le (by omega)
  have hfL : Fits w (fibLen n + M.numStates) := hfit_u.of_le (by omega)
  have hfL1 : Fits w (fibLen n + M.numStates + 1) := hfit_u.of_le (by omega)
  have hfY : Fits w (finderDynBase M + fibLen n) := hfit_u.of_le (by omega)
  have hfDP : Fits w (finderDynBase M + fibLen n + (fibLen n + M.numStates)) :=
    hfit_u.of_le (by omega)
  have hfMul : Fits w ((fibLen n + M.numStates + 1) * finderWidth M) :=
    hfit_u.of_le (by nlinarith [finderWidth_pos M])
  have hfRev : Fits w (finderDynBase M + fibLen n + (fibLen n + M.numStates) +
      (fibLen n + M.numStates + 1) * finderWidth M) :=
    hfit_u.of_le (by nlinarith [finderWidth_pos M])
  have hfOut : Fits w (finderDynBase M + fibLen n + (fibLen n + M.numStates) +
      (fibLen n + M.numStates + 1) * finderWidth M + (fibLen n + M.numStates)) :=
    hfit_u.of_le (by nlinarith [finderWidth_pos M])
  have hf0 : Fits w 0 := hfit_u.of_le (by omega)
  obtain ⟨x0, hx0, hx0_regs, hx0_idx, hx0_n, hx0_mem⟩ :
      ∃ x0, ExecWithin w (setupBasesCode M) x x0 11 ∧
        FinderBaseRegs M n x0 ∧ x0.regs rIdx = 0 ∧ x0.regs rN = n ∧ x0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold setupBasesCode
    wram_exec [hm, ho, hfS, hfL, hfD, hfY, hfDP, hfL1, hfK, hfMul, hfRev, hfOut, hf0]
    refine ⟨⟨by wram_simp [hz], by wram_simp [ho], by wram_simp [hm],
      by dsimp only [finderL]; wram_simp; omega,
      by dsimp only [finderYBase]; wram_simp,
      by dsimp only [finderDPBase, finderYBase, finderL]; wram_simp; omega,
      by dsimp only [finderRevBase, finderDPBase, finderYBase, finderL]; wram_simp; ring,
      by dsimp only [finderOutBase, finderRevBase, finderDPBase, finderYBase, finderL]
         wram_simp; ring⟩,
      by wram_simp, by wram_simp [hn], by wram_simp⟩
  let P (i : ℕ) (s : Data 16) : Prop :=
    FinderBaseRegs M n s ∧ s.regs rN = greedyRem n i ∧ FinderTablesHold M s.mem ∧
    (∀ j < fibLen n, s.mem (finderDynBase M + j) = Nat.fib (j + 2)) ∧
    (∀ j < M.numStates, s.mem (finderYBase M n + j) = 0) ∧
    (∀ j < i, s.mem (finderYBase M n + M.numStates + j) = ((greedyBits n).getD j false).toNat) ∧
    (∀ a, finderDPBase M n ≤ a → s.mem a = 0)
  have hx0_P : P 0 x0 := by
    refine ⟨hx0_regs, by rw [hx0_n]; rfl, hx0_mem ▸ htbl, hx0_mem ▸ hfib,
      fun j _ ↦ hx0_mem ▸ hzero (finderYBase M n + j) (by dsimp only [finderYBase]; omega),
      fun j hj ↦ by omega,
      fun a ha ↦
        hx0_mem ▸ hzero a (by dsimp only [finderDPBase, finderYBase, finderL] at ha; omega)⟩
  have hbody : ∀ s, P (s.regs rIdx) s → s.regs rIdx < fibLen n →
      ∃ z, ExecWithin w (greedyBody M) s z 15 ∧ P (s.regs rIdx + 1) z ∧
        z.regs rIdx = s.regs rIdx + 1 := by
    intro s ⟨sbr, srem, stbl, sfib, sy0, syg, szero⟩ hilt
    set i := s.regs rIdx with hi
    have hj_lt : fibLen n - 1 - i < fibLen n := by omega
    have hf_m1 : Fits w (fibLen n - 1) := hfit_u.of_le (by omega)
    have hf_j : Fits w (fibLen n - 1 - i) := hfit_u.of_le (by omega)
    have hf_fa : Fits w (finderDynBase M + (fibLen n - 1 - i)) := hfit_u.of_le (by omega)
    have hread_f : s.mem (finderDynBase M + (fibLen n - 1 - i)) =
        Nat.fib (fibLen n - 1 - i + 2) := sfib (fibLen n - 1 - i) hj_lt
    have hf_sub : Fits w (greedyRem n i - Nat.fib (fibLen n - 1 - i + 2)) :=
      hf3n.of_le (by have := greedyRem_le n i; omega)
    have hf1 : Fits w 1 := hfit_u.of_le (by omega)
    have hf_yS : Fits w (finderYBase M n + M.numStates) :=
      hfit_u.of_le (by dsimp only [finderYBase]; omega)
    have hf_ySi : Fits w (finderYBase M n + M.numStates + i) :=
      hfit_u.of_le (by dsimp only [finderYBase]; omega)
    have hf_i1 : Fits w (i + 1) := hfit_u.of_le (by omega)
    have hbit : ((greedyBits n).getD i false) =
        decide (Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_greedyBits]; exact hilt)]
      exact greedyBits_getElem_eq n i hilt
    refine WP.exists_execWithin ?_
    unfold greedyBody
    wram_exec [hi.symm, sbr.m_eq, sbr.one_eq, sbr.y_eq, srem, hf_m1, hf_j, hfD, hf_fa, hread_f,
      hf0, hf1, hf_sub, hfS, hf_yS, hf_ySi, hf_i1]
    · refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.write_pres |
          apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [srem, greedyRem, hc],
        by simp only [Data.set_mem, Data.write_mem]
           exact stbl.update_of_ge (by dsimp only [finderYBase]; omega),
        ?_, ?_, ?_, ?_⟩, by wram_simp [hi.symm]⟩
      · intro j hj
        have hne : finderDynBase M + j ≠ finderYBase M n + M.numStates + i := by
          dsimp only [finderYBase]; omega
        wram_simp [hne, sfib j hj]
      · intro j hj
        have hne : finderYBase M n + j ≠ finderYBase M n + M.numStates + i := by omega
        wram_simp [hne, sy0 j hj]
      · intro j hj
        by_cases hji : j = i
        · subst hji
          wram_simp [hbit, show ¬ (Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i) by omega]; rfl
        · have hne : finderYBase M n + M.numStates + j ≠ finderYBase M n + M.numStates + i := by
            omega
          wram_simp [hne, syg j (by omega)]
      · intro a ha
        have hne : a ≠ finderYBase M n + M.numStates + i := by
          dsimp only [finderDPBase, finderYBase, finderL] at ha ⊢; omega
        wram_simp [hne, szero a ha]
    · refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.write_pres |
          apply FinderBaseRegs.set_rN | apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [greedyRem, show ¬ (greedyRem n i < Nat.fib (fibLen n - 1 - i + 2)) by omega],
        by simp only [Data.set_mem, Data.write_mem]
           exact stbl.update_of_ge (by dsimp only [finderYBase]; omega),
        ?_, ?_, ?_, ?_⟩, by wram_simp [hi.symm]⟩
      · intro j hj
        have hne : finderDynBase M + j ≠ finderYBase M n + M.numStates + i := by
          dsimp only [finderYBase]; omega
        wram_simp [hne, sfib j hj]
      · intro j hj
        have hne : finderYBase M n + j ≠ finderYBase M n + M.numStates + i := by omega
        wram_simp [hne, sy0 j hj]
      · intro j hj
        by_cases hji : j = i
        · subst hji
          wram_simp [hbit, show Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i by omega]; rfl
        · have hne : finderYBase M n + M.numStates + j ≠ finderYBase M n + M.numStates + i := by
            omega
          wram_simp [hne, syg j (by omega)]
      · intro a ha
        have hne : a ≠ finderYBase M n + M.numStates + i := by
          dsimp only [finderDPBase, finderYBase, finderL] at ha ⊢; omega
        wram_simp [hne, szero a ha]
  obtain ⟨y, hloop, ⟨ybr, _, ytbl, _, yy0, yyg, yzero⟩, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rM) P (fun _ hs ↦ hs.1.m_eq) hbody
      (by rw [hx0_idx]; omega) (by rw [hx0_idx]; exact hx0_P)
  rw [hx0_idx, Nat.sub_zero] at hloop
  refine ⟨y, (hx0.seq hloop).mono (by omega), ybr, ytbl, ?_, by rw [ybr.dp_eq]; exact yzero⟩
  intro j hj
  rw [ybr.y_eq]
  simp only [List.length_append, List.length_replicate, length_greedyBits] at hj
  by_cases hjS : j < M.numStates
  · rw [yy0 j hjS, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [length_greedyBits]; omega),
      List.getElem_append_left (by simp only [List.length_replicate]; exact hjS)]
    simp
  · have hjg : j - M.numStates < fibLen n := by omega
    rw [show finderYBase M n + j = finderYBase M n + M.numStates + (j - M.numStates) by omega,
      yyg (j - M.numStates) hjg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_greedyBits]; exact hjg),
      List.getElem?_eq_getElem (by simp [length_greedyBits]; omega),
      List.getElem_append_right (by simp; omega)]
    simp

private theorem dpEdgeRead_exec {w : ℕ} (M : CompDFA Bool) (n t : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2)))
    (s : Fin (finderWidth M)) (yBit : Bool) (a : Fin 3) (x : Data 16)
    (hbr : FinderBaseRegs M n x) (hlim : x.regs rLim = finderWidth M) (hidx : x.regs rIdx = t)
    (hs : x.regs rS = s.val) (hyb : x.regs rT2 = yBit.toNat) (htbl : FinderTablesHold M x.mem) :
    ∃ z, ExecWithin w (dpEdgeRead a) x z 8 ∧
      FinderBaseRegs M n z ∧ z.regs rLim = finderWidth M ∧ z.regs rIdx = t ∧ z.regs rS = s.val ∧
      z.regs rT2 = yBit.toNat ∧ z.regs rT0 = finderStep M s yBit a ∧ z.mem = x.mem := by
  have hfq := finderFit_quad M n hw
  have hs_lt := s.isLt
  have ha_lt := a.isLt
  have hyb_le : yBit.toNat ≤ 1 := by cases yBit <;> decide
  have hf6 : Fits w 6 := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf3 : Fits w 3 := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf6s : Fits w (6 * s.val) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf3y : Fits w (3 * yBit.toNat) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf6s3y : Fits w (6 * s.val + 3 * yBit.toNat) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf2a : Fits w (2 + a.val) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_taddr : Fits w (6 * s.val + 3 * yBit.toNat + (2 + a.val)) :=
    hfq.of_le (by nlinarith [finderWidth_pos M])
  have hread_tr : x.mem (6 * s.val + 3 * yBit.toNat + (2 + a.val)) = finderStep M s yBit a := by
    rw [show 6 * s.val + 3 * yBit.toNat + (2 + a.val) =
      2 + 6 * s.val + 3 * yBit.toNat + a.val by omega]
    exact htbl.1 s yBit a
  refine WP.exists_execWithin ?_
  unfold dpEdgeRead
  wram_exec [hs, hyb, hf6, hf6s, hf3, hf3y, hf6s3y, hf2a, hf_taddr, hread_tr]
  exact ⟨by repeat first | exact hbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
    by wram_simp [hlim], by wram_simp [hidx], by wram_simp [hs], by wram_simp [hyb],
    by wram_simp, rfl⟩

private theorem dpEdgeWrite_exec {w : ℕ} (M : CompDFA Bool) (n t : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2)))
    (s : Fin (finderWidth M)) (yBit : Bool) (a : Fin 3) (next : ℕ → ℕ) (x : Data 16)
    (ht : t < finderL M n) (hbr : FinderBaseRegs M n x) (hlim : x.regs rLim = finderWidth M)
    (hidx : x.regs rIdx = t) (hs : x.regs rS = s.val) (hyb : x.regs rT2 = yBit.toNat)
    (ht0 : x.regs rT0 = finderStep M s yBit a)
    (hprev : 0 < dpLayer M (finderYWord M n) t s.val)
    (hnext : ∀ u < finderWidth M, x.mem (finderDPBase M n + (t + 1) * finderWidth M + u) = next u) :
    ∃ z, ExecWithin w (dpEdgeWrite a) x z 12 ∧
      FinderBaseRegs M n z ∧ z.regs rLim = finderWidth M ∧ z.regs rIdx = t ∧ z.regs rS = s.val ∧
      z.regs rT2 = yBit.toNat ∧
      (∀ u < finderWidth M,
        z.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
          dpApplyEdge M yBit (dpLayer M (finderYWord M n) t) s a next u) ∧
      (∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
          addr < finderDPBase M n + (t + 2) * finderWidth M) → z.mem addr = x.mem addr) := by
  have hfq := finderFit_quad M n hw
  have hfit_out := finderFit_out M n hw
  have hs_lt := s.isLt
  have ha_lt := a.isLt
  have hfit_dp : Fits w (finderDPBase M n + (finderL M n + 1) * finderWidth M) :=
    hfit_out.of_le (by dsimp only [finderOutBase, finderRevBase]; omega)
  have hf0 : Fits w 0 := hfq.of_le (by omega)
  have hf3 : Fits w 3 := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_t1 : Fits w (t + 1) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_t1K : Fits w ((t + 1) * finderWidth M) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_row : Fits w ((t + 1) * finderWidth M + finderDPBase M n) :=
    hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_3s : Fits w (3 * s.val) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_1a : Fits w (1 + a.val) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_code : Fits w (3 * s.val + (1 + a.val)) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_dst : Fits w ((t + 1) * finderWidth M + finderDPBase M n + finderStep M s yBit a) :=
    hfit_dp.of_le (by
      have := finderStep_le M s yBit a; have : t + 1 ≤ finderL M n := by omega
      nlinarith [finderWidth_pos M])
  refine WP.exists_execWithin ?_
  unfold dpEdgeWrite
  wram_exec [ht0, hlim, hidx, hbr.one_eq, hbr.dp_eq, hs,
    hf_t1, hf_t1K, hf_row, hf_dst, hf3, hf_3s, hf_1a, hf_code, hf0]
  · refine ⟨by repeat first | exact hbr | apply FinderBaseRegs.write_pres |
        apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [hlim], by wram_simp [hidx], by wram_simp [hs], by wram_simp [hyb], ?_, ?_⟩
    · intro u hu
      rw [dpApplyEdge_of_pos_lt M yBit (dpLayer M (finderYWord M n) t) next s a hprev hc]
      simp only [Data.write_mem, Data.set_mem]
      by_cases hsu : u = finderStep M s yBit a
      · subst hsu
        rw [show finderDPBase M n + (t + 1) * finderWidth M + finderStep M s yBit a =
          (t + 1) * finderWidth M + finderDPBase M n + finderStep M s yBit a by omega,
          Function.update_self, Function.update_self]
        omega
      · rw [Function.update_of_ne hsu,
          Function.update_of_ne (by omega :
            finderDPBase M n + (t + 1) * finderWidth M + u ≠
              (t + 1) * finderWidth M + finderDPBase M n + finderStep M s yBit a)]
        exact hnext u hu
    · intro addr ha
      have hne : addr ≠ (t + 1) * finderWidth M + finderDPBase M n + finderStep M s yBit a := by
        have h2 : finderDPBase M n + (t + 2) * finderWidth M =
            finderDPBase M n + (t + 1) * finderWidth M + finderWidth M := by ring
        omega
      simp only [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
  · refine ⟨by repeat first | exact hbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [hlim], by wram_simp [hidx], by wram_simp [hs], by wram_simp [hyb], ?_, ?_⟩
    · intro u hu
      rw [dpApplyEdge_of_not_lt M yBit (dpLayer M (finderYWord M n) t) next s a (by omega)]
      simp only [Data.set_mem]
      exact hnext u hu
    · intro addr _; simp only [Data.set_mem]

private theorem dpEdgeCode_exec {w : ℕ} (M : CompDFA Bool) (n t : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2)))
    (s : Fin (finderWidth M)) (yBit : Bool) (a : Fin 3) (next : ℕ → ℕ) (x : Data 16)
    (ht : t < finderL M n) (hbr : FinderBaseRegs M n x) (hlim : x.regs rLim = finderWidth M)
    (hidx : x.regs rIdx = t) (hs : x.regs rS = s.val) (hyb : x.regs rT2 = yBit.toNat)
    (htbl : FinderTablesHold M x.mem) (hprev : 0 < dpLayer M (finderYWord M n) t s.val)
    (hnext : ∀ u < finderWidth M, x.mem (finderDPBase M n + (t + 1) * finderWidth M + u) = next u) :
    ∃ z, ExecWithin w (dpEdgeCode a) x z 20 ∧
      FinderBaseRegs M n z ∧ z.regs rLim = finderWidth M ∧ z.regs rIdx = t ∧ z.regs rS = s.val ∧
      z.regs rT2 = yBit.toNat ∧
      (∀ u < finderWidth M,
        z.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
          dpApplyEdge M yBit (dpLayer M (finderYWord M n) t) s a next u) ∧
      (∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
          addr < finderDPBase M n + (t + 2) * finderWidth M) → z.mem addr = x.mem addr) := by
  obtain ⟨z1, hz1, z1br, z1lim, z1idx, z1s, z1t2, z1t0, z1mem⟩ :=
    dpEdgeRead_exec M n t hw s yBit a x hbr hlim hidx hs hyb htbl
  obtain ⟨z2, hz2, z2br, z2lim, z2idx, z2s, z2t2, z2next, z2fr⟩ :=
    dpEdgeWrite_exec M n t hw s yBit a next z1 ht z1br z1lim z1idx z1s z1t2 z1t0 hprev
      (z1mem ▸ hnext)
  exact ⟨z2, hz1.seq hz2, z2br, z2lim, z2idx, z2s, z2t2, z2next,
    fun addr ha ↦ (z2fr addr ha).trans (congrFun z1mem addr)⟩

private theorem dpStateBody_exec {w : ℕ} (M : CompDFA Bool) (n t : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (zmem : ℕ → ℕ) (q : Data 16)
    (ht : t < finderL M n) (hs_lt : q.regs rS < finderWidth M)
    (hbr : FinderBaseRegs M n q) (hlim : q.regs rLim = finderWidth M) (hidx : q.regs rIdx = t)
    (ht2 : q.regs rT2 = ((finderYWord M n).getD t false).toNat)
    (hztbl : FinderTablesHold M zmem)
    (hzdp : ∀ u < finderWidth M,
      zmem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u)
    (hnext : ∀ u < finderWidth M,
      q.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
        dpStepPrefix M ((finderYWord M n).getD t false)
          (dpLayer M (finderYWord M n) t) (q.regs rS) u)
    (hframe : ∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
        addr < finderDPBase M n + (t + 2) * finderWidth M) → q.mem addr = zmem addr) :
    ∃ q', ExecWithin w dpStateBody q q' 72 ∧
      FinderBaseRegs M n q' ∧ q'.regs rLim = finderWidth M ∧ q'.regs rIdx = t ∧
      q'.regs rT2 = ((finderYWord M n).getD t false).toNat ∧
      (∀ u < finderWidth M,
        q'.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
          dpStepPrefix M ((finderYWord M n).getD t false)
            (dpLayer M (finderYWord M n) t) (q.regs rS + 1) u) ∧
      (∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
          addr < finderDPBase M n + (t + 2) * finderWidth M) → q'.mem addr = zmem addr) ∧
      q'.regs rS = q.regs rS + 1 := by
  set sv := q.regs rS with hsv
  let sfin : Fin (finderWidth M) := ⟨sv, hs_lt⟩
  have hfit_out := finderFit_out M n hw
  have hfit_rev : Fits w (finderRevBase M n + finderL M n + 1) :=
    hfit_out.of_le (by dsimp only [finderOutBase]; omega)
  have hfit_rev_u : Fits w (finderDPBase M n + (finderL M n + 1) * finderWidth M) :=
    hfit_rev.of_le (by dsimp only [finderOutBase, finderRevBase]; omega)
  have hf0 : Fits w 0 := hfit_rev.of_le (by omega)
  have hf_tK : Fits w (t * finderWidth M) := hfit_rev_u.of_le (by nlinarith [finderWidth_pos M])
  have hf_row : Fits w (t * finderWidth M + finderDPBase M n) :=
    hfit_rev_u.of_le (by nlinarith [finderWidth_pos M])
  have hf_cell : Fits w (t * finderWidth M + finderDPBase M n + sv) :=
    hfit_rev_u.of_le (by nlinarith [finderWidth_pos M])
  have hread_prev : q.mem (t * finderWidth M + finderDPBase M n + sv) =
      dpLayer M (finderYWord M n) t sv := by
    have haddr : t * finderWidth M + finderDPBase M n + sv =
        finderDPBase M n + t * finderWidth M + sv := by omega
    have hlt_row : finderDPBase M n + t * finderWidth M + sv <
        finderDPBase M n + (t + 1) * finderWidth M := by nlinarith [finderWidth_pos M]
    rw [haddr, hframe _ (by omega)]
    exact hzdp sv hs_lt
  have hqtbl : FinderTablesHold M q.mem := hztbl.of_frame (fun a ha ↦ hframe a (by
    dsimp only [finderDPBase, finderYBase, finderL]; omega))
  obtain ⟨q1, hq1, q1br, q1lim, q1idx, q1s, q1t2, q1t0, q1mem⟩ :
      ∃ q1, ExecWithin w (ram[
        rT0 ← rIdx * rLim; rT0 ← rT0 + rDPBase; rT0 ← rT0 + rS; rT0 ← *rT0 ] :
        Code .standard 16) q q1 4 ∧
        FinderBaseRegs M n q1 ∧ q1.regs rLim = finderWidth M ∧ q1.regs rIdx = t ∧ q1.regs rS = sv ∧
        q1.regs rT2 = ((finderYWord M n).getD t false).toNat ∧
        q1.regs rT0 = dpLayer M (finderYWord M n) t sv ∧ q1.mem = q.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hsv.symm, hidx, hlim, hbr.dp_eq, hf_tK, hf_row, hf_cell, hread_prev]
    exact ⟨by repeat first | exact hbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [hlim], by wram_simp [hidx], by wram_simp [hsv.symm], by wram_simp [ht2],
      by wram_simp, rfl⟩
  have hbranch : ∃ q2, ExecWithin w (.branch (.lt rZero rT0) dpThreeEdges (ram[ rT0 ← #0 ]))
        q1 q2 67 ∧
      FinderBaseRegs M n q2 ∧ q2.regs rLim = finderWidth M ∧ q2.regs rIdx = t ∧ q2.regs rS = sv ∧
      q2.regs rT2 = ((finderYWord M n).getD t false).toNat ∧
      (∀ u < finderWidth M, q2.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
        dpStepPrefix M ((finderYWord M n).getD t false)
          (dpLayer M (finderYWord M n) t) (sv + 1) u) ∧
      (∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
          addr < finderDPBase M n + (t + 2) * finderWidth M) → q2.mem addr = zmem addr) := by
    by_cases hpos : 0 < dpLayer M (finderYWord M n) t sv
    · have hc : (Cond.lt rZero rT0).Holds q1 := by
        simp only [Cond.holds_lt, q1br.zero_eq, q1t0]; exact hpos
      let f0 := dpStepPrefix M ((finderYWord M n).getD t false) (dpLayer M (finderYWord M n) t) sv
      let f1 := dpApplyEdge M ((finderYWord M n).getD t false)
        (dpLayer M (finderYWord M n) t) sfin ⟨0, by omega⟩ f0
      let f2 := dpApplyEdge M ((finderYWord M n).getD t false)
        (dpLayer M (finderYWord M n) t) sfin ⟨1, by omega⟩ f1
      obtain ⟨e1, he1, e1br, e1lim, e1idx, e1s, e1t2, e1next, e1fr⟩ :=
        dpEdgeCode_exec M n t hw sfin ((finderYWord M n).getD t false) ⟨0, by omega⟩ f0 q1 ht
          q1br q1lim q1idx q1s q1t2 (q1mem ▸ hqtbl) hpos (q1mem ▸ hnext)
      have he1_tbl : FinderTablesHold M e1.mem := hqtbl.of_frame (fun a ha ↦ by
        rw [e1fr a (by dsimp only [finderDPBase, finderYBase, finderL]; omega), q1mem])
      obtain ⟨e2, he2, e2br, e2lim, e2idx, e2s, e2t2, e2next, e2fr⟩ :=
        dpEdgeCode_exec M n t hw sfin ((finderYWord M n).getD t false) ⟨1, by omega⟩ f1 e1 ht
          e1br e1lim e1idx e1s e1t2 he1_tbl hpos e1next
      have he2_tbl : FinderTablesHold M e2.mem := he1_tbl.of_frame (fun a ha ↦
        e2fr a (by dsimp only [finderDPBase, finderYBase, finderL]; omega))
      obtain ⟨e3, he3, e3br, e3lim, e3idx, e3s, e3t2, e3next, e3fr⟩ :=
        dpEdgeCode_exec M n t hw sfin ((finderYWord M n).getD t false) ⟨2, by omega⟩ f2 e2 ht
          e2br e2lim e2idx e2s e2t2 he2_tbl hpos e2next
      refine ⟨e3, (ExecWithin.branch_pos hc (he1.seq (he2.seq he3))).mono (by omega),
        e3br, e3lim, e3idx, e3s, e3t2, ?_, ?_⟩
      · intro u hu
        rw [e3next u hu, dpStepPrefix_succ_eq M ((finderYWord M n).getD t false)
          (dpLayer M (finderYWord M n) t) hs_lt]
      · intro addr ha
        rw [e3fr addr ha, e2fr addr ha, e1fr addr ha, q1mem, hframe addr ha]
    · have hc : ¬ (Cond.lt rZero rT0).Holds q1 := by
        simp only [Cond.holds_lt, q1br.zero_eq, q1t0]; exact hpos
      let q2 := q1.set rT0 0
      have hneg : ExecWithin w (ram[ rT0 ← #0 ] : Code .standard 16) q1 q2 1 := by wram_exec [hf0]
      refine ⟨q2, (ExecWithin.branch_neg hc hneg).mono (by omega),
        q1br.set_of_ge9 (by decide) 0,
        by simp +decide [q2, q1lim], by simp +decide [q2, q1idx], by simp +decide [q2, q1s],
        by simp +decide [q2, q1t2], ?_, ?_⟩
      · intro u hu
        change q1.mem (finderDPBase M n + (t + 1) * finderWidth M + u) = _
        rw [q1mem, hnext u hu, dpStepPrefix_succ_of_not_pos M ((finderYWord M n).getD t false)
          (dpLayer M (finderYWord M n) t) hs_lt hpos]
      · intro addr ha
        change q1.mem addr = zmem addr
        rw [q1mem, hframe addr ha]
  obtain ⟨q2, hq2, q2br, q2lim, q2idx, q2s, q2t2, q2next, q2fr⟩ := hbranch
  have hf_s1 : Fits w (sv + 1) := hfit_rev_u.of_le (by nlinarith [finderWidth_pos M])
  let q3 := q2.set rS (sv + 1)
  have hinc : ExecWithin w (ram[ rS ← rS + rOne ] : Code .standard 16) q2 q3 1 := by
    wram_exec [q2s, q2br.one_eq, hf_s1]
  exact ⟨q3, (hq1.seq (hq2.seq hinc)).mono (by omega), q2br.set_of_ge9 (by decide) _,
    by simp +decide [q3, q2lim], by simp +decide [q3, q2idx],
    by simp +decide [q3, q2t2], q2next, q2fr, by simp +decide [q3]⟩

/-- Execution proof for Phase 2 (`dpRunCode M`). -/
theorem dpRunCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16)
    (hbr : FinderBaseRegs M n x) (htbl : FinderTablesHold M x.mem)
    (hy : ∀ j < (finderYWord M n).length,
      x.mem (x.regs rYBase + j) = ((finderYWord M n).getD j false).toNat)
    (hzero : ∀ a, x.regs rDPBase ≤ a → x.mem a = 0) :
    ∃ y, ExecWithin w (dpRunCode M) x y
        ((finderYWord M n).length * (finderWidth M * 80 + 12) + 8) ∧
      FinderBaseRegs M n y ∧ y.regs rLim = finderWidth M ∧ FinderTablesHold M y.mem ∧
      (∀ t ≤ (finderYWord M n).length, ∀ u < finderWidth M,
        y.mem (y.regs rDPBase + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) ∧
      (∀ a, y.regs rRevBase ≤ a → y.mem a = 0) := by
  have hyw_len : (finderYWord M n).length = finderL M n := by simp [length_greedyBits]
  have hfit_out := finderFit_out M n hw
  have hfit_dp : Fits w (finderDPBase M n + (finderL M n + 1) * finderWidth M) :=
    hfit_out.of_le (by dsimp only [finderOutBase, finderRevBase]; omega)
  have hf_st : Fits w (finderStart M).val :=
    hfit_dp.of_le (by have := (finderStart M).isLt; nlinarith [finderWidth_pos M])
  have hf_dpst : Fits w (finderDPBase M n + (finderStart M).val) :=
    hfit_dp.of_le (by have := (finderStart M).isLt; nlinarith [finderWidth_pos M])
  have hfK : Fits w (finderWidth M) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf0 : Fits w 0 := hfit_dp.of_le (by omega)
  obtain ⟨x0, hx0, hx0_br, hx0_lim, hx0_idx, hx0_mem⟩ :
      ∃ x0, ExecWithin w (ram[
        rT0 ← #(finderStart M).val; rT0 ← rDPBase + rT0; *rT0 ← rOne;
        rLim ← #(finderWidth M); rIdx ← #0 ] : Code .standard 16) x x0 5 ∧
        FinderBaseRegs M n x0 ∧ x0.regs rLim = finderWidth M ∧ x0.regs rIdx = 0 ∧
        x0.mem = Function.update x.mem (finderDPBase M n + (finderStart M).val) 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hbr.dp_eq, hbr.one_eq, hf_st, hf_dpst, hfK, hf0]
    exact ⟨by repeat first | exact hbr | apply FinderBaseRegs.write_pres |
        apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp, by wram_simp, rfl⟩
  let Pout (t : ℕ) (z : Data 16) : Prop :=
    FinderBaseRegs M n z ∧ z.regs rLim = finderWidth M ∧ FinderTablesHold M z.mem ∧
    (∀ j < finderL M n, z.mem (finderYBase M n + j) = ((finderYWord M n).getD j false).toNat) ∧
    (∀ τ ≤ t, ∀ u < finderWidth M,
      z.mem (finderDPBase M n + τ * finderWidth M + u) = dpLayer M (finderYWord M n) τ u) ∧
    (∀ a, finderDPBase M n + (t + 1) * finderWidth M ≤ a → z.mem a = 0)
  have hx0_P : Pout 0 x0 := by
    refine ⟨hx0_br, hx0_lim,
      hx0_mem ▸ htbl.update_of_ge (by dsimp only [finderDPBase, finderYBase, finderL]; omega),
      ?_, ?_, ?_⟩
    · intro j hj
      rw [hx0_mem, Function.update_of_ne (by dsimp only [finderDPBase]; omega)]
      have := hy j (by rw [hyw_len]; exact hj); rwa [hbr.y_eq] at this
    · intro τ hτ u hu
      have hτ0 : τ = 0 := by omega
      subst hτ0
      rw [hx0_mem, dpLayer_zero]; simp only [Nat.zero_mul, Nat.add_zero]
      by_cases hus : u = (finderStart M).val
      · subst hus; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hus]
        exact hzero _ (by rw [hbr.dp_eq]; omega)
    · intro a ha
      rw [hx0_mem, Function.update_of_ne (by have := (finderStart M).isLt; omega)]
      exact hzero a (by rw [hbr.dp_eq]; omega)
  have houter : ∀ z, Pout (z.regs rIdx) z → z.regs rIdx < finderL M n →
      ∃ z', ExecWithin w dpLayerBody z z' (finderWidth M * 80 + 10) ∧
        Pout (z.regs rIdx + 1) z' ∧ z'.regs rIdx = z.regs rIdx + 1 := by
    intro z ⟨zbr, zlim, ztbl, zy, zdp, zzero⟩ ht
    set t := z.regs rIdx with ht_eq
    have hf_yt : Fits w (finderYBase M n + t) := hfit_dp.of_le (by dsimp only [finderDPBase]; omega)
    have hread_y : z.mem (finderYBase M n + t) = ((finderYWord M n).getD t false).toNat := zy t ht
    obtain ⟨z0, hz0, z0br, z0lim, z0idx, z0s, z0t2, z0mem⟩ :
        ∃ z0, ExecWithin w
          (ram[ rT0 ← rYBase + rIdx; rT2 ← *rT0; rS ← #0 ] : Code .standard 16) z z0 3 ∧
          FinderBaseRegs M n z0 ∧ z0.regs rLim = finderWidth M ∧ z0.regs rIdx = t ∧
          z0.regs rS = 0 ∧ z0.regs rT2 = ((finderYWord M n).getD t false).toNat ∧
          z0.mem = z.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [ht_eq.symm, zbr.y_eq, hf_yt, hread_y, hf0]
      exact ⟨by repeat first | exact zbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [zlim], by wram_simp [ht_eq.symm], by wram_simp, by wram_simp, rfl⟩
    let Pin (k : ℕ) (q : Data 16) : Prop :=
      FinderBaseRegs M n q ∧ q.regs rLim = finderWidth M ∧ q.regs rIdx = t ∧
      q.regs rT2 = ((finderYWord M n).getD t false).toNat ∧
      (∀ u < finderWidth M, q.mem (finderDPBase M n + (t + 1) * finderWidth M + u) =
        dpStepPrefix M ((finderYWord M n).getD t false) (dpLayer M (finderYWord M n) t) k u) ∧
      (∀ addr, ¬ (finderDPBase M n + (t + 1) * finderWidth M ≤ addr ∧
          addr < finderDPBase M n + (t + 2) * finderWidth M) → q.mem addr = z.mem addr)
    have hz0_P : Pin 0 z0 := ⟨z0br, z0lim, z0idx, z0t2,
      fun u _ ↦ by rw [z0mem, zzero _ (by omega)]; rfl, fun _ _ ↦ congrFun z0mem _⟩
    have hinner : ∀ q, Pin (q.regs rS) q → q.regs rS < finderWidth M →
        ∃ q', ExecWithin w dpStateBody q q' 72 ∧ Pin (q.regs rS + 1) q' ∧
          q'.regs rS = q.regs rS + 1 := by
      intro q ⟨qbr, qlim, qidx, qt2, qnext, qframe⟩ hs_lt
      obtain ⟨q', hq', q'br, q'lim, q'idx, q't2, q'next, q'fr, q's⟩ :=
        dpStateBody_exec M n t hw z.mem q ht hs_lt qbr qlim qidx qt2 ztbl (zdp t le_rfl) qnext
          qframe
      exact ⟨q', hq', ⟨q'br, q'lim, q'idx, q't2, q'next, q'fr⟩, q's⟩
    obtain ⟨z1, hinner_exec, ⟨z1br, z1lim, z1idx, _, z1next, z1fr⟩, _⟩ :=
      ExecWithin.loop_count (index := rS) (limit := rLim) Pin (fun _ hs ↦ hs.2.1) hinner
        (by rw [z0s]; omega) (by rw [z0s]; exact hz0_P)
    rw [z0s, Nat.sub_zero] at hinner_exec
    have hf_t1 : Fits w (t + 1) := hfit_dp.of_le (by dsimp only [finderDPBase]; omega)
    let z2 := z1.set rIdx (t + 1)
    have hinc_t : ExecWithin w (ram[ rIdx ← rIdx + rOne ] : Code .standard 16) z1 z2 1 := by
      wram_exec [z1idx, z1br.one_eq, hf_t1]
    refine ⟨z2, (hz0.seq (hinner_exec.seq hinc_t)).mono (by nlinarith [finderWidth_pos M]), ?_,
      by simp +decide [z2]⟩
    refine ⟨z1br.set_of_ge9 (by decide) _, by simp +decide [z2, z1lim],
      ztbl.of_frame (fun a ha ↦ z1fr a (by dsimp only [finderDPBase, finderYBase, finderL]; omega)),
      ?_, ?_, ?_⟩
    · intro j hj
      change z1.mem _ = _; rw [z1fr _ (by dsimp only [finderDPBase]; omega)]; exact zy j hj
    · intro τ hτ u hu
      change z1.mem _ = _
      by_cases hτt : τ = t + 1
      · subst hτt; exact z1next u hu
      · have hτle : τ ≤ t := by omega
        have hlt_row : finderDPBase M n + τ * finderWidth M + u <
            finderDPBase M n + (t + 1) * finderWidth M := by nlinarith [finderWidth_pos M]
        rw [z1fr _ (by omega)]; exact zdp τ hτle u hu
    · intro a ha
      change z1.mem a = 0
      have h2eq : (t + 1 + 1) * finderWidth M = (t + 2) * finderWidth M := rfl
      rw [z1fr a (by omega)]
      exact zzero a (by nlinarith [finderWidth_pos M])
  obtain ⟨y, hloop, ⟨ybr, ylim, ytbl, _, ydp, yzero⟩, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rL) Pout (fun _ hs ↦ hs.1.l_eq) houter
      (by rw [hx0_idx]; omega) (by rw [hx0_idx]; exact hx0_P)
  rw [hx0_idx, Nat.sub_zero] at hloop
  refine ⟨y, (hx0.seq hloop).mono (by
      rw [hyw_len, show finderWidth M * 80 + 10 + 2 = finderWidth M * 80 + 12 by omega]; omega),
    ybr, ylim, ytbl, ?_, ?_⟩
  · intro t ht u hu; rw [ybr.dp_eq]; exact ydp t (by omega) u hu
  · intro a ha; rw [ybr.rev_eq] at ha; exact yzero a ha

end Papers.arxiv_2309_02765
