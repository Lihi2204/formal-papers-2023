module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.LCSAlphaRDeq
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Multi-Deque Step Kernels for `LCS-Σ` (`O(N * σ²)`)

Provides the memory layout, read-only invariant, row-reset kernel, `(p, a)` counter-advance kernel,
and single pair-block 2D max-deque step kernel (`alphaTwoDeqStepCode`) used by `LCSAlphaTwoDeq` to
implement the Lemma 4 (`lem:maxdeq`) `O(N * σ²)` branch of Section 3.3 (`sec:alphc`,
`main.tex:493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `alphaTwoDeqBlkBase`, `alphaTwoDeqTotalSize`: contiguous layout for `σ²` 2D max-deque blocks.
* `AlphaTwoDeqReadOnly`, `AlphaTwoMatState`, `pairActive`: invariants for `LCS-Σ`.
* `alphaTwoDeqResetCode`, `alphaTwoDeqStepCode`: row-reset and per-pair Word-RAM kernels.

## Main results

* `exec_alphaTwoDeqReset`: `O(σ²)` row-deque pointer reset certificate.
* `exec_alphaTwoDeqStep`: amortized `O(1)` per-pair step certificate.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Layout and Invariants -/

/-- Base address of pair-block `r = p * σ + a < σ²` inside `alphaTwoDeqMainCode`. -/
@[expose] public def alphaTwoDeqBlkBase (hdrBase m n σ r : ℕ) : ℕ :=
  hdrBase + 12 + 2 * (σ * σ) + r * deq2DSize m n

/-- Total workspace size (12-word header + `2 * σ²` row pointers + `σ²` 2D max-deque blocks). -/
@[expose] public def alphaTwoDeqTotalSize (m n σ : ℕ) : ℕ :=
  12 + 2 * (σ * σ) + (σ * σ) * deq2DSize m n

/-- Formula for `alphaTwoDeqBlkBase`. -/
public theorem alphaTwoDeqBlkBase_eq (hdrBase m n σ r : ℕ) :
    alphaTwoDeqBlkBase hdrBase m n σ r = hdrBase + 12 + 2 * (σ * σ) + r * deq2DSize m n := rfl

/-- Formula for `alphaTwoDeqTotalSize`. -/
public theorem alphaTwoDeqTotalSize_eq (m n σ : ℕ) :
    alphaTwoDeqTotalSize m n σ = 12 + 2 * (σ * σ) + (σ * σ) * deq2DSize m n := rfl

/-- Read-only memory invariant for `alphaTwoDeqMainCode` (header slots `0..7` and `11` read-only;
slots `8..10` hold mutable `cand`, `curP`, `curA`). -/
public structure AlphaTwoDeqReadOnly (vBase wBase leftBase rightBase hdrBase : ℕ)
    (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint) (mem : ℕ → ℕ) : Prop where
  /-- `v[i]` at `vBase + i`. -/
  hv : ∀ i (hi : i < v.length), mem (vBase + i) = v[i]'hi
  /-- `w[j]` at `wBase + j`. -/
  hw : ∀ j (hj : j < w.length), mem (wBase + j) = w[j]'hj
  /-- `leftFn p` at `leftBase + 2 * p`, `+ 1`. -/
  hleft : ∀ p < σ,
    mem (leftBase + 2 * p) = (leftFn p).lower ∧ mem (leftBase + 2 * p + 1) = (leftFn p).upper
  /-- `rightFn a` at `rightBase + 2 * a`, `+ 1`. -/
  hright : ∀ a < σ,
    mem (rightBase + 2 * a) = (rightFn a).lower ∧ mem (rightBase + 2 * a + 1) = (rightFn a).upper
  /-- Read-only header slots `0..7` and `11`. -/
  hhdr : mem hdrBase = σ ∧ mem (hdrBase + 1) = σ * σ ∧
    mem (hdrBase + 2) = deq2DSize v.length w.length ∧
    mem (hdrBase + 3) = leftBase ∧ mem (hdrBase + 4) = rightBase ∧
    mem (hdrBase + 5) = hdrBase + 12 ∧ mem (hdrBase + 6) = hdrBase + 12 + σ * σ ∧
    mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ) ∧
    mem (hdrBase + 11) = σ * deq2DSize v.length w.length
  /-- Disjointness of `v`. -/
  hdv : vBase + v.length ≤ hdrBase
  /-- Disjointness of `w`. -/
  hdw : wBase + w.length ≤ hdrBase
  /-- Disjointness of `leftC`. -/
  hdleft : leftBase + 2 * σ ≤ hdrBase
  /-- Disjointness of `rightC`. -/
  hdright : rightBase + 2 * σ ≤ hdrBase

/-- Preservation of `AlphaTwoDeqReadOnly` when only mutable addresses (`8..10` or `≥ 12`) change. -/
public theorem AlphaTwoDeqReadOnly.of_mut {vBase wBase leftBase rightBase hdrBase : ℕ}
    {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint} {m₁ m₂ : ℕ → ℕ}
    (h : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn m₁)
    (hkeep : ∀ addr, addr < hdrBase + 8 ∨ addr = hdrBase + 11 → m₂ addr = m₁ addr) :
    AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn m₂ where
  hv i hi := by rw [hkeep _ (Or.inl (by have := h.hdv; omega))]; exact h.hv i hi
  hw j hj := by rw [hkeep _ (Or.inl (by have := h.hdw; omega))]; exact h.hw j hj
  hleft p hp := ⟨by rw [hkeep _ (Or.inl (by have := h.hdleft; omega))]; exact (h.hleft p hp).1,
    by rw [hkeep _ (Or.inl (by have := h.hdleft; omega))]; exact (h.hleft p hp).2⟩
  hright a ha := ⟨by rw [hkeep _ (Or.inl (by have := h.hdright; omega))]; exact (h.hright a ha).1,
    by rw [hkeep _ (Or.inl (by have := h.hdright; omega))]; exact (h.hright a ha).2⟩
  hhdr := ⟨by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.2.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.2.2.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.2.2.2.2.1,
    by rw [hkeep _ (Or.inl (by omega))]; exact h.hhdr.2.2.2.2.2.2.2.1,
    by rw [hkeep _ (Or.inr rfl)]; exact h.hhdr.2.2.2.2.2.2.2.2⟩
  hdv := h.hdv
  hdw := h.hdw
  hdleft := h.hdleft
  hdright := h.hdright

/-- Matrix invariant at cell `(i, j)`: block `p * σ + a` holds `alphaDP ... p r c` for all
`(r, c) < (i, j)` and `0` for all `(r, c) ≥ (i, j)`. -/
@[expose] public def AlphaTwoMatState (hdrBase : ℕ) (v w : List ℕ) (σ : ℕ)
    (leftFn rightFn : ℕ → GapConstraint) (i j : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ p < σ, ∀ a < σ, ∀ r < v.length, ∀ c < w.length,
    mem (alphaTwoDeqBlkBase hdrBase v.length w.length σ (p * σ + a) + r * w.length + c) =
      if r < i ∨ (r = i ∧ c < j) then alphaDP v w σ leftFn rightFn p r c else 0

/-- Active-pair predicate `max (leftFn p).lower (rightFn a).lower ≤ min ...`. -/
@[expose] public def pairActive (leftFn rightFn : ℕ → GapConstraint) (p a : ℕ) : Prop :=
  max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper

/-- Total column-deque potential summed over all `r < σ²`. -/
@[expose] public def alphaTwoColPot (hdrBase m n σ : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.range (σ * σ)).sum fun r ↦ colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n mem

/-- Total row-deque potential summed over all `r < σ²`. -/
@[expose] public def alphaTwoRowPot (hdrBase σ : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.range (σ * σ)).sum fun r ↦
    mem (hdrBase + 12 + σ * σ + r) - mem (hdrBase + 12 + r)

/-- Formula for `alphaTwoColPot`. -/
public theorem alphaTwoColPot_eq (hdrBase m n σ : ℕ) (mem : ℕ → ℕ) :
    alphaTwoColPot hdrBase m n σ mem =
      (Finset.range (σ * σ)).sum fun r ↦ colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n mem :=
  rfl

/-- Formula for `alphaTwoRowPot`. -/
public theorem alphaTwoRowPot_eq (hdrBase σ : ℕ) (mem : ℕ → ℕ) :
    alphaTwoRowPot hdrBase σ mem =
      (Finset.range (σ * σ)).sum fun r ↦
        mem (hdrBase + 12 + σ * σ + r) - mem (hdrBase + 12 + r) := rfl

/-! ## Subroutines -/

/-- Reset `rowH[0..σ²-1]` and `rowT[0..σ²-1]` to `0` at the start of each row. -/
public def alphaTwoDeqResetCode : Code .standard 30 :=
  .seq (.seq (ram[ dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0; dqS0 ← #6 ])
      (ram[
        dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0;
        dqS0 ← dqExtra0 + dqOne; dqHead ← *dqS0; dqExtra1 ← #0 ]))
    (.loop (.lt dqExtra1 dqHead)
      (ram[
        dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
        dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
        dqExtra1 ← dqExtra1 + dqOne ]))

/-- Advance `(curP, curA)`, `dqBase`, `dqExtra1`, and reload `dqFlag = σ²`. -/
private def alphaTwoDeqAdvanceCode : Code .standard 30 :=
  .seq (.seq (ram[
        dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
        dqExtra1 ← dqExtra1 + dqOne ])
      (ram[
        dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne;
        dqS2 ← *dqExtra0 ]))
    (.seq (.branch (.lt dqS1 dqS2)
        (ram[ *dqS0 ← dqS1 ])
        (.seq (ram[ *dqS0 ← dqZero; dqS0 ← #9; dqS0 ← dqExtra0 + dqS0 ])
          (ram[ dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne; *dqS0 ← dqS1 ])))
      (ram[ dqS0 ← dqExtra0 + dqOne; dqFlag ← *dqS0 ]))

/-- Single pair step `r = p * σ + a < σ²` at cell `(i, j)`. -/
public def alphaTwoDeqStepCode : Code .standard 30 :=
  .seq (.seq (.seq (ram[ dqS0 ← #9; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ])
        (ram[ dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]))
      (ram[
        dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
        dqL1 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0 ]))
    (.seq (.seq (.seq (ram[ dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ])
          (ram[ dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]))
        (ram[
          dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
          dqL2 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU2 ← *dqS0 ]))
      (.seq (.branch (.lt dqL1 dqL2) (ram[ dqL1 ← dqL2 ]) (ram[ dqS0 ← dqZero ]))
        (.seq (.branch (.lt dqU2 dqU1) (ram[ dqU1 ← dqU2 ]) (ram[ dqS0 ← dqZero ]))
          (.seq (.branch (.lt dqU1 dqL1)
              (ram[ dqS0 ← dqZero ])
              (.seq (ram[
                  dqL1 ← dqL1 + dqOne; dqL2 ← dqL1;
                  dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ])
                (.seq (ram[
                    dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                    dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ])
                  (.seq (ram[
                      dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                      dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ])
                    (.seq deq2DColStepCode
                      (.seq deq2DRowStepCode
                        (.seq (ram[
                            dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                            dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ])
                          (.seq (ram[
                              dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                              dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ])
                            (.seq (ram[
                                dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
                                dqS1 ← #10; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1 ])
                              (.branch (.eq dqS1 dqS0)
                                (.seq (ram[
                                    dqVal ← dqRes + dqOne;
                                    dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqKey ← *dqS0 ])
                                  (.branch (.lt dqKey dqVal)
                                    (ram[ *dqS0 ← dqVal ])
                                    (ram[ dqS1 ← dqZero ])))
                                (ram[ dqS0 ← dqZero ])))))))))))
            alphaTwoDeqAdvanceCode))))

/-! ## Execution Certificates -/

/-- Execution certificate for `alphaTwoDeqResetCode` (`≤ 7 * σ² + 12` instructions). -/
public theorem exec_alphaTwoDeqReset {hdrBase m n σ width : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = hdrBase)
    (hSig2 : x.mem (hdrBase + 1) = σ * σ)
    (hRHB : x.mem (hdrBase + 5) = hdrBase + 12)
    (hRTB : x.mem (hdrBase + 6) = hdrBase + 12 + σ * σ)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8)) :
    ∃ y, ExecWithin width alphaTwoDeqResetCode x y (7 * (σ * σ) + 12) ∧
      (∀ r < σ * σ, y.mem (hdrBase + 12 + r) = 0 ∧ y.mem (hdrBase + 12 + σ * σ + r) = 0) ∧
      Modifies (Block.mk (hdrBase + 12) (2 * (σ * σ))).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  have hF : Fits width (hdrBase + 12 + 2 * (σ * σ)) := hFit.of_le (by
    unfold alphaTwoDeqTotalSize; omega)
  have hp1 : ∃ s0, ExecWithin (B := .standard) width
        (.seq (ram[ dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0; dqS0 ← #6 ])
          (ram[
            dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0;
            dqS0 ← dqExtra0 + dqOne; dqHead ← *dqS0; dqExtra1 ← #0 ])) x s0 9 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧ s0.regs dqIdxBase = hdrBase + 12 ∧
      s0.regs dqValBase = hdrBase + 12 + σ * σ ∧ s0.regs dqHead = σ * σ ∧ s0.regs dqExtra1 = 0 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → s0.regs r = x.regs r) := by
    have ha : ExecWithin (B := .standard) width (ram[
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0; dqS0 ← #6 ]) x
        ((((x.set dqS0 5).set dqS0 (hdrBase + 5)).set dqIdxBase (hdrBase + 12)).set dqS0 6) 4 := by
      wram_exec [hT, hRHB]
    let sa := (((x.set dqS0 5).set dqS0 (hdrBase + 5)).set dqIdxBase (hdrBase + 12)).set dqS0 6
    have hb : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0;
        dqS0 ← dqExtra0 + dqOne; dqHead ← *dqS0; dqExtra1 ← #0 ]) sa
        (((((sa.set dqS0 (hdrBase + 6)).set dqValBase (hdrBase + 12 + σ * σ)).set
          dqS0 (hdrBase + 1)).set dqHead (σ * σ)).set dqExtra1 0) 5 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from hT, show sa.regs dqS0 = 6 from rfl,
        show sa.mem (hdrBase + 6) = hdrBase + 12 + σ * σ from hRTB,
        show sa.regs dqOne = 1 from hC.hone, show sa.mem (hdrBase + 1) = σ * σ from hSig2]
    have hkeep : ∀ r : Fin 30, r ≠ dqS0 → r ≠ dqIdxBase → r ≠ dqValBase → r ≠ dqHead →
        r ≠ dqExtra1 → (((((sa.set dqS0 (hdrBase + 6)).set dqValBase (hdrBase + 12 + σ * σ)).set
          dqS0 (hdrBase + 1)).set dqHead (σ * σ)).set dqExtra1 0).regs r = x.regs r :=
      fun r h0 h1 h2 h3 h4 ↦ by simp [sa, Data.set, h0, h1, h2, h3, h4]
    refine ⟨_, (ha.seq hb).mono (by omega), rfl,
      ⟨(hkeep dqZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hzero,
       (hkeep dqOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
       (hkeep dqTwo (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.htwo⟩,
      rfl,
      rfl,
      rfl, by simp [Data.set],
      fun r hr hne ↦ hkeep r (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 3; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 4; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)) hne⟩
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0IB, hs0VB, hs0Hd, hs0E, hs0Hi⟩ := hp1
  let InvAt (k : ℕ) (s : Data 30) : Prop :=
    k ≤ σ * σ ∧
    (∀ r < k, s.mem (hdrBase + 12 + r) = 0 ∧ s.mem (hdrBase + 12 + σ * σ + r) = 0) ∧
    Modifies (Block.mk (hdrBase + 12) (2 * (σ * σ))).footprint x.mem s.mem ∧
    DeqConstEnv s ∧ s.regs dqIdxBase = hdrBase + 12 ∧
    s.regs dqValBase = hdrBase + 12 + σ * σ ∧ s.regs dqHead = σ * σ ∧
    (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → s.regs r = x.regs r)
  let Inv (s : Data 30) : Prop := ∃ k, s.regs dqExtra1 = k ∧ InvAt k s
  let Φ (s : Data 30) : ℕ := (σ * σ - s.regs dqExtra1) * 7
  have hI0 : Inv s0 := ⟨0, hs0E, Nat.zero_le _, fun _ hr ↦ by omega, hs0mem ▸ fun _ _ ↦ rfl,
    hs0C, hs0IB, hs0VB, hs0Hd, hs0Hi⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := width)
    (cond := .lt dqExtra1 dqHead)
    (body := ram[
      dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
      dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
      dqExtra1 ← dqExtra1 + dqOne ]) Inv Φ
    (fun s ⟨k, hsE, hkle, hdone, hMod, hsC, hsIB, hsVB, hsHd, hsHi⟩ hc ↦ by
      have hk : k < σ * σ := by rw [Cond.holds_lt, hsE, hsHd] at hc; exact hc
      have hFk1 : Fits width (k + 1) := hF.of_le (by omega)
      have hst : ExecWithin (B := .standard) width (ram[
          dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
          dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
          dqExtra1 ← dqExtra1 + dqOne ]) s
          (((((s.set dqS0 (hdrBase + 12 + k)).write (hdrBase + 12 + k) 0).set
            dqS0 (hdrBase + 12 + σ * σ + k)).write (hdrBase + 12 + σ * σ + k) 0).set
            dqExtra1 (k + 1)) 5 := by wram_exec [hsIB, hsE, hsC.hzero, hsVB, hsC.hone]
      refine ⟨_, 5, hst, ⟨k + 1, rfl, by omega,
        fun r hr ↦ by
          change Function.update (Function.update s.mem _ 0) _ 0 _ = 0 ∧
            Function.update (Function.update s.mem _ 0) _ 0 _ = 0
          by_cases hrk : r = k
          · subst hrk
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone r (by omega),
        fun addr ha ↦ by
          change Function.update (Function.update s.mem _ 0) _ 0 addr = x.mem addr
          rw [Function.update_of_ne (fun h ↦ ha (by
                rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)),
            Function.update_of_ne (fun h ↦ ha (by
                rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hMod addr ha,
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsIB, hsVB, hsHd, fun r hr hne ↦ by
          have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [Data.set, Data.write, Function.update_of_ne hne, Function.update_of_ne h1]
          exact hsHi r hr hne⟩, by
          dsimp only [Φ]; rw [hsE]; change 5 + 2 + (σ * σ - (k + 1)) * 7 ≤ (σ * σ - k) * 7
          have : σ * σ - k = (σ * σ - (k + 1)) + 1 := by omega
          omega⟩) hI0
  rcases hIy with ⟨kEnd, hyE, _, hydone, hyMod, hyC, _, _, hyHd, hyHi⟩
  have hkEnd : kEnd = σ * σ := by rw [Cond.holds_lt, hyE, hyHd] at hstop; omega
  rw [hkEnd] at hydone
  exact ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; rw [hs0E, Nat.sub_zero]; omega),
    hydone, hyMod, hyC, hyHi⟩

/-- Helper: execution of `alphaTwoDeqAdvanceCode` (`≤ 20` instructions). -/
private theorem exec_alphaTwoDeqAdvance {hdrBase m n σ r width : ℕ} {x : Data 30}
    (hσ : 1 ≤ σ) (hr : r < σ * σ)
    (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = hdrBase)
    (hBase : x.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ r) (hE : x.regs dqExtra1 = r)
    (hH0 : x.mem hdrBase = σ) (hH1 : x.mem (hdrBase + 1) = σ * σ)
    (hH2 : x.mem (hdrBase + 2) = deq2DSize m n)
    (hCurP : x.mem (hdrBase + 9) = r / σ) (hCurA : x.mem (hdrBase + 10) = r % σ)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8)) :
    ∃ y, ExecWithin width alphaTwoDeqAdvanceCode x y 20 ∧
      y.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ (r + 1) ∧
      y.regs dqExtra1 = r + 1 ∧ y.regs dqFlag = σ * σ ∧
      y.mem (hdrBase + 9) = (r + 1) / σ ∧ y.mem (hdrBase + 10) = (r + 1) % σ ∧
      (∀ addr, addr ≠ hdrBase + 9 → addr ≠ hdrBase + 10 → y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → y.regs reg = x.regs reg) := by
  have hD_le : (r + 1) * deq2DSize m n ≤ (σ * σ) * deq2DSize m n := Nat.mul_le_mul_right _ hr
  have hD_mul : r * deq2DSize m n + deq2DSize m n = (r + 1) * deq2DSize m n := by ring
  have hD1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n := Nat.le_mul_of_pos_left _ (by omega)
  have hFhdr : Fits width (hdrBase + 12 + 2 * (σ * σ)) := hFit.of_le (by
    unfold alphaTwoDeqTotalSize; omega)
  have hFD : Fits width (deq2DSize m n) := hFit.of_le (by unfold alphaTwoDeqTotalSize; omega)
  have hFnext : Fits width (alphaTwoDeqBlkBase hdrBase m n σ r + deq2DSize m n) := hFit.of_le (by
    unfold alphaTwoDeqBlkBase alphaTwoDeqTotalSize; omega)
  have hFr1 : Fits width (r + 1) := hFhdr.of_le (by omega)
  have hFsig : Fits width σ := hFhdr.of_le (by have := Nat.le_mul_self σ; omega)
  have hFa1 : Fits width (r % σ + 1) := hFsig.of_le (Nat.mod_lt r hσ)
  have hFp1 : Fits width (r / σ + 1) := hFsig.of_le (by
    have : r / σ < σ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]); omega)
  have hp1 : ∃ s1, ExecWithin (B := .standard) width
        (.seq (ram[
            dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
            dqExtra1 ← dqExtra1 + dqOne ])
          (ram[
            dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne;
            dqS2 ← *dqExtra0 ])) x s1 9 ∧
      s1.mem = x.mem ∧ s1.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ (r + 1) ∧
      s1.regs dqExtra1 = r + 1 ∧ s1.regs dqS0 = hdrBase + 10 ∧
      s1.regs dqS1 = r % σ + 1 ∧ s1.regs dqS2 = σ ∧ DeqConstEnv s1 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → s1.regs reg = x.regs reg) := by
    have ha : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
        dqExtra1 ← dqExtra1 + dqOne ]) x
        ((((x.set dqS0 (hdrBase + 2)).set dqS0 (deq2DSize m n)).set
          dqBase (alphaTwoDeqBlkBase hdrBase m n σ r + deq2DSize m n)).set dqExtra1 (r + 1)) 4 := by
      wram_exec [hT, hC.htwo, hH2, hBase, hE, hC.hone]
    let sa := (((x.set dqS0 (hdrBase + 2)).set dqS0 (deq2DSize m n)).set
      dqBase (alphaTwoDeqBlkBase hdrBase m n σ r + deq2DSize m n)).set dqExtra1 (r + 1)
    have hb : ExecWithin (B := .standard) width (ram[
        dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne;
        dqS2 ← *dqExtra0 ]) sa
        (((((sa.set dqS0 10).set dqS0 (hdrBase + 10)).set dqS1 (r % σ)).set
          dqS1 (r % σ + 1)).set dqS2 σ) 5 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from hT,
        show sa.mem (hdrBase + 10) = r % σ from hCurA,
        show sa.regs dqOne = 1 from hC.hone, show sa.mem hdrBase = σ from hH0]
    have hkeep : ∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqS2 → reg ≠ dqBase →
        reg ≠ dqExtra1 → (((((sa.set dqS0 10).set dqS0 (hdrBase + 10)).set dqS1 (r % σ)).set
          dqS1 (r % σ + 1)).set dqS2 σ).regs reg = x.regs reg :=
      fun reg h0 h1 h2 hB hE' ↦ by simp [sa, Data.set, h0, h1, h2, hB, hE']
    refine ⟨_, (ha.seq hb).mono (by omega), rfl,
      by change alphaTwoDeqBlkBase hdrBase m n σ r + deq2DSize m n = _
         simp only [alphaTwoDeqBlkBase]; ring,
      rfl,
      rfl, rfl, rfl,
      ⟨(hkeep dqZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hzero,
       (hkeep dqOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
       (hkeep dqTwo (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.htwo⟩,
      fun reg hreg hB hE' ↦ hkeep reg (Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega))
        (Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega))
        (Fin.ne_of_val_ne (by change reg.1 ≠ 13; omega)) hB hE'⟩
  obtain ⟨s1, hs1, hs1mem, hs1Base, hs1E, hs1S0, hs1S1, hs1S2, hs1C, hs1Hi⟩ := hp1
  have hbr : ∃ s2, ExecWithin (B := .standard) width
        (.branch (.lt dqS1 dqS2)
          (ram[ *dqS0 ← dqS1 ])
          (.seq (ram[ *dqS0 ← dqZero; dqS0 ← #9; dqS0 ← dqExtra0 + dqS0 ])
            (ram[ dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne; *dqS0 ← dqS1 ]))) s1 s2 8 ∧
      s2.mem (hdrBase + 9) = (r + 1) / σ ∧ s2.mem (hdrBase + 10) = (r + 1) % σ ∧
      (∀ addr, addr ≠ hdrBase + 9 → addr ≠ hdrBase + 10 → s2.mem addr = x.mem addr) ∧
      DeqConstEnv s2 ∧ s2.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ (r + 1) ∧
      s2.regs dqExtra1 = r + 1 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → s2.regs reg = x.regs reg) := by
    by_cases hlt : r % σ + 1 < σ
    · have hc : (Cond.lt dqS1 dqS2).Holds s1 := by rw [Cond.holds_lt, hs1S1, hs1S2]; exact hlt
      have hst : ExecWithin (B := .standard) width (ram[ *dqS0 ← dqS1 ]) s1
          (s1.write (hdrBase + 10) (r % σ + 1)) 1 := by wram_exec [hs1S0, hs1S1]
      have hdiv : (r + 1) / σ = r / σ := by
        have hdm := Nat.div_add_mod r σ
        have hr1 : r + 1 = σ * (r / σ) + (r % σ + 1) := by omega
        rw [hr1, Nat.mul_add_div hσ, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmod : (r + 1) % σ = r % σ + 1 := by
        have hdm := Nat.div_add_mod r σ
        have hr1 : r + 1 = σ * (r / σ) + (r % σ + 1) := by omega
        rw [hr1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      refine ⟨s1.write (hdrBase + 10) (r % σ + 1), (ExecWithin.branch_pos hc hst).mono (by omega),
        by change Function.update s1.mem _ _ _ = _; rw [Function.update_of_ne (by omega), hs1mem,
          hdiv, hCurP],
        by change Function.update s1.mem _ _ _ = _; rw [Function.update_self, hmod],
        fun addr _ h10 ↦ by
          change Function.update s1.mem _ _ addr = _; rw [Function.update_of_ne h10, hs1mem],
        ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs1Base, hs1E, hs1Hi⟩
    · have hc : ¬(Cond.lt dqS1 dqS2).Holds s1 := by rw [Cond.holds_lt, hs1S1, hs1S2]; exact hlt
      have hmod_eq : r % σ + 1 = σ := by have := Nat.mod_lt r hσ; omega
      have hdiv : (r + 1) / σ = r / σ + 1 := by
        have hdm := Nat.div_add_mod r σ
        have hr1 : r + 1 = σ * (r / σ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hr1, Nat.mul_div_right _ hσ]
      have hmod : (r + 1) % σ = 0 := by
        have hdm := Nat.div_add_mod r σ
        have hr1 : r + 1 = σ * (r / σ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hr1, Nat.mul_mod_right]
      have ha : ExecWithin (B := .standard) width (ram[
          *dqS0 ← dqZero; dqS0 ← #9; dqS0 ← dqExtra0 + dqS0 ]) s1
          (((s1.write (hdrBase + 10) 0).set dqS0 9).set dqS0 (hdrBase + 9)) 3 := by
        wram_exec [hs1S0, hs1C.hzero, (hs1Hi dqExtra0 (by decide) (by decide) (by decide)).trans hT]
      let sa := ((s1.write (hdrBase + 10) 0).set dqS0 9).set dqS0 (hdrBase + 9)
      have hsa9 : sa.mem (hdrBase + 9) = r / σ := by
        change Function.update s1.mem (hdrBase + 10) 0 (hdrBase + 9) = _
        rw [Function.update_of_ne (by omega), hs1mem, hCurP]
      have hb : ExecWithin (B := .standard) width (ram[
          dqS1 ← *dqS0; dqS1 ← dqS1 + dqOne; *dqS0 ← dqS1 ]) sa
          (((sa.set dqS1 (r / σ)).set dqS1 (r / σ + 1)).write (hdrBase + 9) (r / σ + 1)) 3 := by
        wram_exec [show sa.regs dqS0 = hdrBase + 9 from rfl, hsa9,
          show sa.regs dqOne = 1 from hs1C.hone]
      have hkeep : ∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 →
          (((sa.set dqS1 (r / σ)).set dqS1 (r / σ + 1)).write (hdrBase + 9) (r / σ + 1)).regs reg =
            s1.regs reg := fun reg h0 h1 ↦ by simp [sa, Data.set, Data.write, h0, h1]
      refine ⟨_, (ExecWithin.branch_neg hc (ha.seq hb)).mono (by omega),
        by change Function.update (Function.update s1.mem _ 0) _ _ _ = _
           rw [Function.update_self, hdiv],
        by change Function.update (Function.update s1.mem _ 0) _ _ _ = _
           rw [Function.update_of_ne (by omega), Function.update_self, hmod],
        fun addr h9 h10 ↦ by
          change Function.update (Function.update s1.mem _ 0) _ _ addr = _
          rw [Function.update_of_ne h9, Function.update_of_ne h10, hs1mem],
        ⟨(hkeep dqZero (by decide) (by decide)).trans hs1C.hzero,
         (hkeep dqOne (by decide) (by decide)).trans hs1C.hone,
         (hkeep dqTwo (by decide) (by decide)).trans hs1C.htwo⟩,
        (hkeep dqBase (by decide) (by decide)).trans hs1Base,
        (hkeep dqExtra1 (by decide) (by decide)).trans hs1E,
        fun reg hreg hB hE' ↦ (hkeep reg (Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega))
          (Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega))).trans (hs1Hi reg hreg hB hE')⟩
  obtain ⟨s2, hs2, hs2P, hs2A, hs2KeepM, hs2C, hs2Base, hs2E, hs2Hi⟩ := hbr
  have h1_s2 : s2.mem (hdrBase + 1) = σ * σ := by rw [hs2KeepM _ (by omega) (by omega), hH1]
  have hend : ExecWithin (B := .standard) width (ram[ dqS0 ← dqExtra0 + dqOne; dqFlag ← *dqS0 ]) s2
      ((s2.set dqS0 (hdrBase + 1)).set dqFlag (σ * σ)) 2 := by
    wram_exec [(hs2Hi dqExtra0 (by decide) (by decide) (by decide)).trans hT, hs2C.hone, h1_s2]
  refine ⟨_, (hs1.seq (hs2.seq hend)).mono (by omega),
    by exact hs2Base,
    by exact hs2E, by simp [Data.set], hs2P, hs2A, hs2KeepM,
    ⟨by exact hs2C.hzero,
     by exact hs2C.hone,
     by exact hs2C.htwo⟩,
    fun reg hreg hB hE' ↦ by
      have h0 : reg ≠ dqS0 := Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega)
      have hf : reg ≠ dqFlag := Fin.ne_of_val_ne (by change reg.1 ≠ 10; omega)
      simp only [Data.set, Function.update_of_ne hf, Function.update_of_ne h0]
      exact hs2Hi reg hreg hB hE'⟩

/-- Save updated `(rH', rT')` pointers and update `cand` at `hdrBase + 8` iff `a = v[i]`. -/
private theorem exec_alphaTwoDeqSaveCand {vBase hdrBase σ i r a vi resVal rH' rT' width : ℕ}
    {se : Data 30} (hr : r < σ * σ) (hdv : vBase + i < hdrBase)
    (hseC : DeqConstEnv se) (hseT : se.regs dqExtra0 = hdrBase)
    (hseE : se.regs dqExtra1 = r) (hseV : se.regs dqVBase = vBase) (hseI : se.regs dqI = i)
    (hseRes : se.regs dqRes = resVal)
    (hrH' : se.regs dqRHead = rH') (hrT' : se.regs dqRTail = rT')
    (hm5 : se.mem (hdrBase + 5) = hdrBase + 12)
    (hm6 : se.mem (hdrBase + 6) = hdrBase + 12 + σ * σ)
    (hmv : se.mem (vBase + i) = vi) (hm10 : se.mem (hdrBase + 10) = a)
    (hFaddr : Fits width (hdrBase + 12 + 2 * (σ * σ)))
    (hFcand : Fits width (resVal + 1)) :
    let sgMem := Function.update (Function.update se.mem (hdrBase + 12 + r) rH')
      (hdrBase + 12 + σ * σ + r) rT'
    ∃ s5, ExecWithin (B := .standard) width
        (.seq (ram[
            dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
            dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ])
          (.seq (ram[
              dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
              dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ])
            (.seq (ram[
                dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
                dqS1 ← #10; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1 ])
              (.branch (.eq dqS1 dqS0)
                (.seq (ram[
                    dqVal ← dqRes + dqOne; dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqKey ← *dqS0 ])
                  (.branch (.lt dqKey dqVal)
                    (ram[ *dqS0 ← dqVal ])
                    (ram[ dqS1 ← dqZero ])))
                (ram[ dqS0 ← dqZero ]))))) se s5 24 ∧
      (a = vi → s5.mem = Function.update sgMem (hdrBase + 8)
        (max (se.mem (hdrBase + 8)) (1 + resVal))) ∧
      (a ≠ vi → s5.mem = sgMem) ∧
      DeqConstEnv s5 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → s5.regs reg = se.regs reg) := by
  intro sgMem
  have hF5 : Fits width (hdrBase + 5) := hFaddr.of_le (by omega)
  have hF6 : Fits width (hdrBase + 6) := hFaddr.of_le (by omega)
  have hF8 : Fits width (hdrBase + 8) := hFaddr.of_le (by omega)
  have hF10 : Fits width (hdrBase + 10) := hFaddr.of_le (by omega)
  have hF12 : Fits width (hdrBase + 12 + r) := hFaddr.of_le (by omega)
  have hF12s : Fits width (hdrBase + 12 + σ * σ + r) := hFaddr.of_le (by omega)
  have hFvi : Fits width (vBase + i) := hFaddr.of_le (by omega)
  have hsf_ex : ∃ sf, ExecWithin (B := .standard) width (ram[
      dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
      dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ]) se sf 5 ∧
      sf.mem = Function.update se.mem (hdrBase + 12 + r) rH' ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → sf.regs reg = se.regs reg) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ]) se
        (((((se.set dqS0 5).set dqS0 (hdrBase + 5)).set dqS0 (hdrBase + 12)).set
          dqS0 (hdrBase + 12 + r)).write (hdrBase + 12 + r) rH') 5 := by
      wram_exec [hseT, hm5, hseE, hrH']
    exact ⟨_, hst, rfl, fun reg h0 ↦ by simp [Data.set, Data.write, h0]⟩
  obtain ⟨sf, hsv1, hsfmem, hsfKeep⟩ := hsf_ex
  have hsg_ex : ∃ sg, ExecWithin (B := .standard) width (ram[
      dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
      dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ]) sf sg 5 ∧
      sg.mem = sgMem ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → sg.regs reg = se.regs reg) := by
    have hsf6 : sf.mem (hdrBase + 6) = hdrBase + 12 + σ * σ := by
      rw [hsfmem, Function.update_of_ne (by omega)]; exact hm6
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ]) sf
        (((((sf.set dqS0 6).set dqS0 (hdrBase + 6)).set dqS0 (hdrBase + 12 + σ * σ)).set
          dqS0 (hdrBase + 12 + σ * σ + r)).write (hdrBase + 12 + σ * σ + r) rT') 5 := by
      wram_exec [(hsfKeep dqExtra0 (by decide)).trans hseT, hsf6,
        (hsfKeep dqExtra1 (by decide)).trans hseE, (hsfKeep dqRTail (by decide)).trans hrT']
    exact ⟨_, hst, by change Function.update sf.mem _ _ = _; rw [hsfmem],
      fun reg h0 ↦ by simp only [Data.set, Data.write,
        Function.update_of_ne h0]; exact hsfKeep reg h0⟩
  obtain ⟨sg, hsv2, hsgmem, hsgKeep⟩ := hsg_ex
  have hsh_ex : ∃ sh, ExecWithin (B := .standard) width (ram[
      dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
      dqS1 ← #10; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1 ]) sg sh 5 ∧
      sh.mem = sgMem ∧ sh.regs dqS0 = vi ∧ sh.regs dqS1 = a ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → sh.regs reg = se.regs reg) := by
    have hsgv : sg.mem (vBase + i) = vi := by
      rw [hsgmem]; dsimp only [sgMem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmv
    have hsg10 : sg.mem (hdrBase + 10) = a := by
      rw [hsgmem]; dsimp only [sgMem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm10
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
        dqS1 ← #10; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1 ]) sg
        (((((sg.set dqS0 (vBase + i)).set dqS0 vi).set dqS1 10).set
          dqS1 (hdrBase + 10)).set dqS1 a) 5 := by
      wram_exec [(hsgKeep dqVBase (by decide)).trans hseV, (hsgKeep dqI (by decide)).trans hseI,
        hsgv, (hsgKeep dqExtra0 (by decide)).trans hseT, hsg10]
    exact ⟨_, hst, hsgmem, rfl, by simp [Data.set],
      fun reg h0 h1 ↦ by
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h0]
        exact hsgKeep reg h0⟩
  obtain ⟨sh, hldva, hshmem, hshS0, hshS1, hshKeep⟩ := hsh_ex
  have hsh8 : sh.mem (hdrBase + 8) = se.mem (hdrBase + 8) := by
    rw [hshmem]; dsimp only [sgMem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  by_cases hav : a = vi
  · have hcE : (Cond.eq dqS1 dqS0).Holds sh := by rw [Cond.holds_eq, hshS1, hshS0]; exact hav
    have hsi_ex : ∃ si, ExecWithin (B := .standard) width (ram[
        dqVal ← dqRes + dqOne; dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqKey ← *dqS0 ]) sh si 4 ∧
        si.mem = sgMem ∧ si.regs dqVal = 1 + resVal ∧ si.regs dqKey = se.mem (hdrBase + 8) ∧
        si.regs dqS0 = hdrBase + 8 ∧
        (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqVal → reg ≠ dqKey →
          si.regs reg = se.regs reg) := by
      have hst1 : ExecWithin (B := .standard) width (ram[
          dqVal ← dqRes + dqOne; dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqKey ← *dqS0 ]) sh
          ((((sh.set dqVal (resVal + 1)).set dqS0 8).set dqS0 (hdrBase + 8)).set
            dqKey (se.mem (hdrBase + 8))) 4 := by
        wram_exec [(hshKeep dqRes (by decide) (by decide)).trans hseRes,
          (hshKeep dqOne (by decide) (by decide)).trans hseC.hone,
          (hshKeep dqExtra0 (by decide) (by decide)).trans hseT, hsh8]
      exact ⟨_, hst1, hshmem,
        by simp only [Data.set, Function.update_of_ne (by decide : dqVal ≠ dqKey),
             Function.update_of_ne (by decide : dqVal ≠ dqS0), Function.update_self]; omega,
        by simp [Data.set], rfl,
        fun reg h0 h1 hV hK ↦ by
          simp only [Data.set, Function.update_of_ne hK, Function.update_of_ne h0,
            Function.update_of_ne hV]
          exact hshKeep reg h0 h1⟩
    obtain ⟨si, hst1, hsimem, hsiVal, hsiKey, hsiS0, hsiKeep⟩ := hsi_ex
    by_cases hltC : se.mem (hdrBase + 8) < 1 + resVal
    · have hcC : (Cond.lt dqKey dqVal).Holds si := by
        rw [Cond.holds_lt, hsiKey, hsiVal]; exact hltC
      have hwr : ExecWithin (B := .standard) width (ram[ *dqS0 ← dqVal ]) si
          (si.write (hdrBase + 8) (1 + resVal)) 1 := by wram_exec [hsiS0, hsiVal]
      refine ⟨si.write (hdrBase + 8) (1 + resVal),
        (hsv1.seq (hsv2.seq (hldva.seq
          (ExecWithin.branch_pos hcE (hst1.seq (ExecWithin.branch_pos hcC hwr)))))).mono (by omega),
        fun _ ↦ by
          change Function.update si.mem (hdrBase + 8) (1 + resVal) = _
          rw [hsimem, max_eq_right (by omega)],
        fun hne ↦ (hne hav).elim,
        ⟨(hsiKeep dqZero (by decide) (by decide) (by decide) (by decide)).trans hseC.hzero,
         (hsiKeep dqOne (by decide) (by decide) (by decide) (by decide)).trans hseC.hone,
         (hsiKeep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hseC.htwo⟩,
        fun reg hreg ↦
          hsiKeep reg (Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega))
            (Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega))
            (Fin.ne_of_val_ne (by change reg.1 ≠ 8; omega))
            (Fin.ne_of_val_ne (by change reg.1 ≠ 7; omega))⟩
    · have hcC : ¬(Cond.lt dqKey dqVal).Holds si := by
        rw [Cond.holds_lt, hsiKey, hsiVal]; exact hltC
      have hnp : ExecWithin (B := .standard) width (ram[ dqS1 ← dqZero ]) si
          (si.set dqS1 0) 1 := by
        wram_exec [(hsiKeep dqZero (by decide) (by decide) (by decide)
          (by decide)).trans hseC.hzero]
      refine ⟨si.set dqS1 0,
        (hsv1.seq (hsv2.seq (hldva.seq
          (ExecWithin.branch_pos hcE (hst1.seq (ExecWithin.branch_neg hcC hnp)))))).mono (by omega),
        fun _ ↦ by
          change si.mem = _
          rw [hsimem, max_eq_left (by omega), ← hsh8, hshmem]
          exact (Function.update_eq_self _ _).symm,
        fun hne ↦ (hne hav).elim,
        ⟨by simp only [Data.set, Function.update_of_ne (by decide : dqZero ≠ dqS1)]
            exact (hsiKeep dqZero (by decide) (by decide) (by decide) (by decide)).trans hseC.hzero,
         by simp only [Data.set, Function.update_of_ne (by decide : dqOne ≠ dqS1)]
            exact (hsiKeep dqOne (by decide) (by decide) (by decide) (by decide)).trans hseC.hone,
         by simp only [Data.set, Function.update_of_ne (by decide : dqTwo ≠ dqS1)]
            exact (hsiKeep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hseC.htwo⟩,
        fun reg hreg ↦ by
          have h1 : reg ≠ dqS1 := Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne h1]
          exact hsiKeep reg (Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega)) h1
            (Fin.ne_of_val_ne (by change reg.1 ≠ 8; omega))
            (Fin.ne_of_val_ne (by change reg.1 ≠ 7; omega))⟩
  · have hcE : ¬(Cond.eq dqS1 dqS0).Holds sh := by rw [Cond.holds_eq, hshS1, hshS0]; exact hav
    have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) sh
        (sh.set dqS0 0) 1 := by
      wram_exec [(hshKeep dqZero (by decide) (by decide)).trans hseC.hzero]
    refine ⟨sh.set dqS0 0,
      (hsv1.seq (hsv2.seq (hldva.seq (ExecWithin.branch_neg hcE hnp)))).mono (by omega),
      fun heq ↦ (hav heq).elim, fun _ ↦ hshmem,
      ⟨by simp only [Data.set, Function.update_of_ne (by decide : dqZero ≠ dqS0)]
          exact (hshKeep dqZero (by decide) (by decide)).trans hseC.hzero,
       by simp only [Data.set, Function.update_of_ne (by decide : dqOne ≠ dqS0)]
          exact (hshKeep dqOne (by decide) (by decide)).trans hseC.hone,
       by simp only [Data.set, Function.update_of_ne (by decide : dqTwo ≠ dqS0)]
          exact (hshKeep dqTwo (by decide) (by decide)).trans hseC.htwo⟩,
      fun reg hreg ↦ by
        have h0 : reg ≠ dqS0 := Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega)
        simp only [Data.set, Function.update_of_ne h0]
        exact hshKeep reg h0 (Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega))⟩

/-- Execution certificate for one pair step `r = p * σ + a < σ²` of `alphaTwoDeqStepCode`. -/
public theorem exec_alphaTwoDeqStep
    {vBase wBase leftBase rightBase hdrBase σ i j r width : ℕ} {v w : List ℕ}
    {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hσ : 1 ≤ σ) (hi : i < v.length) (hj : j < w.length) (hr : r < σ * σ)
    (hleftV : ∀ c < σ, (leftFn c).Valid w.length)
    (hrightV : ∀ c < σ, (rightFn c).Valid w.length)
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = alphaTwoDeqBlkBase hdrBase v.length w.length σ r)
    (hM : x.regs dqM = v.length) (hN : x.regs dqN = w.length)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j)
    (hVB : x.regs dqVBase = vBase)
    (hT : x.regs dqExtra0 = hdrBase) (hE : x.regs dqExtra1 = r)
    (hRO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn x.mem)
    (hCurP : x.mem (hdrBase + 9) = r / σ) (hCurA : x.mem (hdrBase + 10) = r % σ)
    (hMat : AlphaTwoMatState hdrBase v w σ leftFn rightFn i j x.mem)
    (hCols : pairActive leftFn rightFn (r / σ) (r % σ) →
      let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
      let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
      Deq2DColsState (alphaTwoDeqBlkBase hdrBase v.length w.length σ r) v.length w.length
        (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn (r / σ)) i j x.mem)
    (hRow : pairActive leftFn rightFn (r / σ) (r % σ) →
      let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
      let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
      Deq2DRowState (alphaTwoDeqBlkBase hdrBase v.length w.length σ r) v.length w.length
        (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn (r / σ)) i j
        (x.mem (hdrBase + 12 + r)) (x.mem (hdrBase + 12 + σ * σ + r)) x.mem)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize v.length w.length σ + 8)) :
    let m := v.length
    let n := w.length
    let p := r / σ
    let a := r % σ
    let blk := alphaTwoDeqBlkBase hdrBase m n σ r
    let lo := max (leftFn p).lower (rightFn a).lower
    let hi' := min (leftFn p).upper (rightFn a).upper
    let candVal := if lo ≤ hi' then
      1 + rectWindowMax (alphaDP v w σ leftFn rightFn p) (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j
      else 0
    ∃ y T, ExecWithin width alphaTwoDeqStepCode x y T ∧
      T + 16 * (colDeqPot blk m n y.mem +
          (y.mem (hdrBase + 12 + σ * σ + r) - y.mem (hdrBase + 12 + r))) ≤
        16 * (colDeqPot blk m n x.mem +
          (x.mem (hdrBase + 12 + σ * σ + r) - x.mem (hdrBase + 12 + r))) + 270 ∧
      y.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ (r + 1) ∧
      y.regs dqExtra1 = r + 1 ∧ y.regs dqFlag = σ * σ ∧
      y.mem (hdrBase + 9) = (r + 1) / σ ∧ y.mem (hdrBase + 10) = (r + 1) % σ ∧
      (pairActive leftFn rightFn p a →
        Deq2DColsState blk m n (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn p) i (j + 1) y.mem ∧
        Deq2DRowState blk m n (lo + 1) (hi' + 1) (lo + 1) (hi' + 1)
          (alphaDP v w σ leftFn rightFn p) i (j + 1)
          (y.mem (hdrBase + 12 + r)) (y.mem (hdrBase + 12 + σ * σ + r)) y.mem) ∧
      (a = v[i]'hi → y.mem (hdrBase + 8) = max (x.mem (hdrBase + 8)) candVal) ∧
      (a ≠ v[i]'hi → y.mem (hdrBase + 8) = x.mem (hdrBase + 8)) ∧
      (∀ addr, addr ≠ hdrBase + 8 → addr ≠ hdrBase + 9 → addr ≠ hdrBase + 10 →
        addr ≠ hdrBase + 12 + r → addr ≠ hdrBase + 12 + σ * σ + r →
        addr ∉ (Block.mk (blk + m * n) (2 * m * n + 5 * n)).footprint → y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 →
        reg ≠ dqU2 → reg ≠ dqRHead → reg ≠ dqRTail → reg ≠ dqExtra1 → y.regs reg = x.regs reg) := by
  intro m n p a blk lo hi' candVal
  change Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8) at hFit
  have hmn1 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hp_lt : p < σ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ha_lt : a < σ := Nat.mod_lt r hσ
  have hr_eq : p * σ + a = r := by have := Nat.div_add_mod r σ; rw [Nat.mul_comm]; exact this
  have hlv := hleftV p hp_lt
  have hrv := hrightV a ha_lt
  have hD_le : (r + 1) * deq2DSize m n ≤ (σ * σ) * deq2DSize m n := Nat.mul_le_mul_right _ hr
  have hD_mul : r * deq2DSize m n + deq2DSize m n = (r + 1) * deq2DSize m n := by ring
  have hD1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n := Nat.le_mul_of_pos_left _ (by omega)
  have hFblk : Fits width (blk + deq2DSize m n + 8) := hFit.of_le (by
    unfold blk alphaTwoDeqBlkBase alphaTwoDeqTotalSize; omega)
  have hFhdr : Fits width (hdrBase + 12 + 2 * (σ * σ)) := hFit.of_le (by
    unfold alphaTwoDeqTotalSize; omega)
  have hFl : Fits width (leftBase + (p + p) + 1) := hFit.of_le (by
    have := hRO.hdleft; unfold alphaTwoDeqTotalSize; omega)
  have hFr : Fits width (rightBase + (a + a) + 1) := hFit.of_le (by
    have := hRO.hdright; unfold alphaTwoDeqTotalSize; omega)
  have hFvaddr : Fits width (vBase + i) := hFit.of_le (by
    have := hRO.hdv; unfold alphaTwoDeqTotalSize; omega)
  have hFll : Fits width (leftFn p).lower := hFit.of_le (by
    have := hlv.1; have := hlv.2; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFlu : Fits width (leftFn p).upper := hFit.of_le (by
    have := hlv.2; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFrl : Fits width (rightFn a).lower := hFit.of_le (by
    have := hrv.1; have := hrv.2; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFru : Fits width (rightFn a).upper := hFit.of_le (by
    have := hrv.2; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFlo1 : Fits width (lo + 1) := hFit.of_le (by
    have := hlv.1; have := hlv.2; have := hrv.1; have := hrv.2
    dsimp [lo]; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFhi1 : Fits width (hi' + 1) := hFit.of_le (by
    have := hlv.2; have :=
      hrv.2; dsimp [hi']; simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFsig : Fits width σ := hFhdr.of_le (by have := Nat.le_mul_self σ; omega)
  have hFp : Fits width p := hFsig.of_le (by omega)
  have hFa : Fits width a := hFsig.of_le (by omega)
  have hm_ll : x.mem (leftBase + (p + p)) = (leftFn p).lower := by
    rw [show leftBase + (p + p) = leftBase + 2 * p by omega]; exact (hRO.hleft p hp_lt).1
  have hm_lu : x.mem (leftBase + (p + p) + 1) = (leftFn p).upper := by
    rw [show leftBase + (p + p) + 1 = leftBase + 2 * p + 1 by omega]; exact (hRO.hleft p hp_lt).2
  have hm_rl : x.mem (rightBase + (a + a)) = (rightFn a).lower := by
    rw [show rightBase + (a + a) = rightBase + 2 * a by omega]; exact (hRO.hright a ha_lt).1
  have hm_ru : x.mem (rightBase + (a + a) + 1) = (rightFn a).upper := by
    rw [show rightBase + (a + a) + 1 = rightBase + 2 * a + 1 by omega]; exact (hRO.hright a ha_lt).2
  have hp1 : ∃ s1, ExecWithin (B := .standard) width
        (.seq (.seq (ram[ dqS0 ← #9; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ])
            (ram[ dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]))
          (ram[
            dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
            dqL1 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0 ])) x s1 11 ∧
      s1.mem = x.mem ∧ s1.regs dqL1 = (leftFn p).lower ∧ s1.regs dqU1 = (leftFn p).upper ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
        s1.regs reg = x.regs reg) := by
    have ha1a : ExecWithin (B := .standard) width (ram[
        dqS0 ← #9; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ]) x
        (((x.set dqS0 9).set dqS0 (hdrBase + 9)).set dqS1 p) 3 := by wram_exec [hT, hCurP]
    let sa := ((x.set dqS0 9).set dqS0 (hdrBase + 9)).set dqS1 p
    have ha1b : ExecWithin (B := .standard) width (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]) sa
        (((sa.set dqS0 3).set dqS0 (hdrBase + 3)).set dqS0 leftBase) 3 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from by exact hT,
        show sa.mem (hdrBase + 3) = leftBase from hRO.hhdr.2.2.2.1]
    let sb := ((sa.set dqS0 3).set dqS0 (hdrBase + 3)).set dqS0 leftBase
    have hFlp : Fits width (leftBase + (p + p) + 1) := hFit.of_le (by
      have := hRO.hdleft; unfold alphaTwoDeqTotalSize; omega)
    have hb1 : ExecWithin (B := .standard) width (ram[
        dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
        dqL1 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0 ]) sb
        (((((sb.set dqS1 (p + p)).set dqS0 (leftBase + (p + p))).set
          dqL1 (leftFn p).lower).set dqS0 (leftBase + (p + p) + 1)).set
          dqU1 (leftFn p).upper) 5 := by
      wram_exec [show sb.regs dqS1 = p from rfl,
        show sb.regs dqS0 = leftBase from rfl,
        show sb.mem (leftBase + (p + p)) = (leftFn p).lower from hm_ll,
        show sb.regs dqOne = 1 from by exact hC.hone,
        show sb.mem (leftBase + (p + p) + 1) = (leftFn p).upper from hm_lu]
    exact ⟨_, ((ha1a.seq ha1b).seq hb1).mono (by omega), rfl,
      rfl, by simp [Data.set],
      fun reg h0 h1 hl hu ↦ by simp [sb, sa, Data.set, h0, h1, hl, hu]⟩
  obtain ⟨s1, hs1, hs1mem, hs1L1, hs1U1, hs1Keep⟩ := hp1
  have hp2 : ∃ s2, ExecWithin (B := .standard) width
        (.seq (.seq (ram[ dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ])
            (ram[ dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]))
          (ram[
            dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
            dqL2 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU2 ← *dqS0 ])) s1 s2 11 ∧
      s2.mem = x.mem ∧ s2.regs dqL1 = (leftFn p).lower ∧ s2.regs dqU1 = (leftFn p).upper ∧
      s2.regs dqL2 = (rightFn a).lower ∧ s2.regs dqU2 = (rightFn a).upper ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
        reg ≠ dqL2 → reg ≠ dqU2 → s2.regs reg = x.regs reg) := by
    have ha2a : ExecWithin (B := .standard) width (ram[
        dqS0 ← #10; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0 ]) s1
        (((s1.set dqS0 10).set dqS0 (hdrBase + 10)).set dqS1 a) 3 := by
      wram_exec [(hs1Keep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hT,
        hs1mem.symm ▸ hCurA]
    let sa := ((s1.set dqS0 10).set dqS0 (hdrBase + 10)).set dqS1 a
    have ha2b : ExecWithin (B := .standard) width (ram[
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0 ]) sa
        (((sa.set dqS0 4).set dqS0 (hdrBase + 4)).set dqS0 rightBase) 3 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from by
          simp only [sa, Data.set, Function.update_of_ne (by decide : dqExtra0 ≠ dqS1),
            Function.update_of_ne (by decide : dqExtra0 ≠ dqS0)]
          exact (hs1Keep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hT,
        show sa.mem (hdrBase + 4) = rightBase from hs1mem.symm ▸ hRO.hhdr.2.2.2.2.1]
    let sb := ((sa.set dqS0 4).set dqS0 (hdrBase + 4)).set dqS0 rightBase
    have hFrp : Fits width (rightBase + (a + a) + 1) := hFit.of_le (by
      have := hRO.hdright; unfold alphaTwoDeqTotalSize; omega)
    have hb2 : ExecWithin (B := .standard) width (ram[
        dqS1 ← dqS1 + dqS1; dqS0 ← dqS0 + dqS1;
        dqL2 ← *dqS0; dqS0 ← dqS0 + dqOne; dqU2 ← *dqS0 ]) sb
        (((((sb.set dqS1 (a + a)).set dqS0 (rightBase + (a + a))).set
          dqL2 (rightFn a).lower).set dqS0 (rightBase + (a + a) + 1)).set
          dqU2 (rightFn a).upper) 5 := by
      wram_exec [show sb.regs dqS1 = a from rfl,
        show sb.regs dqS0 = rightBase from rfl,
        show sb.mem (rightBase + (a + a)) = (rightFn a).lower from hs1mem.symm ▸ hm_rl,
        show sb.regs dqOne = 1 from by
          simp only [sb, sa, Data.set, Function.update_of_ne (by decide : dqOne ≠ dqS0),
            Function.update_of_ne (by decide : dqOne ≠ dqS1)]
          exact (hs1Keep dqOne (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
        show sb.mem (rightBase + (a + a) + 1) = (rightFn a).upper from hs1mem.symm ▸ hm_ru]
    have hkeep : ∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL2 → reg ≠ dqU2 →
        (((((sb.set dqS1 (a + a)).set dqS0 (rightBase + (a + a))).set
          dqL2 (rightFn a).lower).set dqS0 (rightBase + (a + a) + 1)).set
          dqU2 (rightFn a).upper).regs reg = s1.regs reg :=
      fun reg h0 h1 hl2 hu2 ↦ by simp [sb, sa, Data.set, h0, h1, hl2, hu2]
    exact ⟨_, ((ha2a.seq ha2b).seq hb2).mono (by omega), hs1mem,
      (hkeep dqL1 (by decide) (by decide) (by decide) (by decide)).trans hs1L1,
      (hkeep dqU1 (by decide) (by decide) (by decide) (by decide)).trans hs1U1,
      rfl, by simp [Data.set],
      fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ (hkeep reg h0 h1 hl2 hu2).trans (hs1Keep reg h0 h1 hl1 hu1)⟩
  obtain ⟨s2, hs2, hs2mem, hs2L1, hs2U1, hs2L2, hs2U2, hs2Keep⟩ := hp2
  have hs2Zero : s2.regs dqZero = 0 :=
    (hs2Keep dqZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hC.hzero
  have hbrLo : ∃ s3, ExecWithin (B := .standard) width
        (.branch (.lt dqL1 dqL2) (ram[ dqL1 ← dqL2 ]) (ram[ dqS0 ← dqZero ])) s2 s3 3 ∧
      s3.mem = x.mem ∧ s3.regs dqL1 = lo ∧ s3.regs dqU1 = (leftFn p).upper ∧
      s3.regs dqU2 = (rightFn a).upper ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
        reg ≠ dqL2 → reg ≠ dqU2 → s3.regs reg = x.regs reg) := by
    by_cases hlt : (leftFn p).lower < (rightFn a).lower
    · have hc : (Cond.lt dqL1 dqL2).Holds s2 := by rw [Cond.holds_lt, hs2L1, hs2L2]; exact hlt
      have hmv : ExecWithin (B := .standard) width (ram[ dqL1 ← dqL2 ]) s2
          (s2.set dqL1 (rightFn a).lower) 1 := by wram_exec [hs2L2]
      refine ⟨s2.set dqL1 (rightFn a).lower, (ExecWithin.branch_pos hc hmv).mono (by omega),
        hs2mem, by simp [Data.set, lo]; omega, by exact hs2U1,
        by exact hs2U2,
        fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ by
          simp only [Data.set, Function.update_of_ne hl1]
          exact hs2Keep reg h0 h1 hl1 hu1 hl2 hu2⟩
    · have hc : ¬(Cond.lt dqL1 dqL2).Holds s2 := by rw [Cond.holds_lt, hs2L1, hs2L2]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s2 (s2.set dqS0 0) 1 := by
        wram_exec [hs2Zero]
      refine ⟨s2.set dqS0 0, (ExecWithin.branch_neg hc hnp).mono (by omega), hs2mem,
        by change s2.regs dqL1 = lo; rw [hs2L1]; dsimp only [lo]; omega, hs2U1,
        hs2U2,
        fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ by
          simp only [Data.set, Function.update_of_ne h0]
          exact hs2Keep reg h0 h1 hl1 hu1 hl2 hu2⟩
  obtain ⟨s3, hs3, hs3mem, hs3L1, hs3U1, hs3U2, hs3Keep⟩ := hbrLo
  have hs3Zero : s3.regs dqZero = 0 :=
    (hs3Keep dqZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hC.hzero
  have hbrHi : ∃ s4, ExecWithin (B := .standard) width
        (.branch (.lt dqU2 dqU1) (ram[ dqU1 ← dqU2 ]) (ram[ dqS0 ← dqZero ])) s3 s4 3 ∧
      s4.mem = x.mem ∧ s4.regs dqL1 = lo ∧ s4.regs dqU1 = hi' ∧
      (∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
        reg ≠ dqL2 → reg ≠ dqU2 → s4.regs reg = x.regs reg) := by
    by_cases hlt : (rightFn a).upper < (leftFn p).upper
    · have hc : (Cond.lt dqU2 dqU1).Holds s3 := by rw [Cond.holds_lt, hs3U2, hs3U1]; exact hlt
      have hmv : ExecWithin (B := .standard) width (ram[ dqU1 ← dqU2 ]) s3
          (s3.set dqU1 (rightFn a).upper) 1 := by wram_exec [hs3U2]
      refine ⟨s3.set dqU1 (rightFn a).upper, (ExecWithin.branch_pos hc hmv).mono (by omega),
        hs3mem, by exact hs3L1, by simp [Data.set, hi']; omega,
        fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ by
          simp only [Data.set, Function.update_of_ne hu1]
          exact hs3Keep reg h0 h1 hl1 hu1 hl2 hu2⟩
    · have hc : ¬(Cond.lt dqU2 dqU1).Holds s3 := by rw [Cond.holds_lt, hs3U2, hs3U1]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s3 (s3.set dqS0 0) 1 := by
        wram_exec [hs3Zero]
      refine ⟨s3.set dqS0 0, (ExecWithin.branch_neg hc hnp).mono (by omega), hs3mem,
        hs3L1, by change s3.regs dqU1 = hi'; rw [hs3U1]; dsimp only [hi']; omega,
        fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ by
          simp only [Data.set, Function.update_of_ne h0]
          exact hs3Keep reg h0 h1 hl1 hu1 hl2 hu2⟩
  obtain ⟨s4, hs4, hs4mem, hs4L1, hs4U1, hs4Keep⟩ := hbrHi
  have hs4C : DeqConstEnv s4 :=
    ⟨(hs4Keep dqZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hC.hzero,
     (hs4Keep dqOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hC.hone,
     (hs4Keep dqTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hC.htwo⟩
  have hbrMain : ∃ s5 Tm, ExecWithin (B := .standard) width
        (.branch (.lt dqU1 dqL1)
          (ram[ dqS0 ← dqZero ])
          (.seq (ram[ dqL1 ← dqL1 + dqOne; dqL2 ← dqL1; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ])
            (.seq (ram[ dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ])
              (.seq (ram[ dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                  dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ])
                (.seq deq2DColStepCode
                  (.seq deq2DRowStepCode
                    (.seq (ram[ dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ])
                      (.seq (ram[ dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                          dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ])
                        (.seq (ram[ dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
                            dqS1 ← #10; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1 ])
                          (.branch (.eq dqS1 dqS0)
                            (.seq (ram[ dqVal ← dqRes + dqOne;
                                dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqKey ← *dqS0 ])
                              (.branch (.lt dqKey dqVal)
                                (ram[ *dqS0 ← dqVal ])
                                (ram[ dqS1 ← dqZero ])))
                            (ram[ dqS0 ← dqZero ]))))))))))) s4 s5 Tm ∧
      Tm + 16 * (colDeqPot blk m n s5.mem +
          (s5.mem (hdrBase + 12 + σ * σ + r) - s5.mem (hdrBase + 12 + r))) ≤
        16 * (colDeqPot blk m n x.mem +
          (x.mem (hdrBase + 12 + σ * σ + r) - x.mem (hdrBase + 12 + r))) + 220 ∧
      (pairActive leftFn rightFn p a →
        Deq2DColsState blk m n (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn p) i (j +
          1) s5.mem ∧
        Deq2DRowState blk m n (lo + 1) (hi' + 1) (lo + 1) (hi' + 1)
          (alphaDP v w σ leftFn rightFn p) i (j + 1)
          (s5.mem (hdrBase + 12 + r)) (s5.mem (hdrBase + 12 + σ * σ + r)) s5.mem) ∧
      (a = v[i]'hi → s5.mem (hdrBase + 8) = max (x.mem (hdrBase + 8)) candVal) ∧
      (a ≠ v[i]'hi → s5.mem (hdrBase + 8) = x.mem (hdrBase + 8)) ∧
      (∀ addr, addr ≠ hdrBase + 8 → addr ≠ hdrBase + 12 + r → addr ≠ hdrBase + 12 + σ * σ + r →
        addr ∉ (Block.mk (blk + m * n) (2 * m * n + 5 * n)).footprint → s5.mem addr = x.mem addr) ∧
      DeqConstEnv s5 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 → reg ≠ dqU2 →
        reg ≠ dqRHead → reg ≠ dqRTail → s5.regs reg = x.regs reg) := by
    by_cases hlt : hi' < lo
    · have hc : (Cond.lt dqU1 dqL1).Holds s4 := by rw [Cond.holds_lt, hs4U1, hs4L1]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s4 (s4.set dqS0 0) 1 := by
        wram_exec [hs4C.hzero]
      have hcand0 : candVal = 0 := by dsimp [candVal]; rw [ite_eq_right (by omega)]
      refine ⟨s4.set dqS0 0, 3, (ExecWithin.branch_pos hc hnp).mono (by omega),
        by change 3 + 16 * (colDeqPot blk m n s4.mem +
            (s4.mem (hdrBase + 12 + σ * σ + r) - s4.mem (hdrBase + 12 + r))) ≤ _
           rw [hs4mem]; omega,
        fun hact ↦ by unfold pairActive at hact; dsimp only [lo, hi'] at hlt; omega,
        fun _ ↦ by change s4.mem _ = _; rw [hs4mem, hcand0]; omega,
        fun _ ↦ hs4mem ▸ rfl, fun _ _ _ _ _ ↦ hs4mem ▸ rfl,
        ⟨by exact hs4C.hzero,
         by exact hs4C.hone,
         by exact hs4C.htwo⟩,
        fun reg hreg hl1 hu1 hl2 hu2 _ _ ↦ by
          have h0 : reg ≠ dqS0 := Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega)
          have h1 : reg ≠ dqS1 := Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne h0]
          exact hs4Keep reg h0 h1 hl1 hu1 hl2 hu2⟩
    · have hc : ¬(Cond.lt dqU1 dqL1).Holds s4 := by rw [Cond.holds_lt, hs4U1, hs4L1]; exact hlt
      have hact : pairActive leftFn rightFn p a := by
        unfold pairActive; dsimp [lo, hi'] at hlt; omega
      have hCols_r := hCols hact
      have hRow_r := hRow hact
      have ha1 : ExecWithin (B := .standard) width (ram[
          dqL1 ← dqL1 + dqOne; dqL2 ← dqL1; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ]) s4
          ((((s4.set dqL1 (lo + 1)).set dqL2 (lo + 1)).set dqU1 (hi' + 1)).set dqU2 (hi' +
            1)) 4 := by
        wram_exec [hs4L1, hs4C.hone, hs4U1]
      let sa := (((s4.set dqL1 (lo + 1)).set dqL2 (lo + 1)).set dqU1 (hi' + 1)).set dqU2 (hi' + 1)
      have hsaKeep : ∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
          reg ≠ dqL2 → reg ≠ dqU2 → sa.regs reg = x.regs reg :=
        fun reg h0 h1 hl1 hu1 hl2 hu2 ↦ by
          simp only [sa, Data.set, Function.update_of_ne hu2, Function.update_of_ne hu1,
            Function.update_of_ne hl2, Function.update_of_ne hl1]
          exact hs4Keep reg h0 h1 hl1 hu1 hl2 hu2
      have ha2 : ExecWithin (B := .standard) width (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
          dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ]) sa
          (((((sa.set dqS0 5).set dqS0 (hdrBase + 5)).set dqS0 (hdrBase + 12)).set
            dqS0 (hdrBase + 12 + r)).set dqRHead (x.mem (hdrBase + 12 + r))) 5 := by
        wram_exec [(hsaKeep dqExtra0 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hT,
          show sa.mem (hdrBase + 5) = hdrBase + 12 from hs4mem.symm ▸ hRO.hhdr.2.2.2.2.2.1,
          (hsaKeep dqExtra1 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hE,
          show sa.mem (hdrBase + 12 + r) = x.mem (hdrBase + 12 + r) from congrFun hs4mem _]
      let sb := ((((sa.set dqS0 5).set dqS0 (hdrBase + 5)).set dqS0 (hdrBase + 12)).set
        dqS0 (hdrBase + 12 + r)).set dqRHead (x.mem (hdrBase + 12 + r))
      have ha3 : ExecWithin (B := .standard) width (ram[
          dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
          dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ]) sb
          (((((sb.set dqS0 6).set dqS0 (hdrBase + 6)).set dqS0 (hdrBase + 12 + σ * σ)).set
            dqS0 (hdrBase + 12 + σ * σ + r)).set dqRTail (x.mem (hdrBase + 12 + σ * σ + r))) 5 := by
        wram_exec [show sb.regs dqExtra0 = hdrBase from by
            simp only [sb, Data.set, Function.update_of_ne (by decide : dqExtra0 ≠ dqRHead),
              Function.update_of_ne (by decide : dqExtra0 ≠ dqS0)]
            exact (hsaKeep dqExtra0 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hT,
          show sb.mem (hdrBase + 6) = hdrBase + 12 + σ * σ from
            hs4mem.symm ▸ hRO.hhdr.2.2.2.2.2.2.1,
          show sb.regs dqExtra1 = r from by
            simp only [sb, Data.set, Function.update_of_ne (by decide : dqExtra1 ≠ dqRHead),
              Function.update_of_ne (by decide : dqExtra1 ≠ dqS0)]
            exact (hsaKeep dqExtra1 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hE,
          show sb.mem (hdrBase + 12 + σ * σ + r) = x.mem (hdrBase + 12 + σ * σ + r) from
            congrFun hs4mem _]
      let sc := ((((sb.set dqS0 6).set dqS0 (hdrBase + 6)).set dqS0 (hdrBase + 12 + σ * σ)).set
        dqS0 (hdrBase + 12 + σ * σ + r)).set dqRTail (x.mem (hdrBase + 12 + σ * σ + r))
      have hscKeep : ∀ reg : Fin 30, reg ≠ dqS0 → reg ≠ dqS1 → reg ≠ dqL1 → reg ≠ dqU1 →
          reg ≠ dqL2 → reg ≠ dqU2 → reg ≠ dqRHead → reg ≠ dqRTail → sc.regs reg = x.regs reg :=
        fun reg h0 h1 hl1 hu1 hl2 hu2 hrh hrt ↦ by
          simp only [sc, sb, Data.set, Function.update_of_ne hrt, Function.update_of_ne hrh,
            Function.update_of_ne h0]
          exact hsaKeep reg h0 h1 hl1 hu1 hl2 hu2
      have hscC : DeqConstEnv sc :=
        ⟨(hscKeep dqZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hC.hzero,
         (hscKeep dqOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hC.hone,
         (hscKeep dqTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hC.htwo⟩
      have hFitM : ∀ row < i, Fits width (alphaDP v w σ leftFn rightFn p row j) := fun row _ ↦
        hFit.of_le (by
          have := alphaDP_le_length (v := v) (w := w) (σ := σ) (leftFn := leftFn)
            (rightFn := rightFn) p row j
          have h1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hσ hσ)
          have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
          have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
          simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
      have hFitCM : ∀ col < j, Fits width (windowMax1D (fun row ↦
          alphaDP v w σ leftFn rightFn p row col) (i - (hi' + 1)) (i + 1 - (lo + 1))) :=
        fun col _ ↦ hFit.of_le (by
          have hle : windowMax1D (fun row ↦ alphaDP v w σ leftFn rightFn p row col)
              (i - (hi' + 1)) (i + 1 - (lo + 1)) ≤ m := by
            simp only [windowMax1D_eq]; exact Finset.sup_le fun row _ ↦ alphaDP_le_length p row col
          have h1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hσ hσ)
          have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
          have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
          simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
      have hscmem : sc.mem = x.mem := hs4mem
      obtain ⟨sd, Tc, hsd, hpotC, hsdCols, hsdModC, hsdC, hsdHi⟩ := exec_deq2DColStep
        (base := blk) (m := m) (n := n) (l₁ := lo + 1) (u₁ := hi' + 1)
        (M := alphaDP v w σ leftFn rightFn p) (i := i) (j := j)
        (Nat.succ_pos lo) (by dsimp [lo, hi'] at hlt ⊢; omega) hi hj hscC
        ((hscKeep dqBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hBase)
        ((hscKeep dqM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hM)
        ((hscKeep dqN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hN)
        (rfl)
        (rfl)
        ((hscKeep dqI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hI)
        ((hscKeep dqJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hJ)
        (fun row hrow ↦ by
          rw [hscmem]
          have hm := hMat p hp_lt a ha_lt row (by omega) j hj
          rw [hr_eq, ite_eq_left (Or.inl hrow)] at hm; exact hm.symm)
        (hscmem.symm ▸ hCols_r) hFblk hFitM
      have hsdModC_x : Modifies (Block.mk (blk + m * n) (2 * m * n + 3 * n)).footprint x.mem
          sd.mem := hscmem ▸ hsdModC
      have hsdRow : Deq2DRowState blk m n (lo + 1) (hi' + 1) (lo + 1) (hi' + 1)
          (alphaDP v w σ leftFn rightFn p) i j
          (x.mem (hdrBase + 12 + r)) (x.mem (hdrBase + 12 + σ * σ + r)) sd.mem :=
        hRow_r.of_mem_eq (by omega) (by omega) fun addr h1 _ ↦
          hsdModC_x addr (by
            have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
            simp only [Block.mem_footprint, Block.Owns]; omega)
      obtain ⟨se, Tr, hse, hpotR, hseRes, hseRow, hseModR, hseC, hseHi⟩ := exec_deq2DRowStep
        (base := blk) (m := m) (n := n) (l₁ := lo + 1) (u₁ := hi' + 1) (l₂ := lo + 1)
        (u₂ := hi' + 1) (M := alphaDP v w σ leftFn rightFn p) (i := i) (j := j)
        (rHead := x.mem (hdrBase + 12 + r)) (rTail := x.mem (hdrBase + 12 + σ * σ + r))
        (Nat.succ_pos lo) (by dsimp [lo, hi'] at hlt ⊢; omega) hi hj hsdC
        ((hsdHi dqBase (by decide)).trans ((hscKeep dqBase (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBase))
        ((hsdHi dqM (by decide)).trans ((hscKeep dqM (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM))
        ((hsdHi dqN (by decide)).trans ((hscKeep dqN (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN))
        ((hsdHi dqL2 (by decide)).trans
          (rfl))
        ((hsdHi dqU2 (by decide)).trans
          (rfl))
        ((hsdHi dqJ (by decide)).trans ((hscKeep dqJ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ))
        ((hsdHi dqRHead (by decide)).trans
          (rfl))
        ((hsdHi dqRTail (by decide)).trans (by simp [sc, Data.set]))
        (fun c hc ↦ hsdCols.colMax_eq (by omega)) hsdRow hFblk hFitCM
      have hseMod_blk : Modifies (Block.mk (blk + m * n) (2 * m * n + 5 * n)).footprint x.mem
          se.mem := fun addr ha' ↦ by
        have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
        have h1 : addr ∉ (Block.mk (blk + 3 * m * n + 3 * n) (2 * n)).footprint := fun hm ↦
          ha' (by simp only [Block.mem_footprint, Block.Owns] at hm ⊢; omega)
        have h2 : addr ∉ (Block.mk (blk + m * n) (2 * m * n + 3 * n)).footprint := fun hm ↦
          ha' (by simp only [Block.mem_footprint, Block.Owns] at hm ⊢; omega)
        exact (hseModR addr h1).trans (hsdModC_x addr h2)
      have hseRO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn
          se.mem :=
        hRO.of_mut fun addr hlt' ↦ hseMod_blk addr (by
          simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)
      have hseReg : ∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 →
          reg ≠ dqU2 → reg ≠ dqRHead → reg ≠ dqRTail → se.regs reg = x.regs reg :=
        fun reg hreg hl1 hu1 hl2 hu2 hrh hrt ↦
          (hseHi reg hreg hrh hrt).trans ((hsdHi reg hreg).trans
            (hscKeep reg (Fin.ne_of_val_ne (by change reg.1 ≠ 11; omega))
              (Fin.ne_of_val_ne (by change reg.1 ≠ 12; omega)) hl1 hu1 hl2 hu2 hrh hrt))
      have hseT : se.regs dqExtra0 = hdrBase :=
        (hseReg dqExtra0 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hT
      have hseE : se.regs dqExtra1 = r :=
        (hseReg dqExtra1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hE
      have hseV : se.regs dqVBase = vBase :=
        (hseReg dqVBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hVB
      have hseI : se.regs dqI = i :=
        (hseReg dqI (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hI
      set rH' := se.regs dqRHead with hrH'_eq
      set rT' := se.regs dqRTail with hrT'_eq
      have hcand_eq : candVal = 1 + rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j := by
        dsimp [candVal]; rw [ite_eq_left (by omega)]
      have hres_le : rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j ≤ m :=
        (rectWindowMax_le_iff (Nat.succ_pos lo) (by dsimp [lo, hi'] at hlt ⊢; omega)
          (Nat.succ_pos lo) (by dsimp [lo, hi'] at hlt ⊢; omega)).mpr
          fun row col _ _ _ _ ↦ alphaDP_le_length p row col
      have hFcand : Fits width (rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j + 1) := hFit.of_le (by
        have h1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hσ hσ)
        have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
        have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
        simp only [alphaTwoDeqTotalSize, deq2DSize_eq] at *; omega)
      have hse10 : se.mem (hdrBase + 10) = a := by
        rw [hseMod_blk _ (by
          simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)]
        exact hCurA
      have hse8 : se.mem (hdrBase + 8) = x.mem (hdrBase + 8) :=
        hseMod_blk _ (by
          simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)
      obtain ⟨s5, hs5, hs5eq, hs5ne, hs5C, hs5Reg_se⟩ := exec_alphaTwoDeqSaveCand
        (vBase := vBase) (hdrBase := hdrBase) (σ := σ) (i := i) (r := r) (a := a)
        (vi := v[i]'hi) (rH' := rH') (rT' := rT') hr (by have := hRO.hdv; omega)
        hseC hseT hseE hseV hseI hseRes hrH'_eq.symm hrT'_eq.symm
        hseRO.hhdr.2.2.2.2.2.1 hseRO.hhdr.2.2.2.2.2.2.1 (hseRO.hv i hi) hse10
        (hFit.of_le (by unfold alphaTwoDeqTotalSize; omega)) hFcand
      have hs5Reg : ∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 →
          reg ≠ dqU2 → reg ≠ dqRHead → reg ≠ dqRTail → s5.regs reg = x.regs reg :=
        fun reg hreg hl1 hu1 hl2 hu2 hrh hrt ↦
          (hs5Reg_se reg hreg).trans (hseReg reg hreg hl1 hu1 hl2 hu2 hrh hrt)
      let sgMem := Function.update (Function.update se.mem (hdrBase + 12 + r) rH')
        (hdrBase + 12 + σ * σ + r) rT'
      have hs5mem_other : ∀ addr, addr ≠ hdrBase + 8 → s5.mem addr = sgMem addr := fun addr h8 ↦ by
        by_cases hav : a = v[i]'hi
        · rw [hs5eq hav, Function.update_of_ne h8]
        · rw [hs5ne hav]
      have hs5_blk : ∀ addr, blk + m * n ≤ addr → addr < blk + deq2DSize m n →
          s5.mem addr = se.mem addr := fun addr h1 h2 ↦ by
        rw [hs5mem_other addr (by unfold blk alphaTwoDeqBlkBase at h1; omega)]
        dsimp only [sgMem]
        rw [Function.update_of_ne (by unfold blk alphaTwoDeqBlkBase at h1; omega),
          Function.update_of_ne (by unfold blk alphaTwoDeqBlkBase at h1; omega)]
      have hs5_rH : s5.mem (hdrBase + 12 + r) = rH' := by
        rw [hs5mem_other _ (by omega)]; dsimp only [sgMem]
        rw [Function.update_of_ne (by omega), Function.update_self]
      have hs5_rT : s5.mem (hdrBase + 12 + σ * σ + r) = rT' := by
        rw [hs5mem_other _ (by omega)]; dsimp only [sgMem]; rw [Function.update_self]
      have h3mn' : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
      have hs5_colPot : colDeqPot blk m n s5.mem = colDeqPot blk m n sd.mem :=
        colDeqPot_of_mem_eq fun addr h1 h2 ↦ by
          rw [hs5_blk addr (by omega) (by simp only [deq2DSize_eq]; omega),
            hseModR addr (by simp only [Block.mem_footprint, Block.Owns]; omega)]
      refine ⟨s5, 4 + 5 + 5 + Tc + Tr + 24 + 2,
        (ExecWithin.branch_neg hc (ha1.seq (ha2.seq (ha3.seq (hsd.seq (hse.seq hs5)))))).mono
          (by omega),
        by rw [hs5_colPot, hs5_rH, hs5_rT, hrH'_eq, hrT'_eq]; rw [hscmem] at hpotC; omega,
        fun _ ↦ ⟨hsdCols.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
            (hs5_blk addr h1 (by simp only [deq2DSize_eq]; omega)).trans
              (hseModR addr (by simp only [Block.mem_footprint, Block.Owns]; omega)),
          by rw [hs5_rH, hs5_rT]; exact hseRow.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
            hs5_blk addr (by omega) (by simp only [deq2DSize_eq]; omega)⟩,
        fun hav ↦ by rw [hs5eq hav, Function.update_self, hse8, ← hcand_eq],
        fun hav ↦ by
          rw [hs5ne hav]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hse8],
        fun addr h8 hr1 hr2 hblk ↦ by
          rw [hs5mem_other addr h8]; dsimp only [sgMem]
          rw [Function.update_of_ne hr2, Function.update_of_ne hr1]
          exact hseMod_blk addr hblk,
        hs5C, hs5Reg⟩
  obtain ⟨s5, Tm, hs5, hpotM, hs5State, hs5CandEq, hs5CandNe, hs5Other, hs5C, hs5Reg⟩ := hbrMain
  have hs5RO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn
      s5.mem :=
    hRO.of_mut fun addr hlt ↦ hs5Other addr (by omega) (by omega) (by omega)
      (by simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)
  have hs5P : s5.mem (hdrBase + 9) = r / σ := by
    rw [hs5Other _ (by omega) (by omega) (by omega)
      (by simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)]
    exact hCurP
  have hs5A : s5.mem (hdrBase + 10) = r % σ := by
    rw [hs5Other _ (by omega) (by omega) (by omega)
      (by simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaTwoDeqBlkBase; omega)]
    exact hCurA
  obtain ⟨y, hy, hyBase, hyE, hyFl, hyP, hyA, hyOther, hyC, hyHi⟩ := exec_alphaTwoDeqAdvance hσ hr
    hs5C
    ((hs5Reg dqExtra0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hT)
    ((hs5Reg dqBase (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hBase)
    ((hs5Reg dqExtra1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hE)
    hs5RO.hhdr.1 hs5RO.hhdr.2.1 hs5RO.hhdr.2.2.1 hs5P hs5A hFit
  have hy_colPot : colDeqPot blk m n y.mem = colDeqPot blk m n s5.mem :=
    colDeqPot_of_mem_eq fun addr h1 _ ↦
      hyOther addr (by unfold blk alphaTwoDeqBlkBase at h1; omega)
        (by unfold blk alphaTwoDeqBlkBase at h1; omega)
  have hy_rH : y.mem (hdrBase + 12 + r) = s5.mem (hdrBase + 12 + r) :=
    hyOther _ (by omega) (by omega)
  have hy_rT : y.mem (hdrBase + 12 + σ * σ + r) = s5.mem (hdrBase + 12 + σ * σ + r) :=
    hyOther _ (by omega) (by omega)
  refine ⟨y, 11 + 11 + 3 + 3 + Tm + 20,
    (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hy))))).mono (by omega),
    by rw [hy_colPot, hy_rH, hy_rT]; omega, hyBase, hyE, hyFl, hyP, hyA,
    fun hact ↦ ⟨(hs5State hact).1.of_mem_eq (by omega) hi (by omega) fun addr h1 _ ↦
        hyOther addr (by unfold blk alphaTwoDeqBlkBase at h1; omega)
          (by unfold blk alphaTwoDeqBlkBase at h1; omega),
      (by rw [hy_rH, hy_rT]
          exact (hs5State hact).2.of_mem_eq (by omega) (by omega) fun addr h1 _ ↦
            hyOther addr (by unfold blk alphaTwoDeqBlkBase at h1; omega)
              (by unfold blk alphaTwoDeqBlkBase at h1; omega))⟩,
    fun hav ↦ by rw [hyOther _ (by omega) (by omega)]; exact hs5CandEq hav,
    fun hav ↦ by rw [hyOther _ (by omega) (by omega)]; exact hs5CandNe hav,
    fun addr h8 h9 h10 hr1 hr2 hblk ↦ (hyOther addr h9 h10).trans (hs5Other addr h8 hr1 hr2 hblk),
    hyC, fun reg hreg hB hl1 hu1 hl2 hu2 hrh hrt hE' ↦
      (hyHi reg hreg hB hE').trans (hs5Reg reg hreg hl1 hu1 hl2 hu2 hrh hrt)⟩

end Papers.arxiv_2304_05270
