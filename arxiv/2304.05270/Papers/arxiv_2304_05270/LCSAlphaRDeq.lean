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
public import Papers.arxiv_2304_05270.LCSAlphaRSparse
public import Papers.arxiv_2304_05270.MaxDeque2DKernels
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Multi-Deque `O(N * σ)` Word-RAM Engine for `LCS-ΣR` and `LCS-ΣL`

Implements the Lemma 4 (`lem:maxdeq`) multi-deque branch of Section 3.3 (`sec:alphc`,
`main.tex:493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`) for
one-sided symbol gap constraints (`LCS-ΣR` and, via string reversal, `LCS-ΣL`), maintaining `σ`
disjoint `MaxDeque2DKernels` blocks in amortized `O(N * σ)` time.

## Main definitions

* `alphaRDeqBlkBase`, `alphaRDeqTotalSize`: contiguous memory layout for `σ` 2D max-deque blocks.
* `AlphaRDeqReadOnly`: read-only memory invariant for `alphaRDeqCode`.
* `alphaRDeqCode`: 30-register standard-basis Word-RAM DP engine running in `O(N * σ)` time.

## Main results

* `exec_alphaRDeq`: exact correctness and amortized `O(N * σ)` time certificate computing
  `matMaxPrefix (alphaRDP v w rightFn) n (m * n)` in `dqAns`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Layout and Invariants -/

/-- Base address of symbol `a`'s 2D max-deque block inside `alphaRDeqCode`. -/
@[expose] public def alphaRDeqBlkBase (hdrBase m n σ a : ℕ) : ℕ :=
  hdrBase + 8 + 2 * σ + a * deq2DSize m n

/-- Total workspace size (header + row deque pointers + `σ` 2D max-deque blocks). -/
@[expose] public def alphaRDeqTotalSize (m n σ : ℕ) : ℕ :=
  8 + 2 * σ + σ * deq2DSize m n

/-- Explicit formula for `alphaRDeqTotalSize`. -/
public theorem alphaRDeqTotalSize_eq (m n σ : ℕ) :
    alphaRDeqTotalSize m n σ = 8 + 2 * σ + σ * deq2DSize m n := rfl

/-- Read-only memory invariant for `alphaRDeqCode`. -/
public structure AlphaRDeqReadOnly (vBase wBase gcBase hdrBase : ℕ)
    (v w : List ℕ) (σ : ℕ) (rightFn : ℕ → GapConstraint) (mem : ℕ → ℕ) : Prop where
  /-- `v[i]` at `vBase + i`. -/
  hv : ∀ i (hi : i < v.length), mem (vBase + i) = v[i]'hi
  /-- `w[j]` at `wBase + j`. -/
  hw : ∀ j (hj : j < w.length), mem (wBase + j) = w[j]'hj
  /-- `rightFn a` lower/upper at `gcBase + 2 * a`, `+ 1`. -/
  hgc : ∀ a < σ,
    mem (gcBase + 2 * a) = (rightFn a).lower ∧ mem (gcBase + 2 * a + 1) = (rightFn a).upper
  /-- 6 read-only header words at `hdrBase + 0..5`. -/
  hhdr : mem hdrBase = σ ∧ mem (hdrBase + 1) = deq2DSize v.length w.length ∧
    mem (hdrBase + 2) = gcBase ∧ mem (hdrBase + 3) = hdrBase + 8 ∧
    mem (hdrBase + 4) = hdrBase + 8 + σ ∧ mem (hdrBase + 5) = hdrBase + 8 + 2 * σ
  /-- Disjointness of `v` from `[hdrBase ..)`. -/
  hdv : vBase + v.length ≤ hdrBase
  /-- Disjointness of `w` from `[hdrBase ..)`. -/
  hdw : wBase + w.length ≤ hdrBase
  /-- Disjointness of `gc` from `[hdrBase ..)`. -/
  hdgc : gcBase + 2 * σ ≤ hdrBase

/-- Preservation of `AlphaRDeqReadOnly` when only addresses `≥ hdrBase + 6` are modified. -/
private theorem AlphaRDeqReadOnly.of_ge6 {vBase wBase gcBase hdrBase : ℕ}
    {v w : List ℕ} {σ : ℕ} {rightFn : ℕ → GapConstraint} {m₁ m₂ : ℕ → ℕ}
    (h : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn m₁)
    (hkeep : ∀ addr, addr < hdrBase + 6 → m₂ addr = m₁ addr) :
    AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn m₂ where
  hv i hi := by rw [hkeep _ (by have := h.hdv; omega)]; exact h.hv i hi
  hw j hj := by rw [hkeep _ (by have := h.hdw; omega)]; exact h.hw j hj
  hgc a ha := ⟨by rw [hkeep _ (by have := h.hdgc; omega)]; exact (h.hgc a ha).1,
    by rw [hkeep _ (by have := h.hdgc; omega)]; exact (h.hgc a ha).2⟩
  hhdr := ⟨by rw [hkeep _ (by omega)]; exact h.hhdr.1,
    by rw [hkeep _ (by omega)]; exact h.hhdr.2.1,
    by rw [hkeep _ (by omega)]; exact h.hhdr.2.2.1,
    by rw [hkeep _ (by omega)]; exact h.hhdr.2.2.2.1,
    by rw [hkeep _ (by omega)]; exact h.hhdr.2.2.2.2.1,
    by rw [hkeep _ (by omega)]; exact h.hhdr.2.2.2.2.2⟩
  hdv := h.hdv
  hdw := h.hdw
  hdgc := h.hdgc

/-- Matrix prefix invariant for `alphaRDeqCode`: every block `a < σ` stores `alphaRDP v w rightFn`
on cells preceding `(i, j)`. -/
private def AlphaRMatPre (hdrBase : ℕ) (v w : List ℕ) (σ : ℕ) (rightFn : ℕ → GapConstraint)
    (i j : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ a < σ, ∀ r < v.length, ∀ c < w.length, (r < i ∨ (r = i ∧ c < j)) →
    mem (alphaRDeqBlkBase hdrBase v.length w.length σ a + r * w.length + c) =
      alphaRDP v w rightFn r c

/-- Total column-deque potential summed over all `a < σ`. -/
private def alphaRColPot (hdrBase m n σ : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.range σ).sum fun a ↦ colDeqPot (alphaRDeqBlkBase hdrBase m n σ a) m n mem

/-- Total row-deque potential summed over all `a < σ`. -/
private def alphaRRowPot (hdrBase σ : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.range σ).sum fun a ↦ mem (hdrBase + 8 + σ + a) - mem (hdrBase + 8 + a)

/-! ## Subroutines -/

/-- Reset `rowH[0..σ-1]` and `rowT[0..σ-1]` to `0` at the start of each row. -/
private def alphaRDeqResetCode : Code .standard 30 :=
  .seq (.seq (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0; dqS0 ← #4 ])
      (ram[
        dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0; dqHead ← *dqExtra0; dqExtra1 ← #0 ]))
    (.loop (.lt dqExtra1 dqHead)
      (ram[
        dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
        dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
        dqExtra1 ← dqExtra1 + dqOne ]))

/-- Single symbol step `a = dqExtra1 < σ` at cell `(i, j)`. -/
private def alphaRDeqStepCode : Code .standard 30 :=
  .seq (.seq (ram[
        dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0;
        dqS1 ← dqExtra1 + dqExtra1; dqS0 ← dqS0 + dqS1 ])
      (ram[ dqL1 ← *dqS0; dqL1 ← dqL1 + dqOne; dqL2 ← dqL1 ]))
    (.seq (.seq (ram[
          dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ])
        (ram[
          dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
          dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ]))
      (.seq (ram[
          dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
          dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ])
        (.seq deq2DColStepCode
          (.seq deq2DRowStepCode
            (.seq (ram[
                dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ])
              (.seq (ram[
                  dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
                  dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ])
                (.seq (ram[ dqS0 ← dqVBase + dqI; dqS0 ← *dqS0 ])
                  (.seq (.branch (.eq dqExtra1 dqS0)
                      (ram[
                        dqVal ← dqRes + dqOne;
                        dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; *dqS0 ← dqVal ])
                      (ram[ dqS0 ← dqZero ]))
                    (ram[
                      dqS0 ← dqExtra0 + dqOne; dqS0 ← *dqS0;
                      dqBase ← dqBase + dqS0; dqExtra1 ← dqExtra1 + dqOne ])))))))))

/-- Cell write-back: compute `val` from `v[i] = w[j]` and `candCell`, update `dqAns`, and write
`val` to `B_a[i * n + j]` for all `a < σ`. -/
private def alphaRDeqWriteCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
      dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ])
    (.seq (.branch (.eq dqS0 dqS1)
        (.seq (ram[ dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ])
          (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS0 ← dqZero ])))
        (ram[ dqVal ← #0 ]))
      (.seq (ram[
          dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0 ])
        (.seq (ram[
            dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
            dqTail ← *dqExtra0; dqExtra1 ← #0 ])
          (.loop (.lt dqExtra1 dqTail)
            (ram[
              dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
              dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ])))))

/-- Single symbol step `a = dqExtra1 < σ` that reloads `dqFlag ← *dqExtra0` (`σ`) at exit
so `.loop (.lt dqExtra1 dqFlag)` has a fresh loop bound on every iteration. -/
private def alphaRDeqStepCode' : Code .standard 30 :=
  .seq alphaRDeqStepCode (ram[ dqFlag ← *dqExtra0 ])

/-- Full `O(N * σ)` multi-deque DP engine for `LCS-ΣR` / `LCS-ΣL` using `dqFlag` as loop limit. -/
public def alphaRDeqMainCode : Code .standard 30 :=
  .seq (ram[ dqI ← #0; dqAns ← #0 ])
    (.loop (.lt dqI dqM)
      (.seq alphaRDeqResetCode
        (.seq (ram[ dqJ ← #0 ])
          (.seq (.loop (.lt dqJ dqN)
              (.seq (ram[
                  dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0;
                  dqFlag ← *dqExtra0; dqExtra1 ← #0 ])
                (.seq (.loop (.lt dqExtra1 dqFlag) alphaRDeqStepCode')
                  (.seq alphaRDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))))
            (ram[ dqI ← dqI + dqOne ])))))

/-! ## Execution Certificates -/

/-- Execution certificate for `alphaRDeqResetCode` (`≤ 7 * σ + 12` instructions). -/
private theorem exec_alphaRDeqReset {hdrBase m n σ width : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = hdrBase)
    (hH : x.mem hdrBase = σ) (hRHB : x.mem (hdrBase + 3) = hdrBase + 8)
    (hRTB : x.mem (hdrBase + 4) = hdrBase + 8 + σ)
    (hFit : Fits width (hdrBase + alphaRDeqTotalSize m n σ + 8)) :
    ∃ y, ExecWithin width alphaRDeqResetCode x y (7 * σ + 12) ∧
      (∀ a < σ, y.mem (hdrBase + 8 + a) = 0 ∧ y.mem (hdrBase + 8 + σ + a) = 0) ∧
      Modifies (Block.mk (hdrBase + 8) (2 * σ)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  have hF : Fits width (hdrBase + 8 + 2 * σ) := hFit.of_le (by unfold alphaRDeqTotalSize; omega)
  have hp1 : ∃ s0, ExecWithin (B := .standard) width
        (.seq (ram[ dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0; dqS0 ← #4 ])
          (ram[ dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0; dqHead ← *dqExtra0; dqExtra1 ← #0 ]))
        x s0 8 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧ s0.regs dqIdxBase = hdrBase + 8 ∧
      s0.regs dqValBase = hdrBase + 8 + σ ∧ s0.regs dqHead = σ ∧ s0.regs dqExtra1 = 0 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → s0.regs r = x.regs r) := by
    have ha : ExecWithin (B := .standard) width (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqIdxBase ← *dqS0;
        dqS0 ← #4 ]) x
        ((((x.set dqS0 3).set dqS0 (hdrBase + 3)).set dqIdxBase (hdrBase + 8)).set dqS0 4) 4 := by
      wram_exec [hT, hRHB]
    let sa := (((x.set dqS0 3).set dqS0 (hdrBase + 3)).set dqIdxBase (hdrBase + 8)).set dqS0 4
    have hb : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqExtra0 + dqS0; dqValBase ← *dqS0;
        dqHead ← *dqExtra0; dqExtra1 ← #0 ]) sa
        ((((sa.set dqS0 (hdrBase + 4)).set dqValBase (hdrBase + 8 + σ)).set
          dqHead σ).set dqExtra1 0) 4 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from hT, show sa.regs dqS0 = 4 from rfl,
        show sa.mem (hdrBase + 4) = hdrBase + 8 + σ from hRTB, show sa.mem hdrBase = σ from hH]
    refine ⟨_, (ha.seq hb).mono (by omega), rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
      rfl,
      rfl,
      rfl, rfl, fun r hr hne ↦ ?_⟩
    have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
    have h2 : r ≠ dqIdxBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
    have h3 : r ≠ dqValBase := Fin.ne_of_val_ne (by change r.1 ≠ 4; omega)
    have h4 : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
    simp [sa, Data.set, h1, h2, h3, h4, hne]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0IB, hs0VB, hs0Hd, hs0E, hs0Hi⟩ := hp1
  let InvAt (k : ℕ) (s : Data 30) : Prop :=
    k ≤ σ ∧
    (∀ a < k, s.mem (hdrBase + 8 + a) = 0 ∧ s.mem (hdrBase + 8 + σ + a) = 0) ∧
    Modifies (Block.mk (hdrBase + 8) (2 * σ)).footprint x.mem s.mem ∧
    DeqConstEnv s ∧ s.regs dqIdxBase = hdrBase + 8 ∧
    s.regs dqValBase = hdrBase + 8 + σ ∧ s.regs dqHead = σ ∧
    (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → s.regs r = x.regs r)
  let Inv (s : Data 30) : Prop := ∃ k, s.regs dqExtra1 = k ∧ InvAt k s
  let Φ (s : Data 30) : ℕ := (σ - s.regs dqExtra1) * 7
  have hI0 : Inv s0 := ⟨0, hs0E, Nat.zero_le _, fun _ ha ↦ by omega, hs0mem ▸ fun _ _ ↦ rfl,
    hs0C, hs0IB, hs0VB, hs0Hd, hs0Hi⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := width)
    (cond := .lt dqExtra1 dqHead)
    (body := ram[
      dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
      dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
      dqExtra1 ← dqExtra1 + dqOne ]) Inv Φ
    (fun s ⟨k, hsE, hkle, hdone, hMod, hsC, hsIB, hsVB, hsHd, hsHi⟩ hc ↦ by
      have hk : k < σ := by rw [Cond.holds_lt, hsE, hsHd] at hc; exact hc
      have hFk1 : Fits width (k + 1) := hF.of_le (by omega)
      have hst : ExecWithin (B := .standard) width (ram[
          dqS0 ← dqIdxBase + dqExtra1; *dqS0 ← dqZero;
          dqS0 ← dqValBase + dqExtra1; *dqS0 ← dqZero;
          dqExtra1 ← dqExtra1 + dqOne ]) s
          (((((s.set dqS0 (hdrBase + 8 + k)).write (hdrBase + 8 + k) 0).set
            dqS0 (hdrBase + 8 + σ + k)).write (hdrBase + 8 + σ + k) 0).set
            dqExtra1 (k + 1)) 5 := by wram_exec [hsIB, hsE, hsC.hzero, hsVB, hsC.hone]
      refine ⟨_, 5, hst, ⟨k + 1, rfl, by omega,
        fun a ha ↦ by
          change Function.update (Function.update s.mem _ 0) _ 0 _ = 0 ∧
            Function.update (Function.update s.mem _ 0) _ 0 _ = 0
          by_cases hak : a = k
          · subst hak
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone a (by omega),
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
          dsimp only [Φ]; rw [hsE]; change 5 + 2 + (σ - (k + 1)) * 7 ≤ (σ - k) * 7
          have : σ - k = (σ - (k + 1)) + 1 := by omega
          omega⟩) hI0
  rcases hIy with ⟨kEnd, hyE, _, hydone, hyMod, hyC, _, _, hyHd, hyHi⟩
  have hkEnd : kEnd = σ := by rw [Cond.holds_lt, hyE, hyHd] at hstop; omega
  rw [hkEnd] at hydone
  exact ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; rw [hs0E, Nat.sub_zero]; omega),
    hydone, hyMod, hyC, hyHi⟩

/-- Execution certificate for one symbol step `a < σ` in `alphaRDeqStepCode'`. -/
private theorem exec_alphaRDeqStep
    {vBase wBase gcBase hdrBase σ i j a width : ℕ} {v w : List ℕ}
    {rightFn : ℕ → GapConstraint} {x : Data 30}
    (hi : i < v.length) (hj : j < w.length) (ha : a < σ)
    (hmn : v.length ≤ w.length) (hva : ∀ c ∈ v, c < σ)
    (hvalid : ∀ c < σ, (rightFn c).Valid w.length)
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = alphaRDeqBlkBase hdrBase v.length w.length σ a)
    (hM : x.regs dqM = v.length) (hN : x.regs dqN = w.length)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j)
    (hVB : x.regs dqVBase = vBase)
    (hT : x.regs dqExtra0 = hdrBase) (hE : x.regs dqExtra1 = a)
    (hRO : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn x.mem)
    (hMat : AlphaRMatPre hdrBase v w σ rightFn i j x.mem)
    (hCols : Deq2DColsState (alphaRDeqBlkBase hdrBase v.length w.length σ a) v.length w.length
      ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j x.mem)
    (hRow : Deq2DRowState (alphaRDeqBlkBase hdrBase v.length w.length σ a) v.length w.length
      ((rightFn a).lower + 1) ((rightFn a).upper + 1)
      ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j
      (x.mem (hdrBase + 8 + a)) (x.mem (hdrBase + 8 + σ + a)) x.mem)
    (hFit : Fits width (hdrBase + alphaRDeqTotalSize v.length w.length σ + 8)) :
    let blk := alphaRDeqBlkBase hdrBase v.length w.length σ a
    let m := v.length
    let n := w.length
    ∃ y T, ExecWithin width alphaRDeqStepCode' x y T ∧
      T + 16 * (colDeqPot blk m n y.mem +
          (y.mem (hdrBase + 8 + σ + a) - y.mem (hdrBase + 8 + a))) ≤
        16 * (colDeqPot blk m n x.mem +
          (x.mem (hdrBase + 8 + σ + a) - x.mem (hdrBase + 8 + a))) + 224 ∧
      y.regs dqBase = alphaRDeqBlkBase hdrBase m n σ (a + 1) ∧
      y.regs dqExtra1 = a + 1 ∧ y.regs dqFlag = σ ∧
      Deq2DColsState blk m n ((rightFn a).lower + 1) ((rightFn a).upper + 1)
        (alphaRDP v w rightFn) i (j + 1) y.mem ∧
      Deq2DRowState blk m n ((rightFn a).lower + 1) ((rightFn a).upper + 1)
        ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i (j + 1)
        (y.mem (hdrBase + 8 + a)) (y.mem (hdrBase + 8 + σ + a)) y.mem ∧
      (a = v[i]'hi → y.mem (hdrBase + 6) =
        1 + rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1) ((rightFn a).upper + 1)
          ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j) ∧
      (a ≠ v[i]'hi → y.mem (hdrBase + 6) = x.mem (hdrBase + 6)) ∧
      (∀ addr, addr ≠ hdrBase + 6 → addr ≠ hdrBase + 8 + a → addr ≠ hdrBase + 8 + σ + a →
        addr ∉ (Block.mk (blk + m * n) (2 * m * n + 5 * n)).footprint → y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqL1 → r ≠ dqU1 → r ≠ dqL2 → r ≠ dqU2 →
        r ≠ dqRHead → r ≠ dqRTail → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  intro blk m n
  change Fits width (hdrBase + alphaRDeqTotalSize m n σ + 8) at hFit
  have hblk_eq : blk = hdrBase + 8 + 2 * σ + a * deq2DSize m n := rfl
  have hac := hvalid a ha
  have hvalid_v : ∀ c ∈ v, (rightFn c).lower ≤ (rightFn c).upper := fun c hc ↦
    (hvalid c (hva c hc)).1
  have hD_le : (a + 1) * deq2DSize m n ≤ σ * deq2DSize m n := Nat.mul_le_mul_right _ ha
  have hD_mul : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by ring
  have hD1 : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ (by omega)
  have hFblk : Fits width (blk + deq2DSize m n + 8) := hFit.of_le (by
    rw [hblk_eq]; unfold alphaRDeqTotalSize; omega)
  have hFhdr : Fits width (hdrBase + 8 + 2 * σ) := hFit.of_le (by
    unfold alphaRDeqTotalSize; omega)
  have hFgc : Fits width (gcBase + (a + a) + 1) := hFit.of_le (by
    have := hRO.hdgc; unfold alphaRDeqTotalSize; omega)
  have hFvaddr : Fits width (vBase + i) := hFit.of_le (by
    have := hRO.hdv; unfold alphaRDeqTotalSize; omega)
  have hFlo : Fits width ((rightFn a).lower + 1) := hFit.of_le (by
    have := hac.1; have := hac.2; simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFhi : Fits width ((rightFn a).upper + 1) := hFit.of_le (by
    have := hac.2; simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hm_lo : x.mem (gcBase + (a + a)) = (rightFn a).lower := by
    rw [show gcBase + (a + a) = gcBase + 2 * a by omega]; exact (hRO.hgc a ha).1
  have hm_hi : x.mem (gcBase + (a + a) + 1) = (rightFn a).upper := by
    rw [show gcBase + (a + a) + 1 = gcBase + 2 * a + 1 by omega]; exact (hRO.hgc a ha).2
  have hp1 : ∃ s1, ExecWithin (B := .standard) width
        (.seq (ram[
            dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0;
            dqS1 ← dqExtra1 + dqExtra1; dqS0 ← dqS0 + dqS1 ])
          (ram[ dqL1 ← *dqS0; dqL1 ← dqL1 + dqOne; dqL2 ← dqL1 ])) x s1 7 ∧
      s1.mem = x.mem ∧ s1.regs dqS0 = gcBase + (a + a) ∧
      s1.regs dqL1 = (rightFn a).lower + 1 ∧ s1.regs dqL2 = (rightFn a).lower + 1 ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqS1 → r ≠ dqL1 → r ≠ dqL2 → s1.regs r = x.regs r) := by
    have ha1 : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqExtra0 + dqTwo; dqS0 ← *dqS0;
        dqS1 ← dqExtra1 + dqExtra1; dqS0 ← dqS0 + dqS1 ]) x
        ((((x.set dqS0 (hdrBase + 2)).set dqS0 gcBase).set dqS1 (a + a)).set
          dqS0 (gcBase + (a + a))) 4 := by wram_exec [hT, hC.htwo, hRO.hhdr.2.2.1, hE]
    let sa := (((x.set dqS0 (hdrBase + 2)).set dqS0 gcBase).set dqS1 (a + a)).set
      dqS0 (gcBase + (a + a))
    have hb1 : ExecWithin (B := .standard) width (ram[
        dqL1 ← *dqS0; dqL1 ← dqL1 + dqOne; dqL2 ← dqL1 ]) sa
        (((sa.set dqL1 (rightFn a).lower).set dqL1 ((rightFn a).lower + 1)).set
          dqL2 ((rightFn a).lower + 1)) 3 := by
      wram_exec [show sa.regs dqS0 = gcBase + (a + a) from rfl,
        show sa.mem (gcBase + (a + a)) = (rightFn a).lower from hm_lo,
        show sa.regs dqOne = 1 from hC.hone]
    exact ⟨_, (ha1.seq hb1).mono (by omega), rfl,
      rfl,
      rfl, rfl,
      fun r h0 h1 hl1 hl2 ↦ by simp [sa, Data.set, h0, h1, hl1, hl2]⟩
  obtain ⟨s1, hs1, hs1mem, hs1S0, hs1L1, hs1L2, hs1Keep⟩ := hp1
  have hp2 : ∃ s2, ExecWithin (B := .standard) width
        (.seq (ram[ dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ])
          (ram[
            dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
            dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ])) s1 s2 9 ∧
      s2.mem = x.mem ∧ s2.regs dqU1 = (rightFn a).upper + 1 ∧
      s2.regs dqU2 = (rightFn a).upper + 1 ∧ s2.regs dqRHead = x.mem (hdrBase + 8 + a) ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqU1 → r ≠ dqU2 → r ≠ dqRHead → s2.regs r = s1.regs r) := by
    have ha2 : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ]) s1
        ((((s1.set dqS0 (gcBase + (a + a) + 1)).set dqU1 (rightFn a).upper).set
          dqU1 ((rightFn a).upper + 1)).set dqU2 ((rightFn a).upper + 1)) 4 := by
      wram_exec [hs1S0,
        (hs1Keep dqOne (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
        hs1mem.symm ▸ hm_hi]
    let sa := (((s1.set dqS0 (gcBase + (a + a) + 1)).set dqU1 (rightFn a).upper).set
      dqU1 ((rightFn a).upper + 1)).set dqU2 ((rightFn a).upper + 1)
    have hb2 : ExecWithin (B := .standard) width (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; dqRHead ← *dqS0 ]) sa
        (((((sa.set dqS0 3).set dqS0 (hdrBase + 3)).set dqS0 (hdrBase + 8)).set
          dqS0 (hdrBase + 8 + a)).set dqRHead (x.mem (hdrBase + 8 + a))) 5 := by
      wram_exec [show sa.regs dqExtra0 = hdrBase from
          (hs1Keep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hT,
        show sa.mem (hdrBase + 3) = hdrBase + 8 from hs1mem.symm ▸ hRO.hhdr.2.2.2.1,
        show sa.regs dqExtra1 = a from
          (hs1Keep dqExtra1 (by decide) (by decide) (by decide) (by decide)).trans hE,
        show sa.mem (hdrBase + 8 + a) = x.mem (hdrBase + 8 + a) from congrFun hs1mem _]
    exact ⟨_, (ha2.seq hb2).mono (by omega), hs1mem,
      rfl,
      rfl, rfl,
      fun r h0 hu1 hu2 hrh ↦ by simp [sa, Data.set, h0, hu1, hu2, hrh]⟩
  obtain ⟨s2, hs2, hs2mem, hs2U1, hs2U2, hs2RH, hs2Keep⟩ := hp2
  have hp3 : ∃ s3, ExecWithin (B := .standard) width (ram[
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ]) s2 s3 5 ∧
      s3.mem = x.mem ∧ s3.regs dqRTail = x.mem (hdrBase + 8 + σ + a) ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqRTail → s3.regs r = s2.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; dqRTail ← *dqS0 ]) s2
        (((((s2.set dqS0 4).set dqS0 (hdrBase + 4)).set dqS0 (hdrBase + 8 + σ)).set
          dqS0 (hdrBase + 8 + σ + a)).set dqRTail (x.mem (hdrBase + 8 + σ + a))) 5 := by
      wram_exec [(hs2Keep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1Keep dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans hT),
        hs2mem.symm ▸ hRO.hhdr.2.2.2.2.1,
        (hs2Keep dqExtra1 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1Keep dqExtra1 (by decide) (by decide) (by decide) (by decide)).trans hE),
        congrFun hs2mem _]
    exact ⟨_, hst, hs2mem, rfl, fun r h0 hrt ↦ by simp [Data.set, h0, hrt]⟩
  obtain ⟨s3, hs3, hs3mem, hs3RT, hs3Keep⟩ := hp3
  have hs3Reg : ∀ r : Fin 30, r ≠ dqS0 → r ≠ dqS1 → r ≠ dqL1 → r ≠ dqU1 → r ≠ dqL2 → r ≠ dqU2 →
      r ≠ dqRHead → r ≠ dqRTail → s3.regs r = x.regs r :=
    fun r h0 h1 hl1 hu1 hl2 hu2 hrh hrt ↦
      (hs3Keep r h0 hrt).trans ((hs2Keep r h0 hu1 hu2 hrh).trans (hs1Keep r h0 h1 hl1 hl2))
  have hs3C : DeqConstEnv s3 :=
    ⟨(hs3Reg dqZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hC.hzero,
     (hs3Reg dqOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hC.hone,
     (hs3Reg dqTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hC.htwo⟩
  have hFitM : ∀ r < i, Fits width (alphaRDP v w rightFn r j) := fun r _ ↦ hFit.of_le (by
    have := alphaRDP_le_length hmn hvalid_v r j
    simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFitCM : ∀ c < j, Fits width
      (windowMax1D (fun r ↦ alphaRDP v w rightFn r c)
        (i - ((rightFn a).upper + 1)) (i + 1 - ((rightFn a).lower + 1))) := fun c _ ↦ hFit.of_le (by
    have hle : windowMax1D (fun r ↦ alphaRDP v w rightFn r c)
        (i - ((rightFn a).upper + 1)) (i + 1 - ((rightFn a).lower + 1)) ≤ m := by
      simp only [windowMax1D_eq]
      exact Finset.sup_le fun r _ ↦ alphaRDP_le_length hmn hvalid_v r c
    simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  obtain ⟨s4, Tc, hs4, hpotC, hs4Cols, hs4ModC, hs4C, hs4Hi⟩ := exec_deq2DColStep
    (base := blk) (m := m) (n := n) (l₁ := (rightFn a).lower + 1) (u₁ := (rightFn a).upper + 1)
    (M := alphaRDP v w rightFn) (i := i) (j := j) (by omega) (by have := hac.1; omega) hi hj hs3C
    ((hs3Reg dqBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hBase)
    ((hs3Reg dqM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hM)
    ((hs3Reg dqN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hN)
    ((hs3Keep dqL1 (by decide) (by decide)).trans
      ((hs2Keep dqL1 (by decide) (by decide) (by decide) (by decide)).trans hs1L1))
    ((hs3Keep dqU1 (by decide) (by decide)).trans hs2U1)
    ((hs3Reg dqI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hI)
    ((hs3Reg dqJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hJ)
    (fun r hr ↦ by rw [hs3mem]; exact (hMat a ha r (by omega) j hj (Or.inl hr)).symm)
    (hs3mem.symm ▸ hCols) hFblk hFitM
  have hs4ModC_x : Modifies (Block.mk (blk + m * n) (2 * m * n + 3 * n)).footprint x.mem s4.mem :=
    hs3mem ▸ hs4ModC
  have hs4Row : Deq2DRowState blk m n ((rightFn a).lower + 1) ((rightFn a).upper + 1)
      ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j
      (x.mem (hdrBase + 8 + a)) (x.mem (hdrBase + 8 + σ + a)) s4.mem :=
    hRow.of_mem_eq (by omega) (by omega) fun addr h1 _ ↦
      hs4ModC_x addr (by
        have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
        simp only [Block.mem_footprint, Block.Owns]; omega)
  obtain ⟨s5, Tr, hs5, hpotR, hs5Res, hs5Row, hs5ModR, hs5C, hs5Hi⟩ := exec_deq2DRowStep
    (base := blk) (m := m) (n := n) (l₁ := (rightFn a).lower + 1) (u₁ := (rightFn a).upper + 1)
    (l₂ := (rightFn a).lower + 1) (u₂ := (rightFn a).upper + 1) (M := alphaRDP v w rightFn)
    (i := i) (j := j) (rHead := x.mem (hdrBase + 8 + a)) (rTail := x.mem (hdrBase + 8 + σ + a))
    (by omega) (by have := hac.1; omega) hi hj hs4C
    ((hs4Hi dqBase (by decide)).trans ((hs3Reg dqBase (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBase))
    ((hs4Hi dqM (by decide)).trans ((hs3Reg dqM (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM))
    ((hs4Hi dqN (by decide)).trans ((hs3Reg dqN (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN))
    ((hs4Hi dqL2 (by decide)).trans ((hs3Keep dqL2 (by decide) (by decide)).trans
      ((hs2Keep dqL2 (by decide) (by decide) (by decide) (by decide)).trans hs1L2)))
    ((hs4Hi dqU2 (by decide)).trans ((hs3Keep dqU2 (by decide) (by decide)).trans hs2U2))
    ((hs4Hi dqJ (by decide)).trans ((hs3Reg dqJ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ))
    ((hs4Hi dqRHead (by decide)).trans ((hs3Keep dqRHead (by decide) (by decide)).trans hs2RH))
    ((hs4Hi dqRTail (by decide)).trans hs3RT)
    (fun c hc ↦ hs4Cols.colMax_eq (by omega)) hs4Row hFblk hFitCM
  have hs5Mod_blk : Modifies (Block.mk (blk + m * n) (2 * m * n + 5 * n)).footprint x.mem s5.mem :=
    fun addr ha' ↦ by
      have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
      have h1 : addr ∉ (Block.mk (blk + 3 * m * n + 3 * n) (2 * n)).footprint := fun hm ↦
        ha' (by simp only [Block.mem_footprint, Block.Owns] at hm ⊢; omega)
      have h2 : addr ∉ (Block.mk (blk + m * n) (2 * m * n + 3 * n)).footprint := fun hm ↦
        ha' (by simp only [Block.mem_footprint, Block.Owns] at hm ⊢; omega)
      exact (hs5ModR addr h1).trans (hs4ModC_x addr h2)
  have hs5RO : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn s5.mem :=
    hRO.of_ge6 fun addr hlt ↦ hs5Mod_blk addr (by
      simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaRDeqBlkBase; omega)
  have hs5T : s5.regs dqExtra0 = hdrBase :=
    (hs5Hi dqExtra0 (by decide) (by decide) (by decide)).trans
      ((hs4Hi dqExtra0 (by decide)).trans
        ((hs3Reg dqExtra0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hT))
  have hs5E : s5.regs dqExtra1 = a :=
    (hs5Hi dqExtra1 (by decide) (by decide) (by decide)).trans
      ((hs4Hi dqExtra1 (by decide)).trans
        ((hs3Reg dqExtra1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hE))
  have hs5Base : s5.regs dqBase = blk :=
    (hs5Hi dqBase (by decide) (by decide) (by decide)).trans
      ((hs4Hi dqBase (by decide)).trans
        ((hs3Reg dqBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hBase))
  have hs5V : s5.regs dqVBase = vBase :=
    (hs5Hi dqVBase (by decide) (by decide) (by decide)).trans
      ((hs4Hi dqVBase (by decide)).trans
        ((hs3Reg dqVBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hVB))
  have hs5I : s5.regs dqI = i :=
    (hs5Hi dqI (by decide) (by decide) (by decide)).trans
      ((hs4Hi dqI (by decide)).trans
        ((hs3Reg dqI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hI))
  set rH' := s5.regs dqRHead with hrH'_eq
  set rT' := s5.regs dqRTail with hrT'_eq
  have hsv1 : ∃ s6, ExecWithin (B := .standard) width (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ]) s5 s6 5 ∧
      s6.mem = Function.update s5.mem (hdrBase + 8 + a) rH' ∧
      (∀ r : Fin 30, r ≠ dqS0 → s6.regs r = s5.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRHead ]) s5
        (((((s5.set dqS0 3).set dqS0 (hdrBase + 3)).set dqS0 (hdrBase + 8)).set
          dqS0 (hdrBase + 8 + a)).write (hdrBase + 8 + a) rH') 5 := by
      wram_exec [hs5T, hs5RO.hhdr.2.2.2.1, hs5E, ← hrH'_eq]
    exact ⟨_, hst, rfl, fun r h0 ↦ by simp [Data.set, Data.write, h0]⟩
  obtain ⟨s6, hs6, hs6mem, hs6Keep⟩ := hsv1
  have hsv2 : ∃ s7, ExecWithin (B := .standard) width (ram[
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ]) s6 s7 5 ∧
      s7.mem = Function.update (Function.update s5.mem (hdrBase + 8 + a) rH')
        (hdrBase + 8 + σ + a) rT' ∧
      (∀ r : Fin 30, r ≠ dqS0 → s7.regs r = s5.regs r) := by
    have h4 : s6.mem (hdrBase + 4) = hdrBase + 8 + σ := by
      rw [hs6mem, Function.update_of_ne (by omega)]; exact hs5RO.hhdr.2.2.2.2.1
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS0 ← dqS0 + dqExtra1; *dqS0 ← dqRTail ]) s6
        (((((s6.set dqS0 4).set dqS0 (hdrBase + 4)).set dqS0 (hdrBase + 8 + σ)).set
          dqS0 (hdrBase + 8 + σ + a)).write (hdrBase + 8 + σ + a) rT') 5 := by
      wram_exec [(hs6Keep dqExtra0 (by decide)).trans hs5T, h4,
        (hs6Keep dqExtra1 (by decide)).trans hs5E,
        (hs6Keep dqRTail (by decide)).trans hrT'_eq.symm]
    exact ⟨_, hst, by change Function.update s6.mem _ _ = _; rw [hs6mem],
      fun r h0 ↦ (by simp [Data.set, Data.write, h0] : _ = s6.regs r).trans (hs6Keep r h0)⟩
  obtain ⟨s7, hs7, hs7mem, hs7Keep⟩ := hsv2
  have hs7v : s7.mem (vBase + i) = v[i]'hi := by
    rw [hs7mem, Function.update_of_ne (by have := hRO.hdv; omega),
      Function.update_of_ne (by have := hRO.hdv; omega)]
    exact hs5RO.hv i hi
  have hldv : ExecWithin (B := .standard) width (ram[ dqS0 ← dqVBase + dqI; dqS0 ← *dqS0 ]) s7
      ((s7.set dqS0 (vBase + i)).set dqS0 (v[i]'hi)) 2 := by
    wram_exec [(hs7Keep dqVBase (by decide)).trans hs5V,
      (hs7Keep dqI (by decide)).trans hs5I, hs7v]
  let s8 := (s7.set dqS0 (vBase + i)).set dqS0 (v[i]'hi)
  have hres_le : rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1)
      ((rightFn a).upper + 1) ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j ≤ m :=
    (rectWindowMax_le_iff (by omega) (by have := hac.1; omega) (by omega)
      (by have := hac.1; omega)).mpr fun r c _ _ _ _ ↦ alphaRDP_le_length hmn hvalid_v r c
  have hFres1 : Fits width (rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1)
      ((rightFn a).upper + 1) ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j + 1) :=
    hFit.of_le (by simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hbrCand : ∃ s9, ExecWithin (B := .standard) width
        (.branch (.eq dqExtra1 dqS0)
          (ram[ dqVal ← dqRes + dqOne; dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; *dqS0 ← dqVal ])
          (ram[ dqS0 ← dqZero ])) s8 s9 6 ∧
      (a = v[i]'hi → s9.mem = Function.update s7.mem (hdrBase + 6)
        (1 + rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1) ((rightFn a).upper + 1)
          ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j)) ∧
      (a ≠ v[i]'hi → s9.mem = s7.mem) ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqVal → s9.regs r = s5.regs r) := by
    by_cases hav : a = v[i]'hi
    · have hc : (Cond.eq dqExtra1 dqS0).Holds s8 := by
        rw [Cond.holds_eq]; change s7.regs dqExtra1 = v[i]'hi
        rw [hs7Keep dqExtra1 (by decide), hs5E]; exact hav
      have hst : ExecWithin (B := .standard) width (ram[
          dqVal ← dqRes + dqOne; dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; *dqS0 ← dqVal ]) s8
          ((((s8.set dqVal (rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1)
            ((rightFn a).upper + 1) ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j + 1)).set
            dqS0 6).set dqS0 (hdrBase + 6)).write (hdrBase + 6)
            (rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1)
              ((rightFn a).upper + 1) ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j + 1))
          4 := by
        wram_exec [show s8.regs dqRes = rectWindowMax (alphaRDP v w rightFn)
            ((rightFn a).lower + 1) ((rightFn a).upper + 1) ((rightFn a).lower + 1)
            ((rightFn a).upper + 1) i j from (hs7Keep dqRes (by decide)).trans hs5Res,
          show s8.regs dqOne = 1 from (hs7Keep dqOne (by decide)).trans hs5C.hone,
          show s8.regs dqExtra0 = hdrBase from (hs7Keep dqExtra0 (by decide)).trans hs5T]
      refine ⟨_, (ExecWithin.branch_pos hc hst).mono (by omega),
        fun _ ↦ by
          change Function.update s7.mem (hdrBase + 6) (_ + 1) = _
          congr 1; exact Nat.add_comm _ 1,
        fun hne ↦ (hne hav).elim, fun r h0 hV ↦ by
          simp only [s8, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne hV]
          exact hs7Keep r h0⟩
    · have hc : ¬(Cond.eq dqExtra1 dqS0).Holds s8 := by
        rw [Cond.holds_eq]; change s7.regs dqExtra1 ≠ v[i]'hi
        rw [hs7Keep dqExtra1 (by decide), hs5E]; exact hav
      have hst : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s8 (s8.set dqS0 0) 1 := by
        wram_exec [show s8.regs dqZero = 0 from (hs7Keep dqZero (by decide)).trans hs5C.hzero]
      refine ⟨s8.set dqS0 0, (ExecWithin.branch_neg hc hst).mono (by omega),
        fun heq ↦ (hav heq).elim, fun _ ↦ rfl, fun r h0 _ ↦ by
          simp only [s8, Data.set, Function.update_of_ne h0]; exact hs7Keep r h0⟩
  obtain ⟨s9, hs9, hs9eq, hs9ne, hs9Keep⟩ := hbrCand
  have hs9mem_other : ∀ addr, addr ≠ hdrBase + 6 → s9.mem addr = s7.mem addr := fun addr hne ↦ by
    by_cases hav : a = v[i]'hi
    · rw [hs9eq hav, Function.update_of_ne hne]
    · rw [hs9ne hav]
  have hhdr1_s9 : s9.mem (hdrBase + 1) = deq2DSize m n := by
    rw [hs9mem_other _ (by omega), hs7mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hs5RO.hhdr.2.1
  have hhdr0_s9 : s9.mem hdrBase = σ := by
    rw [hs9mem_other _ (by omega), hs7mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hs5RO.hhdr.1
  have hF_D : Fits width (deq2DSize m n) := hFit.of_le (by
    unfold alphaRDeqTotalSize; omega)
  have hF_a1 : Fits width (a + 1) := hFhdr.of_le (by omega)
  have hF_sig : Fits width σ := hFhdr.of_le (by omega)
  have hend1 : ExecWithin (B := .standard) width (ram[
      dqS0 ← dqExtra0 + dqOne; dqS0 ← *dqS0;
      dqBase ← dqBase + dqS0; dqExtra1 ← dqExtra1 + dqOne ]) s9
      ((((s9.set dqS0 (hdrBase + 1)).set dqS0 (deq2DSize m n)).set
        dqBase (blk + deq2DSize m n)).set dqExtra1 (a + 1)) 4 := by
    wram_exec [(hs9Keep dqExtra0 (by decide) (by decide)).trans hs5T,
      (hs9Keep dqOne (by decide) (by decide)).trans hs5C.hone, hhdr1_s9,
      (hs9Keep dqBase (by decide) (by decide)).trans hs5Base,
      (hs9Keep dqExtra1 (by decide) (by decide)).trans hs5E]
  let s10 := (((s9.set dqS0 (hdrBase + 1)).set dqS0 (deq2DSize m n)).set
    dqBase (blk + deq2DSize m n)).set dqExtra1 (a + 1)
  have hend2 : ExecWithin (B := .standard) width (ram[ dqFlag ← *dqExtra0 ]) s10
      (s10.set dqFlag σ) 1 := by
    wram_exec [show s10.regs dqExtra0 = hdrBase from
      (hs9Keep dqExtra0 (by decide) (by decide)).trans hs5T, show s10.mem hdrBase = σ from hhdr0_s9]
  let y := s10.set dqFlag σ
  have hymem_blk : ∀ addr, blk ≤ addr → addr < blk + deq2DSize m n → y.mem addr = s5.mem addr :=
    fun addr h1 h2 ↦ by
      change s9.mem addr = s5.mem addr
      rw [hs9mem_other addr (by unfold blk alphaRDeqBlkBase at h1; omega), hs7mem,
        Function.update_of_ne (by unfold blk alphaRDeqBlkBase at h1; omega),
        Function.update_of_ne (by unfold blk alphaRDeqBlkBase at h1; omega)]
  have hy_rH : y.mem (hdrBase + 8 + a) = rH' := by
    change s9.mem _ = rH'
    rw [hs9mem_other _ (by omega), hs7mem, Function.update_of_ne (by omega), Function.update_self]
  have hy_rT : y.mem (hdrBase + 8 + σ + a) = rT' := by
    change s9.mem _ = rT'
    rw [hs9mem_other _ (by omega), hs7mem, Function.update_self]
  have hy_colPot : colDeqPot blk m n y.mem = colDeqPot blk m n s4.mem :=
    colDeqPot_of_mem_eq fun addr h1 h2 ↦ by
      rw [hymem_blk addr (by omega) (by simp only [deq2DSize_eq]; omega),
        hs5ModR addr (by simp only [Block.mem_footprint, Block.Owns]; omega)]
  have hy_cols : Deq2DColsState blk m n ((rightFn a).lower + 1) ((rightFn a).upper + 1)
      (alphaRDP v w rightFn) i (j + 1) y.mem :=
    hs4Cols.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
      (hymem_blk addr (by omega) (by simp only [deq2DSize_eq]; omega)).trans
        (hs5ModR addr (by simp only [Block.mem_footprint, Block.Owns]; omega))
  have hy_row : Deq2DRowState blk m n ((rightFn a).lower + 1) ((rightFn a).upper + 1)
      ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i (j + 1)
      (y.mem (hdrBase + 8 + a)) (y.mem (hdrBase + 8 + σ + a)) y.mem := by
    rw [hy_rH, hy_rT]
    exact hs5Row.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
      hymem_blk addr (by omega) (by simp only [deq2DSize_eq]; omega)
  refine ⟨y, 7 + 9 + 5 + Tc + Tr + 5 + 5 + 2 + 6 + 4 + 1,
    ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hldv.seq (hs9.seq
      hend1))))))))).seq hend2).mono (by omega),
    by rw [hy_colPot, hy_rH, hy_rT, hrH'_eq, hrT'_eq]; rw [hs3mem] at hpotC; omega,
    by change blk + deq2DSize m n = _; rw [hblk_eq]; unfold alphaRDeqBlkBase; omega, rfl, rfl,
    hy_cols, hy_row,
    fun hav ↦ by change s9.mem (hdrBase + 6) = _; rw [hs9eq hav, Function.update_self],
    fun hav ↦ by
      change s9.mem (hdrBase + 6) = _
      rw [hs9ne hav, hs7mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hs5Mod_blk _ (by
        simp only [Block.mem_footprint, Block.Owns]; unfold blk alphaRDeqBlkBase; omega),
    fun addr h6 ha1 ha2 hblk ↦ by
      change s9.mem addr = x.mem addr
      rw [hs9mem_other addr h6, hs7mem, Function.update_of_ne ha2, Function.update_of_ne ha1]
      exact hs5Mod_blk addr hblk,
    ⟨(hs9Keep dqZero (by decide) (by decide)).trans hs5C.hzero,
     (hs9Keep dqOne (by decide) (by decide)).trans hs5C.hone,
     (hs9Keep dqTwo (by decide) (by decide)).trans hs5C.htwo⟩,
    fun r hr hB hl1 hu1 hl2 hu2 hrh hrt hE' ↦ ?_⟩
  have h1 : r ≠ dqFlag := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
  have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h3 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
  have h4 : r ≠ dqVal := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
  change (s10.set dqFlag σ).regs r = x.regs r
  simp only [s10, Data.set, Function.update_of_ne h1, Function.update_of_ne hE',
    Function.update_of_ne hB, Function.update_of_ne h2]
  rw [hs9Keep r h2 h4, hs5Hi r hr hrh hrt, hs4Hi r hr, hs3Reg r h2 h3 hl1 hu1 hl2 hu2 hrh hrt]

/-- Execution certificate for `alphaRDeqWriteCode` (`≤ 6 * σ + 22` instructions). -/
private theorem exec_alphaRDeqWrite
    {vBase wBase gcBase hdrBase σ i j width : ℕ} {v w : List ℕ}
    {rightFn : ℕ → GapConstraint} {x : Data 30}
    (hmn : v.length ≤ w.length) (hi : i < v.length) (hj : j < w.length) (hσ : 1 ≤ σ)
    (hva : ∀ c ∈ v, c < σ) (hvalid : ∀ c < σ, (rightFn c).Valid w.length)
    (hC : DeqConstEnv x) (hN : x.regs dqN = w.length)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j)
    (hVB : x.regs dqVBase = vBase) (hWB : x.regs dqWBase = wBase)
    (hAns : x.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) w.length (i * w.length + j))
    (hT : x.regs dqExtra0 = hdrBase)
    (hRO : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn x.mem)
    (hCand : x.mem (hdrBase + 6) =
      1 + rectWindowMax (alphaRDP v w rightFn)
        ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1)
        ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1) i j)
    (hFit : Fits width (hdrBase + alphaRDeqTotalSize v.length w.length σ + 8))
    (hFitSym : Fits width (v[i]'hi) ∧ Fits width (w[j]'hj)) :
    let m := v.length
    let n := w.length
    ∃ y, ExecWithin width alphaRDeqWriteCode x y (6 * σ + 24) ∧
      y.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
      (∀ a < σ, y.mem (alphaRDeqBlkBase hdrBase m n σ a + i * n + j) = alphaRDP v w rightFn i j) ∧
      (∀ addr, (∀ a < σ, addr ≠ alphaRDeqBlkBase hdrBase m n σ a + i * n + j) →
        y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  intro m n
  have hi' : i < m := hi
  have hj' : j < n := hj
  change Fits width (hdrBase + alphaRDeqTotalSize m n σ + 8) at hFit
  change x.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) at hAns
  have hvalid_v : ∀ c ∈ v, (rightFn c).lower ≤ (rightFn c).upper := fun c hc ↦
    (hvalid c (hva c hc)).1
  have hD1 : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ hσ
  have hF_v : Fits width (vBase + i) := hFit.of_le (by
    have := hRO.hdv; unfold alphaRDeqTotalSize; omega)
  have hF_w : Fits width (wBase + j) := hFit.of_le (by
    have := hRO.hdw; unfold alphaRDeqTotalSize; omega)
  have hF_hdr : Fits width (hdrBase + 8 + 2 * σ) := hFit.of_le (by unfold alphaRDeqTotalSize; omega)
  have hF_D : Fits width (deq2DSize m n) := hFit.of_le (by unfold alphaRDeqTotalSize; omega)
  have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
  have hF_ij : Fits width (i * n + j) := hFit.of_le (by
    have := matIdx_lt hi' hj'; simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hF_val : Fits width (alphaRDP v w rightFn i j) := hFit.of_le (by
    have := alphaRDP_le_length hmn hvalid_v i j
    simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
  have hFv : Fits width (v[i]'hi) := hFitSym.1
  have hFw : Fits width (w[j]'hj) := hFitSym.2
  have hp1 : ∃ s0, ExecWithin (B := .standard) width (ram[
        dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x s0 4 ∧
      s0.mem = x.mem ∧ s0.regs dqS0 = v[i]'hi ∧ s0.regs dqS1 = w[j]'hj ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqS1 → s0.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x
        ((((x.set dqS0 (vBase + i)).set dqS0 (v[i]'hi)).set dqS1 (wBase + j)).set
          dqS1 (w[j]'hj)) 4 := by wram_exec [hVB, hI, hRO.hv i hi, hWB, hJ, hRO.hw j hj]
    exact ⟨_, hst, rfl, rfl, rfl, fun r h0 h1 ↦ by simp [Data.set, h0, h1]⟩
  obtain ⟨s0, hs0, hs0mem, hs0S0, hs0S1, hs0Keep⟩ := hp1
  have hbr : ∃ s1, ExecWithin (B := .standard) width
        (.branch (.eq dqS0 dqS1)
          (.seq (ram[ dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ])
            (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS0 ← dqZero ])))
          (ram[ dqVal ← #0 ])) s0 s1 8 ∧
      s1.mem = x.mem ∧ s1.regs dqVal = alphaRDP v w rightFn i j ∧
      s1.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
      DeqConstEnv s1 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqAns → s1.regs r = x.regs r) := by
    by_cases hmatch : v[i]'hi = w[j]'hj
    · have hceq : (Cond.eq dqS0 dqS1).Holds s0 := by
        rw [Cond.holds_eq, hs0S0, hs0S1]; exact hmatch
      have hdp_eq : alphaRDP v w rightFn i j =
          1 + rectWindowMax (alphaRDP v w rightFn)
            ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1)
            ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1) i j := by
        rw [alphaRDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch]
      have hld : ExecWithin (B := .standard) width
          (ram[ dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ]) s0
          (((s0.set dqS0 6).set dqS0 (hdrBase + 6)).set dqVal (alphaRDP v w rightFn i j)) 3 := by
        wram_exec [(hs0Keep dqExtra0 (by decide) (by decide)).trans hT,
          hs0mem.symm ▸ (hCand.trans hdp_eq.symm)]
      let sa := ((s0.set dqS0 6).set dqS0 (hdrBase + 6)).set dqVal (alphaRDP v w rightFn i j)
      have hsaAns : sa.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) :=
        (hs0Keep dqAns (by decide) (by decide)).trans hAns
      have hsaVal : sa.regs dqVal = alphaRDP v w rightFn i j := rfl
      have hsaKeep : ∀ r : Fin 30, 14 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
        have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        have h2 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        have h3 : r ≠ dqVal := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
        simp only [sa, Data.set, Function.update_of_ne h3, Function.update_of_ne h1]
        exact hs0Keep r h1 h2
      by_cases hlt : matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) <
          alphaRDP v w rightFn i j
      · have hc : (Cond.lt dqAns dqVal).Holds sa := by
          rw [Cond.holds_lt, hsaAns, hsaVal]; exact hlt
        have hmv : ExecWithin (B := .standard) width (ram[ dqAns ← dqVal ]) sa
            (sa.set dqAns (alphaRDP v w rightFn i j)) 1 := by wram_exec [hsaVal]
        refine ⟨sa.set dqAns (alphaRDP v w rightFn i j),
          (ExecWithin.branch_pos hceq (hld.seq (ExecWithin.branch_pos hc hmv))).mono (by omega),
          hs0mem, rfl, by rw [matMaxPrefix_succ _ hj']; simp only [Data.set,
            Function.update_self]; omega,
          ⟨(hs0Keep dqZero (by decide) (by decide)).trans hC.hzero,
           (hs0Keep dqOne (by decide) (by decide)).trans hC.hone,
           (hs0Keep dqTwo (by decide) (by decide)).trans hC.htwo⟩,
          fun r hr hne ↦ by simp only [Data.set, Function.update_of_ne hne]; exact hsaKeep r hr⟩
      · have hc : ¬(Cond.lt dqAns dqVal).Holds sa := by
          rw [Cond.holds_lt, hsaAns, hsaVal]; exact hlt
        have hnp : ExecWithin (B :=
          .standard) width (ram[ dqS0 ← dqZero ]) sa (sa.set dqS0 0) 1 := by
          wram_exec [show sa.regs dqZero = 0 from (hs0Keep dqZero (by decide) (by decide)).trans
            hC.hzero]
        refine ⟨sa.set dqS0 0,
          (ExecWithin.branch_pos hceq (hld.seq (ExecWithin.branch_neg hc hnp))).mono (by omega),
          hs0mem, rfl,
          by rw [matMaxPrefix_succ _ hj']; change sa.regs dqAns = _; rw [hsaAns]; omega,
          ⟨(hs0Keep dqZero (by decide) (by decide)).trans hC.hzero,
           (hs0Keep dqOne (by decide) (by decide)).trans hC.hone,
           (hs0Keep dqTwo (by decide) (by decide)).trans hC.htwo⟩,
          fun r hr _ ↦ by
            have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            simp only [Data.set, Function.update_of_ne h1]; exact hsaKeep r hr⟩
    · have hceq : ¬(Cond.eq dqS0 dqS1).Holds s0 := by
        rw [Cond.holds_eq, hs0S0, hs0S1]; exact hmatch
      have h0 : ExecWithin (B := .standard) width (ram[ dqVal ← #0 ]) s0 (s0.set dqVal 0) 1 := by
        wram_exec
      have hdp0 : alphaRDP v w rightFn i j = 0 := by
        rw [alphaRDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_right hmatch]
      have hans_eq : (s0.set dqVal 0).regs dqAns =
          matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) := by
        rw [matMaxPrefix_succ _ hj', hdp0]; change s0.regs dqAns = _
        rw [hs0Keep dqAns (by decide) (by decide), hAns]; omega
      refine ⟨s0.set dqVal 0, (ExecWithin.branch_neg hceq h0).mono (by omega), hs0mem,
        by rw [hdp0]; rfl, hans_eq,
        ⟨(hs0Keep dqZero (by decide) (by decide)).trans hC.hzero,
         (hs0Keep dqOne (by decide) (by decide)).trans hC.hone,
         (hs0Keep dqTwo (by decide) (by decide)).trans hC.htwo⟩,
        fun r hr _ ↦ by
          have h1 : r ≠ dqVal := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
          have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          have h3 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne h1]; exact hs0Keep r h2 h3⟩
  obtain ⟨s1, hs1, hs1mem, hs1Val, hs1Ans, hs1C, hs1Hi⟩ := hbr
  have hp2 : ∃ s2, ExecWithin (B := .standard) width (ram[
        dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0 ]) s1 s2 5 ∧
      s2.mem = x.mem ∧ s2.regs dqKey = i * n + j ∧ s2.regs dqBase = hdrBase + 8 + 2 * σ ∧
      s2.regs dqVal = alphaRDP v w rightFn i j ∧
      s2.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
      DeqConstEnv s2 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → s2.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0 ]) s1
        (((((s1.set dqKey (i * n)).set dqKey (i * n + j)).set dqS0 5).set
          dqS0 (hdrBase + 5)).set dqBase (hdrBase + 8 + 2 * σ)) 5 := by
      wram_exec [(hs1Hi dqI (by decide) (by decide)).trans hI,
        (hs1Hi dqN (by decide) (by decide)).trans hN,
        (hs1Hi dqJ (by decide) (by decide)).trans hJ,
        (hs1Hi dqExtra0 (by decide) (by decide)).trans hT, hs1mem.symm ▸ hRO.hhdr.2.2.2.2.2]
    refine ⟨_, hst, hs1mem, rfl, rfl, hs1Val, hs1Ans, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
      fun r hr hB hA ↦ ?_⟩
    have h1 : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
    have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
    simp only [Data.set, Function.update_of_ne hB, Function.update_of_ne h2,
      Function.update_of_ne h1]
    exact hs1Hi r hr hA
  obtain ⟨s2, hs2, hs2mem, hs2Key, hs2Base, hs2Val, hs2Ans, hs2C, hs2Hi⟩ := hp2
  have hp3 : ∃ s3, ExecWithin (B := .standard) width (ram[
        dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
        dqTail ← *dqExtra0; dqExtra1 ← #0 ]) s2 s3 4 ∧
      s3.mem = x.mem ∧ s3.regs dqHead = deq2DSize m n ∧ s3.regs dqTail = σ ∧
      s3.regs dqExtra1 = 0 ∧ s3.regs dqKey = i * n + j ∧ s3.regs dqBase = hdrBase + 8 + 2 * σ ∧
      s3.regs dqVal = alphaRDP v w rightFn i j ∧
      s3.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
      DeqConstEnv s3 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 → s3.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
        dqTail ← *dqExtra0; dqExtra1 ← #0 ]) s2
        ((((s2.set dqHead (hdrBase + 1)).set dqHead (deq2DSize m n)).set dqTail σ).set
          dqExtra1 0) 4 := by
      wram_exec [(hs2Hi dqExtra0 (by decide) (by decide) (by decide)).trans hT, hs2C.hone,
        hs2mem.symm ▸ hRO.hhdr.2.1, hs2mem.symm ▸ hRO.hhdr.1]
    refine ⟨_, hst, hs2mem, rfl, rfl, rfl, hs2Key, hs2Base, hs2Val, hs2Ans,
      ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hr hB hA hE ↦ ?_⟩
    have h1 : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
    have h2 : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
    simp only [Data.set, Function.update_of_ne hE, Function.update_of_ne h2,
      Function.update_of_ne h1]
    exact hs2Hi r hr hB hA
  obtain ⟨s3, hs3, hs3mem, hs3Hd, hs3Tl, hs3E, hs3Key, hs3Base, hs3Val, hs3Ans, hs3C, hs3Hi⟩ := hp3
  let WInvAt (k : ℕ) (s : Data 30) : Prop :=
    k ≤ σ ∧ s.regs dqBase = alphaRDeqBlkBase hdrBase m n σ k ∧
    s.regs dqKey = i * n + j ∧ s.regs dqVal = alphaRDP v w rightFn i j ∧
    s.regs dqHead = deq2DSize m n ∧ s.regs dqTail = σ ∧
    s.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
    (∀ a < k, s.mem (alphaRDeqBlkBase hdrBase m n σ a + i * n + j) = alphaRDP v w rightFn i j) ∧
    (∀ addr, (∀ a < k, addr ≠ alphaRDeqBlkBase hdrBase m n σ a + i * n + j) →
      s.mem addr = x.mem addr) ∧
    DeqConstEnv s ∧
    (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 → s.regs r = x.regs r)
  let WInv (s : Data 30) : Prop := ∃ k, s.regs dqExtra1 = k ∧ WInvAt k s
  let WPhi (s : Data 30) : ℕ := (σ - s.regs dqExtra1) * 6
  have hW0 : WInv s3 := ⟨0, hs3E, Nat.zero_le _, by simp [alphaRDeqBlkBase, hs3Base], hs3Key,
    hs3Val, hs3Hd, hs3Tl, hs3Ans, fun _ ha ↦ by omega, fun _ _ ↦ hs3mem ▸ rfl, hs3C, hs3Hi⟩
  obtain ⟨y, hy, hWy, hstop⟩ := ExecWithin.loop_potential (w := width)
    (cond := .lt dqExtra1 dqTail)
    (body := ram[
      dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
      dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) WInv WPhi
    (fun s ⟨k, hsE, hkle, hsBase, hsKey, hsVal, hsHd, hsTl, hsAns, hdone, hkeep, hsC, hsHi⟩ hc ↦ by
      have hk : k < σ := by rw [Cond.holds_lt, hsE, hsTl] at hc; exact hc
      have hD_le : (k + 1) * deq2DSize m n ≤ σ * deq2DSize m n := Nat.mul_le_mul_right _ hk
      have hD_mul : k * deq2DSize m n + deq2DSize m n = (k + 1) * deq2DSize m n := by ring
      have hij_lt : i * n + j < deq2DSize m n := by
        have := matIdx_lt hi' hj'; simp only [deq2DSize_eq]; omega
      have hFaddr : Fits width (alphaRDeqBlkBase hdrBase m n σ k + (i * n + j)) := hFit.of_le (by
        unfold alphaRDeqBlkBase alphaRDeqTotalSize; omega)
      have hFnext : Fits width (alphaRDeqBlkBase hdrBase m n σ k + deq2DSize m n) := hFit.of_le (by
        unfold alphaRDeqBlkBase alphaRDeqTotalSize; omega)
      have hFk1 : Fits width (k + 1) := hF_hdr.of_le (by omega)
      have hst : ExecWithin (B := .standard) width (ram[
          dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
          dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) s
          ((((s.set dqS0 (alphaRDeqBlkBase hdrBase m n σ k + (i * n + j))).write
            (alphaRDeqBlkBase hdrBase m n σ k + (i * n + j)) (alphaRDP v w rightFn i j)).set
            dqBase (alphaRDeqBlkBase hdrBase m n σ k + deq2DSize m n)).set
            dqExtra1 (k + 1)) 4 := by wram_exec [hsBase, hsKey, hsVal, hsHd, hsE, hsC.hone]
      have ha_eq : alphaRDeqBlkBase hdrBase m n σ k + (i * n + j) =
          alphaRDeqBlkBase hdrBase m n σ k + i * n + j := by omega
      refine ⟨_, 4, hst, ⟨k + 1, rfl, by omega,
        (by change alphaRDeqBlkBase hdrBase m n σ k + deq2DSize m n = _
            unfold alphaRDeqBlkBase; omega), hsKey, hsVal, hsHd, hsTl, hsAns,
        fun a ha ↦ by
          change Function.update s.mem _ _ _ = _
          rw [ha_eq]
          by_cases hak : a = k
          · subst hak; rw [Function.update_self]
          · rw [Function.update_of_ne]
            · exact hdone a (by omega)
            · intro heq
              have hlt : a < k := by omega
              have h1 : (a + 1) * deq2DSize m n ≤ k * deq2DSize m n := Nat.mul_le_mul_right _ hlt
              have h2 : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by ring
              unfold alphaRDeqBlkBase at heq; omega,
        fun addr hne ↦ by
          change Function.update s.mem _ _ addr = x.mem addr
          rw [ha_eq, Function.update_of_ne (hne k (Nat.lt_succ_self k))]
          exact hkeep addr fun a ha ↦ hne a (by omega),
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
        fun r hr hB hA hE' ↦ by
          have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [Data.set, Data.write, Function.update_of_ne hE', Function.update_of_ne hB,
            Function.update_of_ne h1]
          exact hsHi r hr hB hA hE'⟩, by
          dsimp only [WPhi]; rw [hsE]; change 4 + 2 + (σ - (k + 1)) * 6 ≤ (σ - k) * 6
          have : σ - k = (σ - (k + 1)) + 1 := by omega
          omega⟩) hW0
  rcases hWy with ⟨kEnd, hyE, _, _, _, _, _, hyTl, hyAns, hydone, hykeep, hyC, hyHi⟩
  have hkEnd : kEnd = σ := by rw [Cond.holds_lt, hyE, hyTl] at hstop; omega
  rw [hkEnd] at hydone hykeep
  exact ⟨y, (hs0.seq (hs1.seq (hs2.seq (hs3.seq hy)))).mono (by
    dsimp only [WPhi]; rw [hs3E, Nat.sub_zero]; omega), hyAns, hydone, hykeep, hyC, hyHi⟩

/-- Full `O(N * σ)` execution certificate for `alphaRDeqMainCode`: computes
`matMaxPrefix (alphaRDP v w rightFn) n (m * n)` in `dqAns`. -/
public theorem exec_alphaRDeq {vBase wBase gcBase hdrBase σ width : ℕ}
    {v w : List ℕ} {rightFn : ℕ → GapConstraint} {x : Data 30}
    (hm : 1 ≤ v.length) (hmn : v.length ≤ w.length) (hσ : 1 ≤ σ)
    (hva : ∀ c ∈ v, c < σ) (hvalid : ∀ c < σ, (rightFn c).Valid w.length)
    (hC : DeqConstEnv x) (hM : x.regs dqM = v.length) (hN : x.regs dqN = w.length)
    (hVB : x.regs dqVBase = vBase) (hWB : x.regs dqWBase = wBase)
    (hT : x.regs dqExtra0 = hdrBase)
    (hRO : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn x.mem)
    (hZero : ∀ k, 6 ≤ k → k < alphaRDeqTotalSize v.length w.length σ → x.mem (hdrBase + k) = 0)
    (hFit : Fits width (hdrBase + alphaRDeqTotalSize v.length w.length σ + 8))
    (hFitV : ∀ a ∈ v, Fits width a) (hFitW : ∀ b ∈ w, Fits width b) :
    ∃ y, ExecWithin width alphaRDeqMainCode x y
        (v.length * (w.length * (234 * σ + 36) + 7 * σ + 18) + 6) ∧
      y.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) w.length (v.length * w.length) := by
  set m := v.length
  set n := w.length
  have hinit : ExecWithin (B := .standard) width (ram[ dqI ← #0; dqAns ← #0 ]) x
      ((x.set dqI 0).set dqAns 0) 2 := by wram_exec
  let s0 := (x.set dqI 0).set dqAns 0
  let RowInvAt (i : ℕ) (s : Data 30) : Prop :=
    i ≤ m ∧
    s.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n) ∧
    AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn s.mem ∧
    AlphaRMatPre hdrBase v w σ rightFn i 0 s.mem ∧
    (∀ a < σ, Deq2DColsState (alphaRDeqBlkBase hdrBase m n σ a) m n
      ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i 0 s.mem) ∧
    DeqConstEnv s ∧
    s.regs dqM = m ∧ s.regs dqN = n ∧ s.regs dqVBase = vBase ∧ s.regs dqWBase = wBase ∧
    s.regs dqExtra0 = hdrBase
  let OuterInv (s : Data 30) : Prop := ∃ i, s.regs dqI = i ∧ RowInvAt i s
  let OuterPhi (s : Data 30) : ℕ :=
    (m - s.regs dqI) * (n * (234 * σ + 36) + 7 * σ + 18) +
      16 * alphaRColPot hdrBase m n σ s.mem
  have h0a : ∀ a < σ, ∀ k < deq2DSize m n, s0.mem (alphaRDeqBlkBase hdrBase m n σ a + k) = 0 := by
    intro a ha k hk
    have h1 : (a + 1) * deq2DSize m n ≤ σ * deq2DSize m n := Nat.mul_le_mul_right _ ha
    have h2 : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by ring
    have heq : alphaRDeqBlkBase hdrBase m n σ a + k =
        hdrBase + (8 + 2 * σ + a * deq2DSize m n + k) := by unfold alphaRDeqBlkBase; omega
    rw [heq]; exact hZero _ (by omega) (by unfold alphaRDeqTotalSize; omega)
  have hO0 : OuterInv s0 := ⟨0, rfl, Nat.zero_le _, by simp [s0, matMaxPrefix_zero], hRO,
    fun _ _ _ _ _ _ h ↦ by omega, fun a ha ↦ (deq2DColsState_zero_init (h0a a ha)).1,
    ⟨hC.hzero, hC.hone, hC.htwo⟩, hM, hN, hVB, hWB, hT⟩
  have hPot0 : alphaRColPot hdrBase m n σ s0.mem = 0 :=
    Finset.sum_eq_zero fun a ha ↦
      (deq2DColsState_zero_init (l₁ := 1) (u₁ := 1) (M := alphaRDP v w rightFn)
        (h0a a (Finset.mem_range.mp ha))).2
  obtain ⟨y, hy, hOy, hstop⟩ := ExecWithin.loop_potential (w := width) (cond := .lt dqI dqM)
    (body := .seq alphaRDeqResetCode
      (.seq (ram[ dqJ ← #0 ])
        (.seq (.loop (.lt dqJ dqN)
            (.seq (ram[
                dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0;
                dqFlag ← *dqExtra0; dqExtra1 ← #0 ])
              (.seq (.loop (.lt dqExtra1 dqFlag) alphaRDeqStepCode')
                (.seq alphaRDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))))
          (ram[ dqI ← dqI + dqOne ])))) OuterInv OuterPhi
    (fun s ⟨i, hsI, hile, hsAns, hsRO, hsMat, hsCols, hsC, hsM, hsN, hsVB, hsWB, hsT⟩ hc ↦ by
      have hi : i < m := by rw [Cond.holds_lt, hsI, hsM] at hc; exact hc
      obtain ⟨s1, hs1, hs1zero, hs1Mod, hs1C, hs1Hi⟩ := exec_alphaRDeqReset hsC hsT
        hsRO.hhdr.1 hsRO.hhdr.2.2.2.1 hsRO.hhdr.2.2.2.2.1 hFit
      have hs1_out : ∀ addr, addr < hdrBase + 8 ∨ hdrBase + 8 + 2 * σ ≤ addr →
          s1.mem addr = s.mem addr := fun addr h ↦
        hs1Mod addr (by simp only [Block.mem_footprint, Block.Owns]; omega)
      have hj0 : ExecWithin (B := .standard) width (ram[ dqJ ← #0 ]) s1 (s1.set dqJ 0) 1 := by
        wram_exec
      let sa := s1.set dqJ 0
      let ColInvAt (j : ℕ) (t : Data 30) : Prop :=
        j ≤ n ∧
        t.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) ∧
        AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn t.mem ∧
        AlphaRMatPre hdrBase v w σ rightFn i j t.mem ∧
        (∀ a < σ, Deq2DColsState (alphaRDeqBlkBase hdrBase m n σ a) m n
          ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j t.mem) ∧
        (∀ a < σ, Deq2DRowState (alphaRDeqBlkBase hdrBase m n σ a) m n
          ((rightFn a).lower + 1) ((rightFn a).upper + 1)
          ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j
          (t.mem (hdrBase + 8 + a)) (t.mem (hdrBase + 8 + σ + a)) t.mem) ∧
        DeqConstEnv t ∧ t.regs dqI = i ∧ t.regs dqM = m ∧ t.regs dqN = n ∧
        t.regs dqVBase = vBase ∧ t.regs dqWBase = wBase ∧ t.regs dqExtra0 = hdrBase
      let InnerInv (t : Data 30) : Prop := ∃ j, t.regs dqJ = j ∧ ColInvAt j t
      let InnerPhi (t : Data 30) : ℕ :=
        (n - t.regs dqJ) * (234 * σ + 36) +
          16 * (alphaRColPot hdrBase m n σ t.mem + alphaRRowPot hdrBase σ t.mem)
      have hI0 : InnerInv sa := ⟨0, rfl, Nat.zero_le _,
        by change s1.regs dqAns = _; rw [hs1Hi dqAns (by decide) (by decide), hsAns]; simp,
        hsRO.of_ge6 (fun addr hlt ↦ hs1_out addr (Or.inl (by omega))),
        fun a ha r hr c hc hpre ↦ by
          change s1.mem _ = _; rw [hs1_out _ (Or.inr (by unfold alphaRDeqBlkBase; omega))]
          exact hsMat a ha r hr c hc (by omega),
        fun a ha ↦ (hsCols a ha).of_mem_eq (by omega) hi (by omega) fun addr h1 _ ↦
          hs1_out addr (Or.inr (by unfold alphaRDeqBlkBase at h1; omega)),
        fun a ha ↦ by
          change Deq2DRowState _ _ _ _ _ _ _ _ _ _ (s1.mem _) (s1.mem _) s1.mem
          rw [(hs1zero a ha).1, (hs1zero a ha).2]
          exact Deq2DRowState.empty,
        ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
        (hs1Hi dqI (by decide) (by decide)).trans hsI,
        (hs1Hi dqM (by decide) (by decide)).trans hsM,
        (hs1Hi dqN (by decide) (by decide)).trans hsN,
        (hs1Hi dqVBase (by decide) (by decide)).trans hsVB,
        (hs1Hi dqWBase (by decide) (by decide)).trans hsWB,
        (hs1Hi dqExtra0 (by decide) (by decide)).trans hsT⟩
      have hsa_pot : alphaRColPot hdrBase m n σ sa.mem = alphaRColPot hdrBase m n σ s.mem ∧
          alphaRRowPot hdrBase σ sa.mem = 0 := by
        refine ⟨Finset.sum_congr rfl fun a _ ↦ colDeqPot_of_mem_eq fun addr h1 _ ↦
            hs1_out addr (Or.inr (by unfold alphaRDeqBlkBase at h1; omega)),
          Finset.sum_eq_zero fun a ha ↦ ?_⟩
        rw [Finset.mem_range] at ha
        change s1.mem _ - s1.mem _ = 0; rw [(hs1zero a ha).1, (hs1zero a ha).2]
      obtain ⟨sb, T_in, hsb, hIsb, hstopJ, hpot_in⟩ := ExecWithin.loop_potential_retain
        (w := width) (cond := .lt dqJ dqN)
        (body := .seq (ram[
            dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0;
            dqFlag ← *dqExtra0; dqExtra1 ← #0 ])
          (.seq (.loop (.lt dqExtra1 dqFlag) alphaRDeqStepCode')
            (.seq alphaRDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))) InnerInv InnerPhi
        (fun t ⟨j, htJ, hjle, htAns, htRO, htMat, htCols, htRow, htC, htI, htM, htN, htVB, htWB,
            htT⟩ hcj ↦ by
          have hj : j < n := by rw [Cond.holds_lt, htJ, htN] at hcj; exact hcj
          have hFhdr : Fits width (hdrBase + 8 + 2 * σ) := hFit.of_le (by
            unfold alphaRDeqTotalSize; omega)
          have hFsig : Fits width σ := hFhdr.of_le (by omega)
          have hinitA : ExecWithin (B := .standard) width (ram[
              dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0;
              dqFlag ← *dqExtra0; dqExtra1 ← #0 ]) t
              (((((t.set dqS0 5).set dqS0 (hdrBase + 5)).set dqBase (hdrBase + 8 + 2 * σ)).set
                dqFlag σ).set dqExtra1 0) 5 := by
            wram_exec [htT, htRO.hhdr.2.2.2.2.2, htRO.hhdr.1]
          let ta := ((((t.set dqS0 5).set dqS0 (hdrBase + 5)).set
            dqBase (hdrBase + 8 + 2 * σ)).set dqFlag σ).set dqExtra1 0
          let AInvAt (k : ℕ) (u : Data 30) : Prop :=
            k ≤ σ ∧ u.regs dqBase = alphaRDeqBlkBase hdrBase m n σ k ∧ u.regs dqFlag = σ ∧
            AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn u.mem ∧
            AlphaRMatPre hdrBase v w σ rightFn i j u.mem ∧
            (∀ a < k, Deq2DColsState (alphaRDeqBlkBase hdrBase m n σ a) m n
              ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i (j +
                1) u.mem ∧
              Deq2DRowState (alphaRDeqBlkBase hdrBase m n σ a) m n
                ((rightFn a).lower + 1) ((rightFn a).upper + 1)
                ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i (j + 1)
                (u.mem (hdrBase + 8 + a)) (u.mem (hdrBase + 8 + σ + a)) u.mem) ∧
            (∀ a, k ≤ a → a < σ → Deq2DColsState (alphaRDeqBlkBase hdrBase m n σ a) m n
              ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j u.mem ∧
              Deq2DRowState (alphaRDeqBlkBase hdrBase m n σ a) m n
                ((rightFn a).lower + 1) ((rightFn a).upper + 1)
                ((rightFn a).lower + 1) ((rightFn a).upper + 1) (alphaRDP v w rightFn) i j
                (u.mem (hdrBase + 8 + a)) (u.mem (hdrBase + 8 + σ + a)) u.mem) ∧
            (v[i]'hi < k → u.mem (hdrBase + 6) =
              1 + rectWindowMax (alphaRDP v w rightFn)
                ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1)
                ((rightFn (v[i]'hi)).lower + 1) ((rightFn (v[i]'hi)).upper + 1) i j) ∧
            DeqConstEnv u ∧ u.regs dqI = i ∧ u.regs dqJ = j ∧ u.regs dqM = m ∧ u.regs dqN = n ∧
            u.regs dqVBase = vBase ∧ u.regs dqWBase = wBase ∧
            u.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) ∧
            u.regs dqExtra0 = hdrBase
          let AInv (u : Data 30) : Prop := ∃ k, u.regs dqExtra1 = k ∧ AInvAt k u
          let APhi (u : Data 30) : ℕ :=
            (σ - u.regs dqExtra1) * 226 +
              16 * (alphaRColPot hdrBase m n σ u.mem + alphaRRowPot hdrBase σ u.mem)
          have hA0 : AInv ta := ⟨0, rfl, Nat.zero_le _,
            by change hdrBase + 8 + 2 * σ = _; simp only [alphaRDeqBlkBase]; omega,
            rfl,
            htRO, htMat, fun _ ha ↦ by omega, fun a _ ha ↦ ⟨htCols a ha, htRow a ha⟩,
            fun hlt ↦ by omega, ⟨htC.hzero, htC.hone, htC.htwo⟩, htI, htJ, htM, htN, htVB, htWB,
            htAns, htT⟩
          obtain ⟨tb, Ta, htb, hAtb, hstopA, hpotA⟩ := ExecWithin.loop_potential_retain
            (w := width) (cond := .lt dqExtra1 dqFlag) (body := alphaRDeqStepCode') AInv APhi
            (fun u ⟨a, huE, hale, huBase, huFl, huRO, huMat, huDone, huRem, huCand, huC, huI, huJ,
                huM, huN, huVB, huWB, huAns, huT⟩ hca ↦ by
              have ha : a < σ := by rw [Cond.holds_lt, huE, huFl] at hca; exact hca
              obtain ⟨u', Ts, hu', hpotS, hu'Base, hu'E, hu'Fl, hu'ColsA, hu'RowA, hu'CandEq,
                hu'CandNe, hu'Other, hu'C, hu'Hi⟩ := exec_alphaRDeqStep hi hj ha hmn hva hvalid
                huC huBase huM huN huI huJ huVB huT huE huRO huMat
                (huRem a le_rfl ha).1 (huRem a le_rfl ha).2 hFit
              have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
              have h2mn : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
              change Ts + 16 * (colDeqPot (alphaRDeqBlkBase hdrBase m n σ a) m n u'.mem +
                  (u'.mem (hdrBase + 8 + σ + a) - u'.mem (hdrBase + 8 + a))) ≤
                16 * (colDeqPot (alphaRDeqBlkBase hdrBase m n σ a) m n u.mem +
                  (u.mem (hdrBase + 8 + σ + a) - u.mem (hdrBase + 8 + a))) + 224 at hpotS
              change ∀ addr, addr ≠ hdrBase + 6 → addr ≠ hdrBase + 8 + a →
                addr ≠ hdrBase + 8 + σ + a →
                addr ∉ (Block.mk (alphaRDeqBlkBase hdrBase m n σ a + m * n)
                  (2 * m * n + 5 * n)).footprint → u'.mem addr = u.mem addr at hu'Other
              have hblk_disj : ∀ b < σ, b ≠ a → ∀ addr,
                  alphaRDeqBlkBase hdrBase m n σ b ≤ addr →
                  addr < alphaRDeqBlkBase hdrBase m n σ b + deq2DSize m n →
                  u'.mem addr = u.mem addr := fun b hb hne addr h1 h2 ↦ by
                refine hu'Other addr (by unfold alphaRDeqBlkBase at h1; omega)
                  (by unfold alphaRDeqBlkBase at h1; omega)
                  (by unfold alphaRDeqBlkBase at h1; omega) ?_
                simp only [Block.mem_footprint, Block.Owns]
                intro ⟨h3, h4⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hmul : (b + 1) * deq2DSize m n ≤ a * deq2DSize m n :=
                    Nat.mul_le_mul_right _ hlt
                  have hmul2 : b * deq2DSize m n + deq2DSize m n = (b + 1) * deq2DSize m n := by
                    ring
                  unfold alphaRDeqBlkBase at h2 h3; omega
                · have hmul : (a + 1) * deq2DSize m n ≤ b * deq2DSize m n :=
                    Nat.mul_le_mul_right _ hgt
                  have hmul2 : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by
                    ring
                  have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
                  unfold alphaRDeqBlkBase at h1 h4; omega
              have hu'RO : AlphaRDeqReadOnly vBase wBase gcBase hdrBase v w σ rightFn u'.mem :=
                huRO.of_ge6 fun addr hlt ↦ hu'Other addr (by omega) (by omega) (by omega)
                  (by simp only [Block.mem_footprint, Block.Owns]; unfold alphaRDeqBlkBase; omega)
              have hu'Mat : AlphaRMatPre hdrBase v w σ rightFn i j u'.mem :=
                fun b hb r hr c hc hpre ↦ by
                  have hr' : r < m := hr
                  have hc' : c < n := hc
                  change u'.mem (alphaRDeqBlkBase hdrBase m n σ b + r * n + c) = _
                  by_cases hba : b = a
                  · subst hba
                    rw [hu'Other _ (by unfold alphaRDeqBlkBase; omega)
                      (by unfold alphaRDeqBlkBase; omega) (by unfold alphaRDeqBlkBase; omega)
                      (by
                        simp only [Block.mem_footprint, Block.Owns]
                        have := matIdx_lt hr' hc'; omega)]
                    exact huMat b hb r hr c hc hpre
                  · rw [hblk_disj b hb hba _ (by omega)
                      (by have := matIdx_lt hr' hc'; simp only [deq2DSize_eq]; omega)]
                    exact huMat b hb r hr c hc hpre
              have hpot_step : Ts + 2 + APhi u' ≤ APhi u := by
                dsimp only [APhi]; rw [hu'E, huE]
                have hcol_diff :
                    alphaRColPot hdrBase m n σ u'.mem +
                      colDeqPot (alphaRDeqBlkBase hdrBase m n σ a) m n u.mem =
                    alphaRColPot hdrBase m n σ u.mem +
                      colDeqPot (alphaRDeqBlkBase hdrBase m n σ a) m n u'.mem := by
                  unfold alphaRColPot
                  have hmemA : a ∈ Finset.range σ := Finset.mem_range.mpr ha
                  rw [← Finset.add_sum_erase _ _ hmemA,
                    ← Finset.add_sum_erase _
                      (fun b ↦ colDeqPot (alphaRDeqBlkBase hdrBase m n σ b) m n u.mem) hmemA]
                  have hsum_eq :
                      ((Finset.range σ).erase a).sum
                        (fun b ↦ colDeqPot (alphaRDeqBlkBase hdrBase m n σ b) m n u'.mem) =
                      ((Finset.range σ).erase a).sum
                        (fun b ↦ colDeqPot (alphaRDeqBlkBase hdrBase m n σ b) m n u.mem) := by
                    refine Finset.sum_congr rfl fun b hb ↦ ?_
                    rw [Finset.mem_erase, Finset.mem_range] at hb
                    exact colDeqPot_of_mem_eq fun addr h1 h2 ↦
                      hblk_disj b hb.2 hb.1 addr (by omega) (by simp only [deq2DSize_eq]; omega)
                  rw [hsum_eq]; omega
                have hrow_diff :
                    alphaRRowPot hdrBase σ u'.mem +
                      (u.mem (hdrBase + 8 + σ + a) - u.mem (hdrBase + 8 + a)) =
                    alphaRRowPot hdrBase σ u.mem +
                      (u'.mem (hdrBase + 8 + σ + a) - u'.mem (hdrBase + 8 + a)) := by
                  unfold alphaRRowPot
                  have hmemA : a ∈ Finset.range σ := Finset.mem_range.mpr ha
                  rw [← Finset.add_sum_erase _ _ hmemA,
                    ← Finset.add_sum_erase _ (fun b ↦ u.mem (hdrBase + 8 + σ + b) -
                      u.mem (hdrBase + 8 + b)) hmemA]
                  have hsum_eq :
                      ((Finset.range σ).erase a).sum (fun b ↦
                        u'.mem (hdrBase + 8 + σ + b) - u'.mem (hdrBase + 8 + b)) =
                      ((Finset.range σ).erase a).sum (fun b ↦
                        u.mem (hdrBase + 8 + σ + b) - u.mem (hdrBase + 8 + b)) := by
                    refine Finset.sum_congr rfl fun b hb ↦ ?_
                    rw [Finset.mem_erase, Finset.mem_range] at hb
                    rw [hu'Other _ (by omega) (by omega) (by omega) (by
                          simp only [Block.mem_footprint, Block.Owns]
                          unfold alphaRDeqBlkBase; omega),
                      hu'Other _ (by omega) (by omega) (by omega) (by
                          simp only [Block.mem_footprint, Block.Owns]
                          unfold alphaRDeqBlkBase; omega)]
                  rw [hsum_eq]; omega
                have hsub : σ - a = (σ - (a + 1)) + 1 := by omega
                rw [hsub, Nat.add_mul, Nat.one_mul]; omega
              have hRowPtr_other : ∀ b < σ, b ≠ a →
                  u'.mem (hdrBase + 8 + b) = u.mem (hdrBase + 8 + b) ∧
                  u'.mem (hdrBase + 8 + σ + b) = u.mem (hdrBase + 8 + σ + b) := fun b _ hba ↦
                ⟨hu'Other _ (by omega) (by omega) (by omega) (by
                    simp only [Block.mem_footprint, Block.Owns]; unfold alphaRDeqBlkBase; omega),
                 hu'Other _ (by omega) (by omega) (by omega) (by
                    simp only [Block.mem_footprint, Block.Owns]; unfold alphaRDeqBlkBase; omega)⟩
              refine ⟨u', Ts, hu', ⟨a + 1, hu'E, by omega, hu'Base, hu'Fl, hu'RO, hu'Mat,
                fun b hb ↦ by
                  by_cases hba : b = a
                  · subst hba; exact ⟨hu'ColsA, hu'RowA⟩
                  · obtain ⟨hC_b, hR_b⟩ := huDone b (by omega)
                    obtain ⟨hRH_b, hRT_b⟩ := hRowPtr_other b (by omega) hba
                    exact ⟨hC_b.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
                        hblk_disj b (by omega) hba addr (by omega)
                          (by simp only [deq2DSize_eq]; omega),
                      (by rw [hRH_b, hRT_b]
                          exact hR_b.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
                            hblk_disj b (by omega) hba addr (by omega)
                              (by simp only [deq2DSize_eq]; omega))⟩,
                fun b hb1 hb2 ↦ by
                  have hba : b ≠ a := by omega
                  obtain ⟨hC_b, hR_b⟩ := huRem b (by omega) hb2
                  obtain ⟨hRH_b, hRT_b⟩ := hRowPtr_other b hb2 hba
                  exact ⟨hC_b.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
                      hblk_disj b hb2 hba addr (by omega) (by simp only [deq2DSize_eq]; omega),
                    (by rw [hRH_b, hRT_b]
                        exact hR_b.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
                          hblk_disj b hb2 hba addr (by omega)
                            (by simp only [deq2DSize_eq]; omega))⟩,
                fun hlt ↦ by
                  by_cases hav : a = v[i]'hi
                  · exact hav ▸ hu'CandEq hav
                  · rw [hu'CandNe hav]; exact huCand (by omega),
                hu'C,
                (hu'Hi dqI (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huI,
                (hu'Hi dqJ (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huJ,
                (hu'Hi dqM (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huM,
                (hu'Hi dqN (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huN,
                (hu'Hi dqVBase (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huVB,
                (hu'Hi dqWBase (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huWB,
                (hu'Hi dqAns (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huAns,
                (hu'Hi dqExtra0 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).trans huT⟩,
                hpot_step⟩) hA0
          rcases hAtb with ⟨aEnd, htbE, _, _, htbFl, htbRO, htbMat, htbDone, _, htbCand, htbC,
            htbI, htbJ, htbM, htbN, htbVB, htbWB, htbAns, htbT⟩
          have haEnd : aEnd = σ := by rw [Cond.holds_lt, htbE, htbFl] at hstopA; omega
          rw [haEnd] at htbDone htbCand
          obtain ⟨tc, htc, htcAns, htcWr, htcKeep, htcC, htcHi⟩ := exec_alphaRDeqWrite
            hmn hi hj hσ hva hvalid htbC htbN htbI htbJ htbVB htbWB htbAns htbT htbRO
            (htbCand (hva _ (List.getElem_mem hi))) hFit
            ⟨hFitV _ (List.getElem_mem hi), hFitW _ (List.getElem_mem hj)⟩
          have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
          have hD1 : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ hσ
          change tc.regs dqAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) at htcAns
          change ∀ a < σ, tc.mem (alphaRDeqBlkBase hdrBase m n σ a + i * n + j) =
            alphaRDP v w rightFn i j at htcWr
          change ∀ addr, (∀ a < σ, addr ≠ alphaRDeqBlkBase hdrBase m n σ a + i * n + j) →
            tc.mem addr = tb.mem addr at htcKeep
          have hFj1 : Fits width (j + 1) := hFit.of_le (by
            simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
          have hincJ : ExecWithin (B := .standard) width (ram[ dqJ ← dqJ + dqOne ]) tc
              (tc.set dqJ (j + 1)) 1 := by
            wram_exec [(htcHi dqJ (by decide) (by decide) (by decide) (by decide)).trans htbJ,
              htcC.hone]
          have htc_nonmat : ∀ a < σ, ∀ addr,
              alphaRDeqBlkBase hdrBase m n σ a + m * n ≤ addr →
              addr < alphaRDeqBlkBase hdrBase m n σ a + deq2DSize m n →
              tc.mem addr = tb.mem addr := fun a ha addr h1 h2 ↦
            htcKeep addr fun b hb heq ↦ by
              have hij_lt : i * n + j < m * n := matIdx_lt hi hj
              rcases lt_trichotomy b a with hlt | rfl | hgt
              · have hmul : (b + 1) * deq2DSize m n ≤ a * deq2DSize m n :=
                  Nat.mul_le_mul_right _ hlt
                have hmul2 : b * deq2DSize m n + deq2DSize m n = (b + 1) * deq2DSize m n := by ring
                have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
                unfold alphaRDeqBlkBase at h1 heq; omega
              · omega
              · have hmul : (a + 1) * deq2DSize m n ≤ b * deq2DSize m n :=
                  Nat.mul_le_mul_right _ hgt
                have hmul2 : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by ring
                have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
                unfold alphaRDeqBlkBase at h2 heq; omega
          have htc_rowptr : ∀ a < σ, tc.mem (hdrBase + 8 + a) = tb.mem (hdrBase + 8 + a) ∧
              tc.mem (hdrBase + 8 + σ + a) = tb.mem (hdrBase + 8 + σ + a) := fun a _ ↦
            ⟨htcKeep _ fun b _ ↦ by unfold alphaRDeqBlkBase; omega,
             htcKeep _ fun b _ ↦ by unfold alphaRDeqBlkBase; omega⟩
          have htc_colPot : alphaRColPot hdrBase m n σ tc.mem =
              alphaRColPot hdrBase m n σ tb.mem :=
            Finset.sum_congr rfl fun a ha ↦ colDeqPot_of_mem_eq fun addr h1 h2 ↦
              htc_nonmat a (Finset.mem_range.mp ha) addr (by omega)
                (by simp only [deq2DSize_eq]; omega)
          have htc_rowPot : alphaRRowPot hdrBase σ tc.mem = alphaRRowPot hdrBase σ tb.mem :=
            Finset.sum_congr rfl fun a ha ↦ by
              rw [Finset.mem_range] at ha
              rw [(htc_rowptr a ha).1, (htc_rowptr a ha).2]
          have hpotA_clean :
              Ta + 16 * (alphaRColPot hdrBase m n σ tb.mem + alphaRRowPot hdrBase σ tb.mem) ≤
                226 * σ + 2 +
                  16 * (alphaRColPot hdrBase m n σ t.mem + alphaRRowPot hdrBase σ t.mem) := by
            dsimp only [APhi] at hpotA
            rw [htbE, haEnd, Nat.sub_self, Nat.zero_mul, Nat.zero_add,
              show ta.regs dqExtra1 = 0 from rfl, show ta.mem = t.mem from rfl,
              Nat.sub_zero] at hpotA
            have hmul : σ * 226 = 226 * σ := Nat.mul_comm σ 226
            change Ta + 16 * _ ≤ σ * 226 + 16 * _ + 2 at hpotA
            omega
          refine ⟨tc.set dqJ (j + 1), 5 + Ta + (6 * σ + 24) + 1,
            (hinitA.seq (htb.seq (htc.seq hincJ))).mono (by omega),
            ⟨j + 1, rfl, by omega, htcAns,
              htbRO.of_ge6 (fun addr hlt ↦ htcKeep addr fun b _ ↦ by
                unfold alphaRDeqBlkBase; omega),
              fun a ha r hr c hc hpre ↦ by
                have hr' : r < m := hr
                have hc' : c < n := hc
                change tc.mem (alphaRDeqBlkBase hdrBase m n σ a + r * n + c) = _
                by_cases hrc : r = i ∧ c = j
                · rw [hrc.1, hrc.2]; exact htcWr a ha
                · rw [htcKeep _ fun b hb heq ↦ by
                    have hlt1 := matIdx_lt hr' hc'
                    have hlt2 := matIdx_lt hi hj
                    have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
                    rcases lt_trichotomy b a with hlt | rfl | hgt
                    · have h1 : (b + 1) * deq2DSize m n ≤ a * deq2DSize m n :=
                        Nat.mul_le_mul_right _ hlt
                      have h2 : b * deq2DSize m n + deq2DSize m n = (b + 1) * deq2DSize m n := by
                        ring
                      have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
                      unfold alphaRDeqBlkBase at heq; omega
                    · have := matIdx_inj hc' hj heq; omega
                    · have h1 : (a + 1) * deq2DSize m n ≤ b * deq2DSize m n :=
                        Nat.mul_le_mul_right _ hgt
                      have h2 : a * deq2DSize m n + deq2DSize m n = (a + 1) * deq2DSize m n := by
                        ring
                      have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
                      unfold alphaRDeqBlkBase at heq; omega]
                  exact htbMat a ha r hr c hc (by omega),
              fun a ha ↦ (htbDone a ha).1.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
                htc_nonmat a ha addr h1 (by simp only [deq2DSize_eq]; omega),
              fun a ha ↦ by
                change Deq2DRowState _ _ _ _ _ _ _ _ _ _ (tc.mem _) (tc.mem _) tc.mem
                rw [(htc_rowptr a ha).1, (htc_rowptr a ha).2]
                exact (htbDone a ha).2.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
                  htc_nonmat a ha addr (by omega) (by simp only [deq2DSize_eq]; omega),
              ⟨htcC.hzero, htcC.hone, htcC.htwo⟩,
              (htcHi dqI (by decide) (by decide) (by decide) (by decide)).trans htbI,
              (htcHi dqM (by decide) (by decide) (by decide) (by decide)).trans htbM,
              (htcHi dqN (by decide) (by decide) (by decide) (by decide)).trans htbN,
              (htcHi dqVBase (by decide) (by decide) (by decide) (by decide)).trans htbVB,
              (htcHi dqWBase (by decide) (by decide) (by decide) (by decide)).trans htbWB,
              (htcHi dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans htbT⟩, by
                dsimp only [InnerPhi]; simp only [Data.set, Function.update_self]
                rw [htJ, htc_colPot, htc_rowPot]
                have hsub : n - j = (n - (j + 1)) + 1 := by omega
                rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩) hI0
      rcases hIsb with ⟨jEnd, hsbJ, _, hsbAns, hsbRO, hsbMat, hsbCols, _, hsbC, hsbI, hsbM, hsbN,
        hsbVB, hsbWB, hsbT⟩
      have hjEnd : jEnd = n := by rw [Cond.holds_lt, hsbJ, hsbN] at hstopJ; omega
      rw [hjEnd] at hsbAns hsbMat hsbCols
      have hFi1 : Fits width (i + 1) := hFit.of_le (by
        have hD1 : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ hσ
        simp only [alphaRDeqTotalSize, deq2DSize_eq] at *; omega)
      have hincI : ExecWithin (B := .standard) width (ram[ dqI ← dqI + dqOne ]) sb
          (sb.set dqI (i + 1)) 1 := by wram_exec [hsbI, hsbC.hone]
      have hin_mul : (i + 1) * n = i * n + n := Nat.succ_mul i n
      refine ⟨sb.set dqI (i + 1), (7 * σ + 12) + 1 + T_in + 1,
        (hs1.seq (hj0.seq (hsb.seq hincI))).mono (by omega),
        ⟨i + 1, rfl, by omega, by rw [hin_mul]; exact hsbAns, hsbRO,
          fun a ha r hr c hc hpre ↦ hsbMat a ha r hr c hc (by omega),
          fun a ha ↦ (hsbCols a ha).nextRow, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
          hsbM, hsbN, hsbVB, hsbWB, hsbT⟩, by
            dsimp only [OuterPhi, InnerPhi] at hpot_in ⊢
            simp only [Data.set, Function.update_self]
            rw [hsbJ, hjEnd, Nat.sub_self, Nat.zero_mul, Nat.zero_add,
              show sa.regs dqJ = 0 from rfl, Nat.sub_zero, hsa_pot.1, hsa_pot.2,
              Nat.add_zero] at hpot_in
            rw [hsI]
            have hsub : m - i = (m - (i + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩) hO0
  rcases hOy with ⟨iEnd, hyI, _, hyAns, _, _, _, _, hyM, _, _, _, _⟩
  have hiEnd : iEnd = m := by rw [Cond.holds_lt, hyI, hyM] at hstop; omega
  rw [hiEnd] at hyAns
  exact ⟨y, (hinit.seq hy).mono (by
    dsimp only [OuterPhi]; rw [show s0.regs dqI = 0 from rfl, Nat.sub_zero, hPot0]; omega), hyAns⟩

end Papers.arxiv_2304_05270
