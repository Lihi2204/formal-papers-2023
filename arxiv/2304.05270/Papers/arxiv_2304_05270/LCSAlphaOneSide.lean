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
public import Papers.arxiv_2304_05270.LCSAlphaRSparse
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Word-RAM Algorithms for `LCS-ΣR` and `LCS-ΣL`

Combines the dynamic 2D square sparse table engine (`LCSAlphaRSparse`) and the Lemma 4
multi-deque engine (`LCSAlphaRDeq`) via a runtime branch on `Nat.log 2 n + 1 < σ` to obtain the
exact uniform Word-RAM algorithms of Section 3.3 (`sec:alphc`, `main.tex:493-497`) of Adamson,
Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`) for one-sided symbol gap constraints:

* `LCS-ΣR` in `O(N * min (log N + 1) σ)` time (`lcsAlphaRProgram`).
* `LCS-ΣL` in `O(N * min (log N + 1) σ)` time (`lcsAlphaLProgram`, by reversing both strings and
  reusing the shared one-sided engine).

## Main definitions

* `addMulCode`: repeated-addition multiplication subroutine reused by `LCSAlpha`.
* `lcsAlphaRProgram`, `lcsAlphaLProgram`: 30-register standard-basis Word-RAM programs.

## Main results

* `uniformComputableInTime_lcsAlphaR`, `uniformComputableInTime_lcsAlphaR_pos`: `LCS-ΣR` in
  `O(N * min (log N + 1) σ)` instructions.
* `uniformComputableInTime_lcsAlphaL`, `uniformComputableInTime_lcsAlphaL_pos`: `LCS-ΣL` in
  `O(N * min (log N + 1) σ)` instructions.
* `lcsAlphaR_nonvacuity_witness`, `lcsAlphaL_nonvacuity_witness`: concrete non-degenerate
  execution witnesses.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Shared Arithmetic and Array-Reversal Subroutines -/

/-- Repeated-addition multiplication `rDst ← rCount * rStep` using loop counter `rIdx` and
constant register `spOne` (`4 * count + 4` instructions). -/
public def addMulCode (rCount rStep rDst rIdx : Fin 30) : Code .standard 30 :=
  .seq (ram[ rDst ← #0; rIdx ← #0 ])
    (.loop (.lt rIdx rCount)
      (ram[ rDst ← rDst + rStep; rIdx ← rIdx + spOne ]))

/-- Exact execution certificate for `addMulCode`. -/
public theorem exec_addMul {rCount rStep rDst rIdx : Fin 30} {count step width : ℕ} {x : Data 30}
    (h1 : rDst ≠ rIdx) (h2 : rCount ≠ rDst) (h3 : rCount ≠ rIdx)
    (h4 : rStep ≠ rDst) (h5 : rStep ≠ rIdx) (h6 : spOne ≠ rDst) (h7 : spOne ≠ rIdx)
    (hOne : x.regs spOne = 1) (hC : x.regs rCount = count) (hS : x.regs rStep = step)
    (hFit : Fits width (count * step + count + 1)) :
    ∃ y, ExecWithin width (addMulCode rCount rStep rDst rIdx) x y (4 * count + 4) ∧
      y.regs rDst = count * step ∧
      y.mem = x.mem ∧
      (∀ r : Fin 30, r ≠ rDst → r ≠ rIdx → y.regs r = x.regs r) := by
  have h0 : ExecWithin (B := .standard) width (ram[ rDst ← #0; rIdx ← #0 ]) x
      ((x.set rDst 0).set rIdx 0) 2 := by wram_exec
  let s0 := (x.set rDst 0).set rIdx 0
  let Inv (s : Data 30) : Prop :=
    ∃ k ≤ count, s.regs rIdx = k ∧ s.regs rDst = k * step ∧ s.mem = x.mem ∧
      (∀ r : Fin 30, r ≠ rDst → r ≠ rIdx → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (count - s.regs rIdx) * 4
  have hI0 : Inv s0 := ⟨0, Nat.zero_le _, by simp [s0], by simp [s0, h1], rfl,
    fun r hr1 hr2 ↦ by simp [s0, Data.set, hr1, hr2]⟩
  obtain ⟨y, hy, ⟨kEnd, hkle, hyI, hyD, hymem, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt rIdx rCount)
      (body := ram[ rDst ← rDst + rStep; rIdx ← rIdx + spOne ]) Inv Φ
      (fun s ⟨k, hkle, hsI, hsD, hsmem, hsKeep⟩ hc ↦ by
        have hk : k < count := by
          rw [Cond.holds_lt, hsI, hsKeep rCount h2 h3, hC] at hc; exact hc
        have hF1 : Fits width (k * step + step) := hFit.of_le (by
          have hmul : (k + 1) * step ≤ count * step := Nat.mul_le_mul_right step hk
          rw [Nat.succ_mul] at hmul; omega)
        have hF2 : Fits width (k + 1) := hFit.of_le (by omega)
        have hstep : ExecWithin (B := .standard) width
            (ram[ rDst ← rDst + rStep; rIdx ← rIdx + spOne ]) s
            ((s.set rDst (k * step + step)).set rIdx (k + 1)) 2 := by
          wram_exec [hsD, hsKeep rStep h4 h5, hS, hsI, hsKeep spOne h6 h7, hOne]
        refine ⟨(s.set rDst (k * step + step)).set rIdx (k + 1), 2, hstep,
          ⟨k + 1, hk, by simp, by simp [h1, Nat.succ_mul], hsmem, fun r hr1 hr2 ↦ by
            simp only [Data.set, Function.update_of_ne hr2, Function.update_of_ne hr1]
            exact hsKeep r hr1 hr2⟩,
          by
            dsimp only [Φ]
            rw [hsI]; simp only [Data.set, Function.update_self]
            have hsub : count - k = (count - (k + 1)) + 1 := by omega
            omega⟩) hI0
  have hkEnd : kEnd = count := by
    rw [Cond.holds_lt, hyI, hyKeep rCount h2 h3, hC] at hstop; omega
  rw [hkEnd] at hyD
  exact ⟨y, (h0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), hyD, hymem, hyKeep⟩

/-- Copies `src[0..len-1]` reversed into `dst[0..len-1]` using scratch registers `spT0..spT3`
(`9 * len + 3` instructions). -/
private def alphaRevArrayCode (rSrc rDst rLen : Fin 30) : Code .standard 30 :=
  .seq (ram[ spT0 ← #0 ])
    (.loop (.lt spT0 rLen)
      (ram[
        spT1 ← rLen - spOne; spT1 ← spT1 - spT0;
        spT1 ← rSrc + spT1; spT2 ← *spT1;
        spT3 ← rDst + spT0; *spT3 ← spT2;
        spT0 ← spT0 + spOne ]))

/-- Exact `O(len)` execution certificate for `alphaRevArrayCode`. -/
private theorem exec_alphaRevArray {rSrc rDst rLen : Fin 30} {srcBase dstBase width : ℕ}
    {l : List ℕ} {x : Data 30}
    (hrSrc : rSrc.1 < 15 ∨ 23 ≤ rSrc.1) (hrDst : rDst.1 < 15 ∨ 23 ≤ rDst.1)
    (hrLen : rLen.1 < 15 ∨ 23 ≤ rLen.1)
    (hOne : x.regs spOne = 1) (hSrc : x.regs rSrc = srcBase) (hDst : x.regs rDst = dstBase)
    (hLen : x.regs rLen = l.length)
    (hMem : ∀ i (hi : i < l.length), x.mem (srcBase + i) = l[i]'hi)
    (hDisj : srcBase + l.length ≤ dstBase)
    (hFit : Fits width (dstBase + l.length + 2))
    (hFitL : ∀ a ∈ l, Fits width a) :
    ∃ y, ExecWithin width (alphaRevArrayCode rSrc rDst rLen) x y (9 * l.length + 3) ∧
      (∀ i (hi : i < l.reverse.length), y.mem (dstBase + i) = l.reverse[i]'hi) ∧
      Modifies (Block.mk dstBase l.length).footprint x.mem y.mem ∧
      (∀ r : Fin 30, r.1 < 15 ∨ 23 ≤ r.1 → y.regs r = x.regs r) := by
  have h0 : ExecWithin (B := .standard) width (ram[ spT0 ← #0 ]) x (x.set spT0 0) 1 := by
    wram_exec
  let s0 := x.set spT0 0
  let Inv (s : Data 30) : Prop :=
    ∃ (k : ℕ) (hkle : k ≤ l.length), s.regs spT0 = k ∧
      (∀ i (hi : i < k), s.mem (dstBase + i) = l[l.length - 1 - i]'(by omega)) ∧
      Modifies (Block.mk dstBase l.length).footprint x.mem s.mem ∧
      (∀ r : Fin 30, r.1 < 15 ∨ 23 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (l.length - s.regs spT0) * 9
  have hI0 : Inv s0 := ⟨0, Nat.zero_le _, rfl, fun _ hi ↦ by omega, fun _ _ ↦ rfl,
    fun r hr ↦ by
      have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      simp [s0, Data.set, hne]⟩
  obtain ⟨y, hy, ⟨kEnd, hkle, hy0, hydone, hyMod, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt spT0 rLen)
      (body := ram[
        spT1 ← rLen - spOne; spT1 ← spT1 - spT0;
        spT1 ← rSrc + spT1; spT2 ← *spT1;
        spT3 ← rDst + spT0; *spT3 ← spT2;
        spT0 ← spT0 + spOne ]) Inv Φ
      (fun s ⟨k, hkle, hs0, hsdone, hsMod, hsKeep⟩ hc ↦ by
        have hk : k < l.length := by
          rw [Cond.holds_lt, hs0, hsKeep rLen hrLen, hLen] at hc; exact hc
        have hidx : l.length - 1 - k < l.length := by omega
        have hval_mem : s.mem (srcBase + (l.length - 1 - k)) = l[l.length - 1 - k]'hidx := by
          rw [hsMod (srcBase + (l.length - 1 - k))
            (by simp only [Block.mem_footprint, Block.Owns]; omega)]
          exact hMem (l.length - 1 - k) hidx
        have hF1 : Fits width (l.length - 1) := hFit.of_le (by omega)
        have hF2 : Fits width (l.length - 1 - k) := hFit.of_le (by omega)
        have hF3 : Fits width (srcBase + (l.length - 1 - k)) := hFit.of_le (by omega)
        have hF4 : Fits width (l[l.length - 1 - k]'hidx) := hFitL _ (List.getElem_mem hidx)
        have hF5 : Fits width (dstBase + k) := hFit.of_le (by omega)
        have hF6 : Fits width (k + 1) := hFit.of_le (by omega)
        have hstep : ExecWithin (B := .standard) width
            (ram[
              spT1 ← rLen - spOne; spT1 ← spT1 - spT0;
              spT1 ← rSrc + spT1; spT2 ← *spT1;
              spT3 ← rDst + spT0; *spT3 ← spT2;
              spT0 ← spT0 + spOne ]) s
            (((((((s.set spT1 (l.length - 1)).set spT1 (l.length - 1 - k)).set spT1
              (srcBase + (l.length - 1 - k))).set spT2 (l[l.length - 1 - k]'hidx)).set spT3
              (dstBase + k)).write (dstBase + k) (l[l.length - 1 - k]'hidx)).set spT0 (k + 1)) 7 :=
          by wram_exec [hsKeep rLen hrLen, hLen, hsKeep spOne (Or.inl (by decide)), hOne, hs0,
            hsKeep rSrc hrSrc, hSrc, hval_mem, hsKeep rDst hrDst, hDst]
        refine ⟨_, 7, hstep, ⟨k + 1, hk, rfl, fun i hi ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩, by
          dsimp only [Φ]; rw [hs0]; simp only [Data.set, Function.update_self]
          have hsub : l.length - k = (l.length - (k + 1)) + 1 := by omega
          omega⟩
        · change Function.update s.mem (dstBase + k) (l[l.length - 1 - k]'hidx) (dstBase + i) = _
          by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne (by omega)]; exact hsdone i (by omega)
        · change Function.update s.mem (dstBase + k) _ a = x.mem a
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hsMod a ha
        · have hne0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          have hne1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
          have hne2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
          have hne3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
          simp only [Data.set, Data.write, Function.update_of_ne hne0, Function.update_of_ne hne3,
            Function.update_of_ne hne2, Function.update_of_ne hne1]
          exact hsKeep r hr) hI0
  have hkEnd : kEnd = l.length := by
    rw [Cond.holds_lt, hy0, hyKeep rLen hrLen, hLen] at hstop; omega
  subst hkEnd
  refine ⟨y, (h0.seq hy).mono (by dsimp only [Φ]; simp [s0]; omega), fun i hi ↦ ?_, hyMod, hyKeep⟩
  have hilen : i < l.length := by simpa using hi
  rw [hydone i hilen, List.getElem_reverse]

/-! ## Shared One-Sided Engine (`LCS-ΣR` and `LCS-ΣL`) -/

/-- Writes the 6 read-only header words for `alphaRDeqMainCode` at `hdrBase = spBase` and copies
`(m, n, hdrBase)` into `(dqM, dqN, dqExtra0)`. -/
private def alphaRDeqSetupCode : Code .standard 30 :=
  .seq (ram[
      spT1 ← spMN + spMN; spT1 ← spT1 + spMN;
      spT2 ← spN + spN; spT2 ← spT2 + spT2; spT2 ← spT2 + spN;
      spT1 ← spT1 + spT2 ])
    (.seq (ram[
        *spBase ← spSigma;
        spT2 ← spBase + spOne; *spT2 ← spT1;
        spT2 ← spT2 + spOne; *spT2 ← spGCBase ])
      (.seq (ram[
          spT3 ← #8; spT3 ← spBase + spT3;
          spT2 ← spT2 + spOne; *spT2 ← spT3;
          spT3 ← spT3 + spSigma; spT2 ← spT2 + spOne; *spT2 ← spT3 ])
        (ram[
          spT3 ← spT3 + spSigma; spT2 ← spT2 + spOne; *spT2 ← spT3;
          dqM ← spM; dqN ← spN; dqExtra0 ← spBase ])))

/-- Exact `O(1)` execution certificate for `alphaRDeqSetupCode`. -/
private theorem exec_alphaRDeqSetup {hdrBase m n σ gcBase width : ℕ} {x : Data 30}
    (hC : SpConstEnv x) (hBase : x.regs spBase = hdrBase)
    (hM : x.regs spM = m) (hN : x.regs spN = n) (hMN : x.regs spMN = m * n)
    (hGC : x.regs spGCBase = gcBase) (hSig : x.regs spSigma = σ)
    (hFit : Fits width (hdrBase + deq2DSize m n + 2 * σ + 16))
    (_hFitGC : Fits width gcBase) :
    ∃ y, ExecWithin width alphaRDeqSetupCode x y 24 ∧
      DeqConstEnv y ∧
      y.regs dqM = m ∧ y.regs dqN = n ∧ y.regs dqExtra0 = hdrBase ∧
      y.regs dqVBase = x.regs spVBase ∧ y.regs dqWBase = x.regs spWBase ∧
      y.mem hdrBase = σ ∧ y.mem (hdrBase + 1) = deq2DSize m n ∧
      y.mem (hdrBase + 2) = gcBase ∧ y.mem (hdrBase + 3) = hdrBase + 8 ∧
      y.mem (hdrBase + 4) = hdrBase + 8 + σ ∧ y.mem (hdrBase + 5) = hdrBase + 8 + 2 * σ ∧
      Modifies (Block.mk hdrBase 6).footprint x.mem y.mem := by
  have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
  have hF2mn : Fits width (m * n + m * n) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hF3mn : Fits width (m * n + m * n + m * n) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hF2n : Fits width (n + n) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hF4n : Fits width (n + n + (n + n)) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hF5n : Fits width (n + n + (n + n) + n) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hFdeq : Fits width (deq2DSize m n) := hFit.of_le (by omega)
  have hFsum : Fits width ((m * n + m * n + m * n) + (n + n + (n + n) + n)) :=
    hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hFs1 : ∃ s1, ExecWithin (B := .standard) width (ram[
      spT1 ← spMN + spMN; spT1 ← spT1 + spMN;
      spT2 ← spN + spN; spT2 ← spT2 + spT2; spT2 ← spT2 + spN;
      spT1 ← spT1 + spT2 ]) x s1 6 ∧
      s1.mem = x.mem ∧ SpConstEnv s1 ∧ s1.regs spT1 = deq2DSize m n ∧
      s1.regs spBase = hdrBase ∧ s1.regs spM = m ∧ s1.regs spN = n ∧
      s1.regs spGCBase = gcBase ∧ s1.regs spSigma = σ ∧
      s1.regs spVBase = x.regs spVBase ∧ s1.regs spWBase = x.regs spWBase := by
    let s1 : Data 30 := ((((((x.set spT1 (m * n + m * n)).set spT1 (m * n + m * n + m * n)).set
      spT2 (n + n)).set spT2 (n + n + (n + n))).set spT2 (n + n + (n + n) + n)).set spT1
      ((m * n + m * n + m * n) + (n + n + (n + n) + n)))
    have hst : ExecWithin (B := .standard) width (ram[
        spT1 ← spMN + spMN; spT1 ← spT1 + spMN;
        spT2 ← spN + spN; spT2 ← spT2 + spT2; spT2 ← spT2 + spN;
        spT1 ← spT1 + spT2 ]) x s1 6 := by
      wram_exec [hMN, hN]
    refine ⟨s1, hst, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, ?_, hBase, hM, hN, hGC, hSig, rfl, rfl⟩
    change (m * n + m * n + m * n) + (n + n + (n + n) + n) = deq2DSize m n
    simp only [deq2DSize_eq]; ring
  obtain ⟨s1, hs1, hs1mem, hs1C, hs1T1, hs1Base, hs1M, hs1N, hs1GC, hs1Sig, hs1V, hs1W⟩ := hFs1
  have hFh1 : Fits width (hdrBase + 1) := hFit.of_le (by omega)
  have hFh2 : Fits width (hdrBase + 2) := hFit.of_le (by omega)
  have hFh3 : Fits width (hdrBase + 3) := hFit.of_le (by omega)
  have hFh4 : Fits width (hdrBase + 4) := hFit.of_le (by omega)
  have hFh5 : Fits width (hdrBase + 5) := hFit.of_le (by omega)
  have hFh8 : Fits width (hdrBase + 8) := hFit.of_le (by omega)
  have hFh8s : Fits width (hdrBase + 8 + σ) := hFit.of_le (by omega)
  have hFh82s : Fits width (hdrBase + 8 + σ + σ) := hFit.of_le (by omega)
  have hFs2 : ∃ s2, ExecWithin (B := .standard) width (ram[
      *spBase ← spSigma;
      spT2 ← spBase + spOne; *spT2 ← spT1;
      spT2 ← spT2 + spOne; *spT2 ← spGCBase ]) s1 s2 5 ∧
      s2.mem hdrBase = σ ∧ s2.mem (hdrBase + 1) = deq2DSize m n ∧
      s2.mem (hdrBase + 2) = gcBase ∧
      (∀ a, a ≠ hdrBase → a ≠ hdrBase + 1 → a ≠ hdrBase + 2 → s2.mem a = x.mem a) ∧
      SpConstEnv s2 ∧ s2.regs spBase = hdrBase ∧ s2.regs spT2 = hdrBase + 2 ∧
      s2.regs spM = m ∧ s2.regs spN = n ∧ s2.regs spSigma = σ ∧
      s2.regs spVBase = x.regs spVBase ∧ s2.regs spWBase = x.regs spWBase := by
    let s2 : Data 30 := (((((s1.write hdrBase σ).set spT2 (hdrBase + 1)).write (hdrBase + 1)
      (deq2DSize m n)).set spT2 (hdrBase + 1 + 1)).write (hdrBase + 1 + 1) gcBase)
    have hst : ExecWithin (B := .standard) width (ram[
        *spBase ← spSigma;
        spT2 ← spBase + spOne; *spT2 ← spT1;
        spT2 ← spT2 + spOne; *spT2 ← spGCBase ]) s1 s2 5 := by
      wram_exec [hs1Base, hs1Sig, hs1C.hone, hs1T1, hs1GC]
    refine ⟨s2, hst,
      by change Function.update (Function.update (Function.update s1.mem hdrBase σ)
          (hdrBase + 1) (deq2DSize m n)) (hdrBase + 1 + 1) gcBase hdrBase = σ
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_self],
      by change Function.update (Function.update (Function.update s1.mem hdrBase σ)
          (hdrBase + 1) (deq2DSize m n)) (hdrBase + 1 + 1) gcBase (hdrBase + 1) = deq2DSize m n
         rw [Function.update_of_ne (by omega), Function.update_self],
      by change Function.update (Function.update (Function.update s1.mem hdrBase σ)
          (hdrBase + 1) (deq2DSize m n)) (hdrBase + 1 + 1) gcBase (hdrBase + 2) = gcBase
         rw [show hdrBase + 1 + 1 = hdrBase + 2 by omega, Function.update_self],
      fun a h0 h1 h2 ↦ ?_,
      ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs1Base, by change hdrBase + 1 + 1 = hdrBase + 2; omega,
      hs1M, hs1N, hs1Sig, hs1V, hs1W⟩
    change Function.update (Function.update (Function.update s1.mem hdrBase σ)
      (hdrBase + 1) (deq2DSize m n)) (hdrBase + 1 + 1) gcBase a = x.mem a
    rw [Function.update_of_ne (by omega), Function.update_of_ne h1, Function.update_of_ne h0,
      hs1mem]
  obtain ⟨s2, hs2, hs2m0, hs2m1, hs2m2, hs2keep, hs2C, hs2Base, hs2T2, hs2M, hs2N, hs2Sig,
    hs2V, hs2W⟩ := hFs2
  have hFs3 : ∃ s3, ExecWithin (B := .standard) width (ram[
      spT3 ← #8; spT3 ← spBase + spT3;
      spT2 ← spT2 + spOne; *spT2 ← spT3;
      spT3 ← spT3 + spSigma; spT2 ← spT2 + spOne; *spT2 ← spT3 ]) s2 s3 7 ∧
      s3.mem hdrBase = σ ∧ s3.mem (hdrBase + 1) = deq2DSize m n ∧
      s3.mem (hdrBase + 2) = gcBase ∧ s3.mem (hdrBase + 3) = hdrBase + 8 ∧
      s3.mem (hdrBase + 4) = hdrBase + 8 + σ ∧
      (∀ a, a ≠ hdrBase → a ≠ hdrBase + 1 → a ≠ hdrBase + 2 → a ≠ hdrBase + 3 →
        a ≠ hdrBase + 4 → s3.mem a = x.mem a) ∧
      SpConstEnv s3 ∧ s3.regs spBase = hdrBase ∧ s3.regs spT2 = hdrBase + 4 ∧
      s3.regs spT3 = hdrBase + 8 + σ ∧ s3.regs spM = m ∧ s3.regs spN = n ∧
      s3.regs spSigma = σ ∧ s3.regs spVBase = x.regs spVBase ∧
      s3.regs spWBase = x.regs spWBase := by
    let s3 : Data 30 := (((((((s2.set spT3 8).set spT3 (hdrBase + 8)).set spT2
      (hdrBase + 2 + 1)).write (hdrBase + 2 + 1) (hdrBase + 8)).set spT3 (hdrBase + 8 + σ)).set
      spT2 (hdrBase + 2 + 1 + 1)).write (hdrBase + 2 + 1 + 1) (hdrBase + 8 + σ))
    have hst : ExecWithin (B := .standard) width (ram[
        spT3 ← #8; spT3 ← spBase + spT3;
        spT2 ← spT2 + spOne; *spT2 ← spT3;
        spT3 ← spT3 + spSigma; spT2 ← spT2 + spOne; *spT2 ← spT3 ]) s2 s3 7 := by
      wram_exec [hs2Base, hs2T2, hs2C.hone, hs2Sig]
    refine ⟨s3, hst,
      by simp only [s3, Data.set, Data.write,
          Function.update_of_ne (show hdrBase ≠ hdrBase + 2 + 1 + 1 by omega),
          Function.update_of_ne (show hdrBase ≠ hdrBase + 2 + 1 by omega), hs2m0],
      by simp only [s3, Data.set, Data.write,
          Function.update_of_ne (show hdrBase + 1 ≠ hdrBase + 2 + 1 + 1 by omega),
          Function.update_of_ne (show hdrBase + 1 ≠ hdrBase + 2 + 1 by omega), hs2m1],
      by simp only [s3, Data.set, Data.write,
          Function.update_of_ne (show hdrBase + 2 ≠ hdrBase + 2 + 1 + 1 by omega),
          Function.update_of_ne (show hdrBase + 2 ≠ hdrBase + 2 + 1 by omega), hs2m2],
      by change Function.update (Function.update s2.mem (hdrBase + 2 + 1) (hdrBase + 8))
          (hdrBase + 2 + 1 + 1) (hdrBase + 8 + σ) (hdrBase + 3) = hdrBase + 8
         rw [Function.update_of_ne (by omega), show hdrBase + 2 + 1 = hdrBase + 3 by omega,
           Function.update_self],
      by change Function.update (Function.update s2.mem (hdrBase + 2 + 1) (hdrBase + 8))
          (hdrBase + 2 + 1 + 1) (hdrBase + 8 + σ) (hdrBase + 4) = hdrBase + 8 + σ
         rw [show hdrBase + 2 + 1 + 1 = hdrBase + 4 by omega, Function.update_self],
      fun a h0 h1 h2 h3 h4 ↦ by
        change Function.update (Function.update s2.mem (hdrBase + 2 + 1) _)
          (hdrBase + 2 + 1 + 1) _ a = _
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hs2keep a h0 h1 h2,
      ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, hs2Base,
      by change hdrBase + 2 + 1 + 1 = hdrBase + 4; omega, rfl, hs2M, hs2N, hs2Sig, hs2V, hs2W⟩
  obtain ⟨s3, hs3, hs3m0, hs3m1, hs3m2, hs3m3, hs3m4, hs3keep, hs3C, hs3Base, hs3T2, hs3T3,
    hs3M, hs3N, hs3Sig, hs3V, hs3W⟩ := hFs3
  let s4 : Data 30 := ((((((s3.set spT3 (hdrBase + 8 + σ + σ)).set spT2 (hdrBase + 4 + 1)).write
    (hdrBase + 4 + 1) (hdrBase + 8 + σ + σ)).set dqM m).set dqN n).set dqExtra0 hdrBase)
  have hst4 : ExecWithin (B := .standard) width (ram[
      spT3 ← spT3 + spSigma; spT2 ← spT2 + spOne; *spT2 ← spT3;
      dqM ← spM; dqN ← spN; dqExtra0 ← spBase ]) s3 s4 6 := by
    wram_exec [hs3T3, hs3Sig, hs3T2, hs3C.hone, hs3M, hs3N, hs3Base]
  refine ⟨s4, (hs1.seq (hs2.seq (hs3.seq hst4))).mono (by omega),
    ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩, rfl, rfl, rfl, hs3V, hs3W,
    by change Function.update s3.mem (hdrBase + 4 + 1) _ hdrBase = _
       rw [Function.update_of_ne (by omega)]; exact hs3m0,
    by change Function.update s3.mem (hdrBase + 4 + 1) _ (hdrBase + 1) = _
       rw [Function.update_of_ne (by omega)]; exact hs3m1,
    by change Function.update s3.mem (hdrBase + 4 + 1) _ (hdrBase + 2) = _
       rw [Function.update_of_ne (by omega)]; exact hs3m2,
    by change Function.update s3.mem (hdrBase + 4 + 1) _ (hdrBase + 3) = _
       rw [Function.update_of_ne (by omega)]; exact hs3m3,
    by change Function.update s3.mem (hdrBase + 4 + 1) _ (hdrBase + 4) = _
       rw [Function.update_of_ne (by omega)]; exact hs3m4,
    by change Function.update s3.mem (hdrBase + 4 + 1) (hdrBase + 8 + σ + σ) (hdrBase + 5) = _
       have h5 : hdrBase + 4 + 1 = hdrBase + 5 := by omega
       rw [h5, Function.update_self]; omega,
    fun a ha ↦ by
      simp only [Block.mem_footprint, Block.Owns] at ha
      change Function.update s3.mem (hdrBase + 4 + 1) _ a = x.mem a
      rw [Function.update_of_ne (by omega)]
      exact hs3keep a (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- Shared one-sided `O(N * min (log n + 1) σ)` core for `LCS-ΣR` and `LCS-ΣL` (`1 ≤ m ≤ n`),
dispatching at runtime between `alphaRSparseCode` (`Nat.log 2 n + 1 < σ`) and `alphaRDeqMainCode`
(`σ ≤ Nat.log 2 n + 1`), placing the final answer in `dqAns`. -/
private def alphaOneSideCoreCode : Code .standard 30 :=
  .seq (addMulCode spM spN spMN spT0)
    (.seq sqSparseLogCode
      (.seq (ram[
          spBase ← spLogBase + spN; spBase ← spBase + spN; spBase ← spBase + spTwo;
          spT0 ← spK + spOne ])
        (.branch (.lt spT0 spSigma)
          (.seq alphaRSparseCode (ram[ dqAns ← spAns ]))
          (.seq alphaRDeqSetupCode alphaRDeqMainCode))))

/-- Exact `O(N * min (log n + 1) σ)` execution certificate for `alphaOneSideCoreCode`. -/
private theorem exec_alphaOneSideCore {vBase wBase gcBase workBase σ width : ℕ}
    {v w : List ℕ} {rightFn : ℕ → GapConstraint} {x : Data 30}
    (hm : 1 ≤ v.length) (hmn : v.length ≤ w.length) (hσ : 1 ≤ σ)
    (hva : ∀ a ∈ v, a < σ) (hvalid : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length) (hSig : x.regs spSigma = σ)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase) (hGB : x.regs spGCBase = gcBase)
    (hLB : x.regs spLogBase = workBase) (hPB : x.regs spPowBase = workBase + w.length + 1)
    (hv : ∀ i (hi : i < v.length), x.mem (vBase + i) = v[i]'hi)
    (hw : ∀ j (hj : j < w.length), x.mem (wBase + j) = w[j]'hj)
    (hgc : ∀ a < σ, x.mem (gcBase + 2 * a) = (rightFn a).lower ∧
      x.mem (gcBase + 2 * a + 1) = (rightFn a).upper)
    (hdv : vBase + v.length ≤ workBase) (hdw : wBase + w.length ≤ workBase)
    (hdgc : gcBase + 2 * σ ≤ workBase)
    (hZero : ∀ addr, workBase ≤ addr → x.mem addr = 0)
    (hFit : Fits width (workBase + 2 * w.length + 8 +
      max (2 * σ + v.length * w.length + min σ (Nat.log 2 w.length + 1) *
        deq2DSize v.length w.length) (sqSparseSize v.length w.length) + 2 * w.length + 32))
    (hFitV : ∀ a ∈ v, Fits width a) (hFitW : ∀ b ∈ w, Fits width b) :
    ∃ y, ExecWithin width alphaOneSideCoreCode x y
        (300 * (v.length * w.length) * min (Nat.log 2 w.length + 1) σ + 40 * w.length + 60) ∧
      y.regs dqAns = lcsAlphaRLength v w rightFn := by
  set m := v.length
  set n := w.length
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hN_ge_m : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hFmul : Fits width (m * n + m + 1) := hFit.of_le (by
    have hmx := le_max_left (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n)
      (sqSparseSize m n)
    change m * n + m + 1 ≤ workBase + 2 * n + 8 +
      max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) + 2 * n + 32
    clear * - hmx hmn; omega)
  obtain ⟨s1, hs1, hs1MN, hs1mem, hs1Keep⟩ := exec_addMul
    (rCount := spM) (rStep := spN) (rDst := spMN) (rIdx := spT0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hC.hone hM hN hFmul
  have hs1C : SpConstEnv s1 :=
    ⟨(hs1Keep spZero (by decide) (by decide)).trans hC.hzero,
     (hs1Keep spOne (by decide) (by decide)).trans hC.hone,
     (hs1Keep spTwo (by decide) (by decide)).trans hC.htwo⟩
  have hFlog : Fits width (max (workBase + n + 4) ((workBase + n + 1) + 2 * n + 4)) :=
    hFit.of_le (by clear * -; omega)
  obtain ⟨s2, hs2, hs2K, hs2Log, hs2Mod, hs2C, hs2Lo, hs2Hi⟩ := exec_sqSparseLog
    (by clear * - hm hmn; omega) hs1C
    ((hs1Keep spN (by decide) (by decide)).trans hN)
    ((hs1Keep spLogBase (by decide) (by decide)).trans hLB)
    ((hs1Keep spPowBase (by decide) (by decide)).trans hPB)
    (Or.inl (by clear * -; omega)) hFlog
  have hF1 : Fits width (workBase + n) := hFit.of_le (by clear * -; omega)
  have hF2 : Fits width (workBase + n + n) := hFit.of_le (by clear * -; omega)
  have hF3 : Fits width (workBase + n + n + 2) := hFit.of_le (by clear * -; omega)
  have hF4 : Fits width (Nat.log 2 n + 1) := hFit.of_le (by clear * - hlog_le; omega)
  have hs3_ex : ∃ s3, ExecWithin (B := .standard) width (ram[
      spBase ← spLogBase + spN; spBase ← spBase + spN; spBase ← spBase + spTwo;
      spT0 ← spK + spOne ]) s2 s3 4 ∧
      s3.mem = s2.mem ∧ SpConstEnv s3 ∧
      s3.regs spBase = workBase + 2 * n + 2 ∧ s3.regs spT0 = Nat.log 2 n + 1 ∧
      s3.regs spM = m ∧ s3.regs spN = n ∧ s3.regs spMN = m * n ∧
      s3.regs spK = Nat.log 2 n ∧ s3.regs spLogBase = workBase ∧
      s3.regs spPowBase = workBase + n + 1 ∧
      s3.regs spVBase = vBase ∧ s3.regs spWBase = wBase ∧
      s3.regs spGCBase = gcBase ∧ s3.regs spSigma = σ := by
    let s3 : Data 30 := ((((s2.set spBase (workBase + n)).set spBase (workBase + n + n)).set
      spBase (workBase + n + n + 2)).set spT0 (Nat.log 2 n + 1))
    have hst : ExecWithin (B := .standard) width (ram[
        spBase ← spLogBase + spN; spBase ← spBase + spN; spBase ← spBase + spTwo;
        spT0 ← spK + spOne ]) s2 s3 4 := by
      wram_exec [(hs2Lo spLogBase (by decide) (by decide)).trans
          ((hs1Keep spLogBase (by decide) (by decide)).trans hLB),
        (hs2Lo spN (by decide) (by decide)).trans ((hs1Keep spN (by decide) (by decide)).trans hN),
        hs2C.htwo, hs2K, hs2C.hone]
    refine ⟨s3, hst, rfl, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩,
      by change workBase + n + n + 2 = workBase + 2 * n + 2; omega, rfl,
      (hs2Lo spM (by decide) (by decide)).trans ((hs1Keep spM (by decide) (by decide)).trans hM),
      (hs2Lo spN (by decide) (by decide)).trans ((hs1Keep spN (by decide) (by decide)).trans hN),
      (hs2Lo spMN (by decide) (by decide)).trans hs1MN, hs2K,
      (hs2Lo spLogBase (by decide) (by decide)).trans
        ((hs1Keep spLogBase (by decide) (by decide)).trans hLB),
      (hs2Lo spPowBase (by decide) (by decide)).trans
        ((hs1Keep spPowBase (by decide) (by decide)).trans hPB),
      (hs2Hi spVBase (by decide)).trans ((hs1Keep spVBase (by decide) (by decide)).trans hVB),
      (hs2Hi spWBase (by decide)).trans ((hs1Keep spWBase (by decide) (by decide)).trans hWB),
      (hs2Hi spGCBase (by decide)).trans ((hs1Keep spGCBase (by decide) (by decide)).trans hGB),
      (hs2Hi spSigma (by decide)).trans ((hs1Keep spSigma (by decide) (by decide)).trans hSig)⟩
  obtain ⟨s3, hs3, hs3mem, hs3C, hs3Base, hs3T0, hs3M, hs3N, hs3MN, hs3K, hs3LB, hs3PB,
    hs3VB, hs3WB, hs3GB, hs3Sig⟩ := hs3_ex
  have hs3_lt : ∀ a, a < workBase → s3.mem a = x.mem a := fun a ha ↦ by
    rw [hs3mem, hs2Mod a (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
      clear * - ha; omega), hs1mem]
  have hs3_ge : ∀ a, workBase + 2 * n + 2 ≤ a → s3.mem a = 0 := fun a ha ↦ by
    rw [hs3mem, hs2Mod a (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
      clear * - ha hlog_le; omega), hs1mem]
    exact hZero a (by clear * - ha; omega)
  have hEqLcs : matMaxPrefix (alphaRDP v w rightFn) n (m * n) = lcsAlphaRLength v w rightFn :=
    matMaxPrefix_alphaRDP_eq_lcsAlphaRLength hmn fun a ha ↦ (hvalid a (hva a ha)).1
  by_cases hlt : Nat.log 2 n + 1 < σ
  · have hc : (Cond.lt spT0 spSigma).Holds s3 := by
      rw [Cond.holds_lt, hs3T0, hs3Sig]; exact hlt
    have hRO : AlphaRReadOnly vBase wBase gcBase workBase (workBase + n + 1)
        (workBase + 2 * n + 2) v w σ rightFn s3.mem :=
      ⟨fun i hi ↦ (hs3_lt _ (by clear * - hdv hi; omega)).trans (hv i hi),
       fun j hj ↦ (hs3_lt _ (by clear * - hdw hj; omega)).trans (hw j hj),
       fun a ha ↦ ⟨(hs3_lt _ (by clear * - hdgc ha; omega)).trans (hgc a ha).1,
         (hs3_lt _ (by clear * - hdgc ha; omega)).trans (hgc a ha).2⟩,
       hs3mem ▸ hs2Log,
       by clear * - hdv; omega, by clear * - hdw; omega, by clear * - hdgc; omega,
       by clear * -; omega,
       by change workBase + n + 1 + (Nat.log 2 n + 1) ≤ workBase + 2 * n + 2
          clear * - hlog_le; omega⟩
    have hFsp : Fits width ((workBase + 2 * n + 2) + sqSparseSize m n + 2 * n + 8) :=
      hFit.of_le (by
        have hmx := le_max_right (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n)
          (sqSparseSize m n)
        change (workBase + 2 * n + 2) + sqSparseSize m n + 2 * n + 8 ≤ workBase + 2 * n + 8 +
          max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
          2 * n + 32
        clear * - hmx; omega)
    obtain ⟨s4, hs4, hs4Ans, _⟩ := exec_alphaRSparse hm hmn hva hvalid hs3C hs3Base hs3M hs3N
      hs3MN hs3K hs3LB hs3PB hs3VB hs3WB hs3GB hs3Sig hRO hFsp hFitV hFitW
    have hcopy : ExecWithin (B := .standard) width (ram[ dqAns ← spAns ]) s4
        (s4.set dqAns (matMaxPrefix (alphaRDP v w rightFn) n (m * n))) 1 := by
      wram_exec [hs4Ans]
    have hmin : min (Nat.log 2 n + 1) σ = Nat.log 2 n + 1 := Nat.min_eq_left (by omega)
    have hT : 4 * m + 4 + (15 * n + 9 + (4 +
        (m * (n * (35 * Nat.log 2 n + 92) + 6) + 4 + 1 + 1))) ≤
        300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 60 := by
      rw [hmin]
      have h1 : m * (n * (35 * Nat.log 2 n + 92) + 6) =
          35 * ((m * n) * Nat.log 2 n) + 92 * (m * n) + 6 * m := by ring
      have h2 : 300 * (m * n) * (Nat.log 2 n + 1) =
          300 * ((m * n) * Nat.log 2 n) + 300 * (m * n) := by ring
      clear * - hm hmn hN_ge_m h1 h2; omega
    exact ⟨_, (hs1.seq (hs2.seq (hs3.seq (ExecWithin.branch_pos hc (hs4.seq hcopy))))).mono hT,
      by simp [hEqLcs]⟩
  · have hc : ¬(Cond.lt spT0 spSigma).Holds s3 := by
      rw [Cond.holds_lt, hs3T0, hs3Sig]; exact hlt
    have hmin_eq : min σ (Nat.log 2 n + 1) = σ := Nat.min_eq_left (by omega)
    have hmin_eq' : min (Nat.log 2 n + 1) σ = σ := Nat.min_eq_right (by omega)
    have hdeq_le : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ hσ
    have hFsetup : Fits width ((workBase + 2 * n + 2) + deq2DSize m n + 2 * σ + 16) :=
      hFit.of_le (by
        have hmx := le_max_left (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n)
          (sqSparseSize m n)
        change (workBase + 2 * n + 2) + deq2DSize m n + 2 * σ + 16 ≤ workBase + 2 * n + 8 +
          max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
          2 * n + 32
        rw [hmin_eq] at hmx ⊢; clear * - hmx hdeq_le; omega)
    have hFgc : Fits width gcBase := hFit.of_le (by clear * - hdgc; omega)
    obtain ⟨s4, hs4, hs4C, hs4M, hs4N, hs4T, hs4V, hs4W, hs4m0, hs4m1, hs4m2, hs4m3, hs4m4, hs4m5,
      hs4Mod⟩ := exec_alphaRDeqSetup hs3C hs3Base hs3M hs3N hs3MN hs3GB hs3Sig hFsetup hFgc
    have hs4_lt : ∀ a, a < workBase → s4.mem a = x.mem a := fun a ha ↦ by
      rw [hs4Mod a (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega)]
      exact hs3_lt a ha
    have hRO : AlphaRDeqReadOnly vBase wBase gcBase (workBase + 2 * n + 2) v w σ rightFn s4.mem :=
      ⟨fun i hi ↦ (hs4_lt _ (by clear * - hdv hi; omega)).trans (hv i hi),
       fun j hj ↦ (hs4_lt _ (by clear * - hdw hj; omega)).trans (hw j hj),
       fun a ha ↦ ⟨(hs4_lt _ (by clear * - hdgc ha; omega)).trans (hgc a ha).1,
         (hs4_lt _ (by clear * - hdgc ha; omega)).trans (hgc a ha).2⟩,
       ⟨hs4m0, hs4m1, hs4m2, hs4m3, hs4m4, hs4m5⟩,
       by clear * - hdv; omega, by clear * - hdw; omega, by clear * - hdgc; omega⟩
    have hZ4 : ∀ k, 6 ≤ k → k < alphaRDeqTotalSize m n σ →
        s4.mem ((workBase + 2 * n + 2) + k) = 0 := fun k hk _ ↦ by
      rw [hs4Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - hk; omega)]
      exact hs3_ge _ (by clear * -; omega)
    have hFdeq : Fits width ((workBase + 2 * n + 2) + alphaRDeqTotalSize m n σ + 8) :=
      hFit.of_le (by
        have hmx := le_max_left (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n)
          (sqSparseSize m n)
        change (workBase + 2 * n + 2) + alphaRDeqTotalSize m n σ + 8 ≤ workBase + 2 * n + 8 +
          max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
          2 * n + 32
        rw [hmin_eq] at hmx ⊢
        simp only [alphaRDeqTotalSize_eq]; clear * - hmx; omega)
    obtain ⟨y, hy, hyAns⟩ := exec_alphaRDeq hm hmn hσ hva hvalid hs4C hs4M hs4N
      (hs4V.trans hs3VB) (hs4W.trans hs3WB) hs4T hRO hZ4 hFdeq hFitV hFitW
    have hmσ_le : m * σ ≤ (m * n) * σ := Nat.mul_le_mul_right σ hN_ge_m
    have hN_le : m * n ≤ (m * n) * σ := Nat.le_mul_of_pos_right _ hσ
    have hT : 4 * v.length + 4 + (15 * w.length + 9 + (4 +
        (24 + (v.length * (w.length * (234 * σ + 36) + 7 * σ + 18) + 6) + 2))) ≤
        300 * (v.length * w.length) * min (Nat.log 2 w.length + 1) σ + 40 * w.length + 60 := by
      change 4 * m + 4 + (15 * n + 9 + (4 +
        (24 + (m * (n * (234 * σ + 36) + 7 * σ + 18) + 6) + 2))) ≤
        300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 60
      rw [hmin_eq']
      have h1 : m * (n * (234 * σ + 36) + 7 * σ + 18) =
          234 * ((m * n) * σ) + 36 * (m * n) + 7 * (m * σ) + 18 * m := by ring
      have h2 : 300 * (m * n) * σ = 300 * ((m * n) * σ) := by ring
      clear * - hm hmn hσ hN_ge_m hmσ_le hN_le h1 h2; omega
    have hExec : ExecWithin width alphaOneSideCoreCode x y
        (4 * v.length + 4 + (15 * w.length + 9 + (4 +
          (24 + (v.length * (w.length * (234 * σ + 36) + 7 * σ + 18) + 6) + 2)))) :=
      hs1.seq (hs2.seq (hs3.seq (ExecWithin.branch_neg hc (hs4.seq hy))))
    exact ⟨y, hExec.mono hT, by rw [hyAns, hEqLcs]⟩

/-! ## Top-Level Word-RAM Program for `LCS-ΣR` -/

/-- Structured Word-RAM code for `LCS-ΣR`. -/
private def lcsAlphaRCode : Code .standard 30 :=
  .seq (ram[
      spZero ← #0; spOne ← #1; spTwo ← #2;
      spM ← *spOne; spN ← *spTwo;
      spT0 ← #3; spSigma ← *spT0 ])
    (.branch (.lt spZero spM)
      (.seq (ram[
          spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
          spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
          spLogBase ← spLogBase + spM; spLogBase ← spLogBase + spN;
          spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ])
        alphaOneSideCoreCode)
      (ram[ dqAns ← #0 ]))

/-- 30-register standard-basis Word-RAM program solving `LCS-ΣR` (`main.tex:493-497`) in
`O(N * min (log N + 1) σ)` time. -/
public def lcsAlphaRProgram : Program .standard 30 :=
  lcsAlphaRCode.program dqAns

/-- Exact time and correctness certificate for `lcsAlphaRProgram`. -/
public theorem computesInTime_lcsAlphaRProgram :
    lcsAlphaRProgram.ComputesInTime
      (fun _ (I : LCSAlphaOneSideInstance) ↦ I.encode)
      (fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
        40 * I.w.length + 100)
      (fun I w ↦ I.FitsWidth w)
      (fun I ↦ lcsAlphaRLength I.v I.w I.gcFn) := by
  unfold lcsAlphaRProgram
  refine lcsAlphaRCode.computesInTime_program
    (encode := fun _ (I : LCSAlphaOneSideInstance) ↦ I.encode)
    (time := fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
      40 * I.w.length + 99)
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I ↦ lcsAlphaRLength I.v I.w I.gcFn) dqAns fun I width hFitAll _ ↦ ?_
  set m := I.v.length
  set n := I.w.length
  set σ := I.sigma
  have hF3 : Fits width 3 := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFm : Fits width m := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFn : Fits width n := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFs : Fits width σ := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hpre_ex : ∃ s0, ExecWithin (B := .standard) width (ram[
      spZero ← #0; spOne ← #1; spTwo ← #2;
      spM ← *spOne; spN ← *spTwo;
      spT0 ← #3; spSigma ← *spT0 ]) (.init I.encode) s0 7 ∧
      s0.mem = (Data.init I.encode : Data 30).mem ∧ SpConstEnv s0 ∧
      s0.regs spM = m ∧ s0.regs spN = n ∧ s0.regs spSigma = σ := by
    let s0 : Data 30 := (((((((Data.init I.encode : Data 30).set spZero 0).set spOne 1).set
      spTwo 2).set spM m).set spN n).set spT0 3).set spSigma σ
    have hst : ExecWithin (B := .standard) width (ram[
        spZero ← #0; spOne ← #1; spTwo ← #2;
        spM ← *spOne; spN ← *spTwo;
        spT0 ← #3; spSigma ← *spT0 ]) (.init I.encode) s0 7 := by
      wram_exec [I.init_mem_m, I.init_mem_n, I.init_mem_sigma]
    exact ⟨s0, hst, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0M, hs0N, hs0Sig⟩ := hpre_ex
  by_cases hm0 : 0 < m
  · have hc : (Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    have hF_4 : Fits width 4 := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_4m : Fits width (4 + m) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_4mn : Fits width (4 + m + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_s1 : Fits width (4 + m + n + σ) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_s2 : Fits width (4 + m + n + σ + σ) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_m2 : Fits width (4 + m + n + σ + σ + m) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_wb : Fits width (4 + m + n + σ + σ + m + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_p1 : Fits width (4 + m + n + σ + σ + m + n + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_p2 : Fits width (4 + m + n + σ + σ + m + n + n + 1) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hs1_ex : ∃ s1, ExecWithin (B := .standard) width (ram[
        spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
        spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
        spLogBase ← spLogBase + spM; spLogBase ← spLogBase + spN;
        spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s0 s1 9 ∧
        s1.mem = s0.mem ∧ SpConstEnv s1 ∧
        s1.regs spM = m ∧ s1.regs spN = n ∧ s1.regs spSigma = σ ∧
        s1.regs spVBase = 4 ∧ s1.regs spWBase = 4 + m ∧ s1.regs spGCBase = 4 + m + n ∧
        s1.regs spLogBase = 4 + 2 * m + 2 * n + 2 * σ ∧
        s1.regs spPowBase = (4 + 2 * m + 2 * n + 2 * σ) + n + 1 := by
      let s1 : Data 30 := (((((((((s0.set spVBase 4).set spWBase (4 + m)).set spGCBase
        (4 + m + n)).set spLogBase (4 + m + n + σ)).set spLogBase (4 + m + n + σ + σ)).set
        spLogBase (4 + m + n + σ + σ + m)).set spLogBase (4 + m + n + σ + σ + m + n)).set
        spPowBase (4 + m + n + σ + σ + m + n + n)).set spPowBase
        (4 + m + n + σ + σ + m + n + n + 1))
      have hst : ExecWithin (B := .standard) width (ram[
          spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
          spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
          spLogBase ← spLogBase + spM; spLogBase ← spLogBase + spN;
          spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s0 s1 9 := by
        wram_exec [hs0M, hs0N, hs0Sig, hs0C.hone]
      exact ⟨s1, hst, rfl, ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, hs0M, hs0N, hs0Sig, rfl, rfl, rfl,
        by change 4 + m + n + σ + σ + m + n = 4 + 2 * m + 2 * n + 2 * σ; omega,
        by change 4 + m + n + σ + σ + m + n + n + 1 = (4 + 2 * m + 2 * n + 2 * σ) + n + 1; omega⟩
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1M, hs1N, hs1Sig, hs1VB, hs1WB, hs1GB, hs1LB, hs1PB⟩ := hs1_ex
    have hvalid : ∀ a < σ, (I.gcFn a).Valid n := fun a ha ↦ by
      simp only [LCSAlphaOneSideInstance.gcFn_eq]
      rw [dite_eq_left (I.hgc_len ▸ ha)]
      exact I.hgc_valid _ (List.getElem_mem _)
    have hgc : ∀ a < σ, s1.mem (4 + m + n + 2 * a) = (I.gcFn a).lower ∧
        s1.mem (4 + m + n + 2 * a + 1) = (I.gcFn a).upper := fun a ha ↦ by
      rw [hs1mem, hs0mem]
      simp only [LCSAlphaOneSideInstance.gcFn_eq]
      rw [dite_eq_left (I.hgc_len ▸ ha)]
      exact I.init_mem_gc ha
    have hZero : ∀ addr, 4 + 2 * m + 2 * n + 2 * σ ≤ addr → s1.mem addr = 0 := fun addr ha ↦ by
      rw [hs1mem, hs0mem]
      exact Data.init_mem_of_length_lt (r := 30) (by rw [I.length_encode]; omega)
    have hFitV : ∀ a ∈ I.v, Fits width a := fun a ha ↦
      hFitAll.of_le (by have := I.hv_alpha a ha; simp only [alphaOneSideTotalSize_eq]; omega)
    have hFitW : ∀ b ∈ I.w, Fits width b := fun b hb ↦
      hFitAll.of_le (by have := I.hw_alpha b hb; simp only [alphaOneSideTotalSize_eq]; omega)
    have hFcore : Fits width ((4 + 2 * m + 2 * n + 2 * σ) + 2 * n + 8 +
        max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
        2 * n + 32) := by
      simpa [LCSAlphaOneSideInstance.fitsWidth_iff, alphaOneSideTotalSize_eq] using hFitAll
    obtain ⟨y, hy, hyAns⟩ := exec_alphaOneSideCore hm0 I.hmn I.hsigma I.hv_alpha hvalid hs1C
      hs1M hs1N hs1Sig hs1VB hs1WB hs1GB hs1LB hs1PB
      (fun i hi ↦ by rw [hs1mem, hs0mem]; exact I.init_mem_v hi)
      (fun j hj ↦ by rw [hs1mem, hs0mem]; exact I.init_mem_w hj)
      hgc (by clear * -; omega) (by clear * -; omega) (by clear * -; omega) hZero hFcore hFitV hFitW
    exact ⟨y, (hs0.seq (ExecWithin.branch_pos hc (hs1.seq hy))).mono (by
      change 7 + (9 + (300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 60) + 1) ≤
        300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 99
      clear * -; omega), hyAns⟩
  · have hc : ¬(Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    have hm_eq : m = 0 := by omega
    have h0 : ExecWithin (B := .standard) width (ram[ dqAns ← #0 ]) s0 (s0.set dqAns 0) 1 := by
      wram_exec
    have hlcs0 : lcsAlphaRLength I.v I.w I.gcFn = 0 := by
      have := lcsAlphaLength_le_left I.v I.w (fun _ ↦ GapConstraint.trivial I.w.length) I.gcFn
      simp only [lcsAlphaRLength_eq]; omega
    exact ⟨s0.set dqAns 0, (hs0.seq (ExecWithin.branch_neg hc h0)).mono (by clear * -; omega),
      by simp [hlcs0]⟩

/-- Section 3.3 (`sec:alphc`, `main.tex:493-497`): `LCS-ΣR` is uniformly computable on a
standard-basis Word-RAM in `O(N * min (log n + 1) σ + n + 1)` instructions. -/
public theorem uniformComputableInTime_lcsAlphaR :
    UniformComputableInTime .standard
      (fun I : LCSAlphaOneSideInstance ↦ lcsAlphaRLength I.v I.w I.gcFn)
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
        40 * I.w.length + 100)
      (fun I w ↦ I.FitsWidth w) :=
  ⟨30, lcsAlphaRProgram, computesInTime_lcsAlphaRProgram,
    fun I ↦ LCSAlphaOneSideInstance.inputAdmissible I⟩

/-- Clean `O(N * min (log N + 1) σ)` specialization of `LCS-ΣR` (`main.tex:493-497`) for all
nonempty instances (`1 ≤ |v| ≤ |w|`). -/
public theorem uniformComputableInTime_lcsAlphaR_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSAlphaOneSideInstance // 1 ≤ I.v.length } ↦
        lcsAlphaRLength I.1.v I.1.w I.1.gcFn)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 450 * (I.1.v.length * I.1.w.length) *
        min (Nat.log 2 (I.1.v.length * I.1.w.length) + 1) I.1.sigma)
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨30, lcsAlphaRProgram, ?_, fun I ↦ LCSAlphaOneSideInstance.inputAdmissible I.1⟩
  intro ⟨I, hm1⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaRProgram I w hw hif
  refine ⟨t, ht, htle.trans ?_⟩
  set m := I.v.length
  set n := I.w.length
  set σ := I.sigma
  have hN1 : 1 ≤ m * n := Nat.mul_le_mul hm1 (hm1.trans I.hmn)
  have hn_le_N : n ≤ m * n := Nat.le_mul_of_pos_left n hm1
  have hlog_mono : Nat.log 2 n ≤ Nat.log 2 (m * n) := Nat.log_mono_right hn_le_N
  have hmin_mono : min (Nat.log 2 n + 1) σ ≤ min (Nat.log 2 (m * n) + 1) σ :=
    min_le_min_right σ (by omega)
  have hmin1 : 1 ≤ min (Nat.log 2 (m * n) + 1) σ := le_min (by omega) I.hsigma
  have hN_le : m * n ≤ (m * n) * min (Nat.log 2 (m * n) + 1) σ :=
    Nat.le_mul_of_pos_right _ hmin1
  have hmul_le : (m * n) * min (Nat.log 2 n + 1) σ ≤
      (m * n) * min (Nat.log 2 (m * n) + 1) σ := Nat.mul_le_mul_left _ hmin_mono
  change 300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 100 ≤
    450 * (m * n) * min (Nat.log 2 (m * n) + 1) σ
  have h1 : 300 * (m * n) * min (Nat.log 2 n + 1) σ =
      300 * ((m * n) * min (Nat.log 2 n + 1) σ) := by ring
  have h2 : 450 * (m * n) * min (Nat.log 2 (m * n) + 1) σ =
      450 * ((m * n) * min (Nat.log 2 (m * n) + 1) σ) := by ring
  clear * - hN1 hn_le_N hN_le hmul_le h1 h2; omega

/-! ## Top-Level Word-RAM Program for `LCS-ΣL` -/

/-- Structured Word-RAM code for `LCS-ΣL`. -/
private def lcsAlphaLCode : Code .standard 30 :=
  .seq (ram[
      spZero ← #0; spOne ← #1; spTwo ← #2;
      spM ← *spOne; spN ← *spTwo;
      spT0 ← #3; spSigma ← *spT0 ])
    (.branch (.lt spZero spM)
      (.seq (ram[
          spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
          spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
          spPowBase ← spLogBase + spM ])
        (.seq (alphaRevArrayCode spVBase spLogBase spM)
          (.seq (alphaRevArrayCode spWBase spPowBase spN)
            (.seq (ram[
                spVBase ← spLogBase; spWBase ← spPowBase;
                spLogBase ← spPowBase + spN;
                spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ])
              alphaOneSideCoreCode))))
      (ram[ dqAns ← #0 ]))

/-- 30-register standard-basis Word-RAM program solving `LCS-ΣL` (`main.tex:493-497`) in
`O(N * min (log N + 1) σ)` time by reversing `v` and `w` into scratch space and running
`alphaOneSideCoreCode`. -/
public def lcsAlphaLProgram : Program .standard 30 :=
  lcsAlphaLCode.program dqAns

/-- Exact time and correctness certificate for `lcsAlphaLProgram`. -/
public theorem computesInTime_lcsAlphaLProgram :
    lcsAlphaLProgram.ComputesInTime
      (fun _ (I : LCSAlphaOneSideInstance) ↦ I.encode)
      (fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
        60 * I.w.length + 120)
      (fun I w ↦ I.FitsWidth w)
      (fun I ↦ lcsAlphaLLength I.v I.w I.gcFn) := by
  unfold lcsAlphaLProgram
  refine lcsAlphaLCode.computesInTime_program
    (encode := fun _ (I : LCSAlphaOneSideInstance) ↦ I.encode)
    (time := fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
      60 * I.w.length + 119)
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I ↦ lcsAlphaLLength I.v I.w I.gcFn) dqAns fun I width hFitAll _ ↦ ?_
  set m := I.v.length
  set n := I.w.length
  set σ := I.sigma
  have hF3 : Fits width 3 := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFm : Fits width m := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFn : Fits width n := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hFs : Fits width σ := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
  have hpre_ex : ∃ s0, ExecWithin (B := .standard) width (ram[
      spZero ← #0; spOne ← #1; spTwo ← #2;
      spM ← *spOne; spN ← *spTwo;
      spT0 ← #3; spSigma ← *spT0 ]) (.init I.encode) s0 7 ∧
      s0.mem = (Data.init I.encode : Data 30).mem ∧ SpConstEnv s0 ∧
      s0.regs spM = m ∧ s0.regs spN = n ∧ s0.regs spSigma = σ := by
    let s0 : Data 30 := (((((((Data.init I.encode : Data 30).set spZero 0).set spOne 1).set
      spTwo 2).set spM m).set spN n).set spT0 3).set spSigma σ
    have hst : ExecWithin (B := .standard) width (ram[
        spZero ← #0; spOne ← #1; spTwo ← #2;
        spM ← *spOne; spN ← *spTwo;
        spT0 ← #3; spSigma ← *spT0 ]) (.init I.encode) s0 7 := by
      wram_exec [I.init_mem_m, I.init_mem_n, I.init_mem_sigma]
    exact ⟨s0, hst, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0M, hs0N, hs0Sig⟩ := hpre_ex
  by_cases hm0 : 0 < m
  · have hc : (Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    have hF_4 : Fits width 4 := hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_4m : Fits width (4 + m) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_4mn : Fits width (4 + m + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_s1 : Fits width (4 + m + n + σ) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_s2 : Fits width (4 + m + n + σ + σ) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_m2 : Fits width (4 + m + n + σ + σ + m) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hs1_ex : ∃ s1, ExecWithin (B := .standard) width (ram[
        spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
        spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
        spPowBase ← spLogBase + spM ]) s0 s1 6 ∧
        s1.mem = s0.mem ∧ SpConstEnv s1 ∧
        s1.regs spM = m ∧ s1.regs spN = n ∧ s1.regs spSigma = σ ∧
        s1.regs spVBase = 4 ∧ s1.regs spWBase = 4 + m ∧ s1.regs spGCBase = 4 + m + n ∧
        s1.regs spLogBase = 4 + m + n + 2 * σ ∧
        s1.regs spPowBase = 4 + 2 * m + n + 2 * σ := by
      let s1 : Data 30 := ((((((s0.set spVBase 4).set spWBase (4 + m)).set spGCBase
        (4 + m + n)).set spLogBase (4 + m + n + σ)).set spLogBase (4 + m + n + σ + σ)).set
        spPowBase (4 + m + n + σ + σ + m))
      have hst : ExecWithin (B := .standard) width (ram[
          spVBase ← #4; spWBase ← spVBase + spM; spGCBase ← spWBase + spN;
          spLogBase ← spGCBase + spSigma; spLogBase ← spLogBase + spSigma;
          spPowBase ← spLogBase + spM ]) s0 s1 6 := by
        wram_exec [hs0M, hs0N, hs0Sig]
      exact ⟨s1, hst, rfl, ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, hs0M, hs0N, hs0Sig, rfl, rfl, rfl,
        by change 4 + m + n + σ + σ = 4 + m + n + 2 * σ; omega,
        by change 4 + m + n + σ + σ + m = 4 + 2 * m + n + 2 * σ; omega⟩
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1M, hs1N, hs1Sig, hs1VB, hs1WB, hs1GB, hs1LB, hs1PB⟩ := hs1_ex
    have hFitV : ∀ a ∈ I.v, Fits width a := fun a ha ↦
      hFitAll.of_le (by have := I.hv_alpha a ha; simp only [alphaOneSideTotalSize_eq]; omega)
    have hFitW : ∀ b ∈ I.w, Fits width b := fun b hb ↦
      hFitAll.of_le (by have := I.hw_alpha b hb; simp only [alphaOneSideTotalSize_eq]; omega)
    have hFrv : Fits width ((4 + m + n + 2 * σ) + m + 2) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    obtain ⟨s2, hs2, hs2v, hs2Mod, hs2Keep⟩ := exec_alphaRevArray
      (rSrc := spVBase) (rDst := spLogBase) (rLen := spM)
      (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      hs1C.hone hs1VB hs1LB hs1M
      (fun i hi ↦ by rw [hs1mem, hs0mem]; exact I.init_mem_v hi) (by omega) hFrv hFitV
    have hFrw : Fits width ((4 + 2 * m + n + 2 * σ) + n + 2) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    obtain ⟨s3, hs3, hs3w, hs3Mod, hs3Keep⟩ := exec_alphaRevArray
      (rSrc := spWBase) (rDst := spPowBase) (rLen := spN)
      (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      ((hs2Keep spOne (Or.inl (by decide))).trans hs1C.hone)
      ((hs2Keep spWBase (Or.inr (by decide))).trans hs1WB)
      ((hs2Keep spPowBase (Or.inl (by decide))).trans hs1PB)
      ((hs2Keep spN (Or.inl (by decide))).trans hs1N)
      (fun j hj ↦ by
        rw [hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns]; omega), hs1mem, hs0mem]
        exact I.init_mem_w hj) (by omega) hFrw hFitW
    have hF_wb : Fits width ((4 + 2 * m + n + 2 * σ) + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_p1 : Fits width ((4 + 2 * m + n + 2 * σ) + n + n) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hF_p2 : Fits width ((4 + 2 * m + n + 2 * σ) + n + n + 1) :=
      hFitAll.of_le (by simp only [alphaOneSideTotalSize_eq]; omega)
    have hs4_ex : ∃ s4, ExecWithin (B := .standard) width (ram[
        spVBase ← spLogBase; spWBase ← spPowBase;
        spLogBase ← spPowBase + spN;
        spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s3 s4 5 ∧
        s4.mem = s3.mem ∧ SpConstEnv s4 ∧
        s4.regs spM = m ∧ s4.regs spN = n ∧ s4.regs spSigma = σ ∧
        s4.regs spVBase = 4 + m + n + 2 * σ ∧
        s4.regs spWBase = 4 + 2 * m + n + 2 * σ ∧
        s4.regs spGCBase = 4 + m + n ∧
        s4.regs spLogBase = 4 + 2 * m + 2 * n + 2 * σ ∧
        s4.regs spPowBase = (4 + 2 * m + 2 * n + 2 * σ) + n + 1 := by
      let s4 : Data 30 := (((((s3.set spVBase (4 + m + n + 2 * σ)).set spWBase
        (4 + 2 * m + n + 2 * σ)).set spLogBase ((4 + 2 * m + n + 2 * σ) + n)).set spPowBase
        ((4 + 2 * m + n + 2 * σ) + n + n)).set spPowBase ((4 + 2 * m + n + 2 * σ) + n + n + 1))
      have hst : ExecWithin (B := .standard) width (ram[
          spVBase ← spLogBase; spWBase ← spPowBase;
          spLogBase ← spPowBase + spN;
          spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s3 s4 5 := by
        wram_exec [(hs3Keep spLogBase (Or.inl (by decide))).trans
            ((hs2Keep spLogBase (Or.inl (by decide))).trans hs1LB),
          (hs3Keep spPowBase (Or.inl (by decide))).trans
            ((hs2Keep spPowBase (Or.inl (by decide))).trans hs1PB),
          (hs3Keep spN (Or.inl (by decide))).trans ((hs2Keep spN (Or.inl (by decide))).trans hs1N),
          (hs3Keep spOne (Or.inl (by decide))).trans
            ((hs2Keep spOne (Or.inl (by decide))).trans hs1C.hone)]
      exact ⟨s4, hst, rfl,
        ⟨(hs3Keep spZero (Or.inl (by decide))).trans
            ((hs2Keep spZero (Or.inl (by decide))).trans hs1C.hzero),
         (hs3Keep spOne (Or.inl (by decide))).trans
            ((hs2Keep spOne (Or.inl (by decide))).trans hs1C.hone),
         (hs3Keep spTwo (Or.inl (by decide))).trans
            ((hs2Keep spTwo (Or.inl (by decide))).trans hs1C.htwo)⟩,
        (hs3Keep spM (Or.inl (by decide))).trans ((hs2Keep spM (Or.inl (by decide))).trans hs1M),
        (hs3Keep spN (Or.inl (by decide))).trans ((hs2Keep spN (Or.inl (by decide))).trans hs1N),
        (hs3Keep spSigma (Or.inr (by decide))).trans
          ((hs2Keep spSigma (Or.inr (by decide))).trans hs1Sig),
        rfl, rfl,
        (hs3Keep spGCBase (Or.inr (by decide))).trans
          ((hs2Keep spGCBase (Or.inr (by decide))).trans hs1GB),
        by change (4 + 2 * m + n + 2 * σ) + n = 4 + 2 * m + 2 * n + 2 * σ; omega,
        by change (4 + 2 * m + n + 2 * σ) + n + n + 1 = (4 + 2 * m + 2 * n + 2 * σ) + n + 1; omega⟩
    obtain ⟨s4, hs4, hs4mem, hs4C, hs4M, hs4N, hs4Sig, hs4VB, hs4WB, hs4GB, hs4LB, hs4PB⟩ := hs4_ex
    have hvalid : ∀ a < σ, (I.gcFn a).Valid I.w.reverse.length := fun a ha ↦ by
      rw [List.length_reverse]
      simp only [LCSAlphaOneSideInstance.gcFn_eq]
      rw [dite_eq_left (I.hgc_len ▸ ha)]
      exact I.hgc_valid _ (List.getElem_mem _)
    have hgc : ∀ a < σ, s4.mem (4 + m + n + 2 * a) = (I.gcFn a).lower ∧
        s4.mem (4 + m + n + 2 * a + 1) = (I.gcFn a).upper := fun a ha ↦ by
      have h1 : s4.mem (4 + m + n + 2 * a) =
          (Data.init I.encode : Data 30).mem (4 + m + n + 2 * a) := by
        rw [hs4mem, hs3Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
          hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
          hs1mem, hs0mem]
      have h2 : s4.mem (4 + m + n + 2 * a + 1) =
          (Data.init I.encode : Data 30).mem (4 + m + n + 2 * a + 1) := by
        rw [hs4mem, hs3Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
          hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
          hs1mem, hs0mem]
      rw [h1, h2]
      simp only [LCSAlphaOneSideInstance.gcFn_eq]
      rw [dite_eq_left (I.hgc_len ▸ ha)]
      exact I.init_mem_gc ha
    have hZero : ∀ addr, 4 + 2 * m + 2 * n + 2 * σ ≤ addr → s4.mem addr = 0 := fun addr ha ↦ by
      rw [hs4mem, hs3Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
        hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega),
        hs1mem, hs0mem]
      exact Data.init_mem_of_length_lt (r := 30) (by rw [I.length_encode]; clear * - ha; omega)
    have hFcore : Fits width ((4 + 2 * m + 2 * n + 2 * σ) + 2 * I.w.reverse.length + 8 +
        max (2 * σ + I.v.reverse.length * I.w.reverse.length +
          min σ (Nat.log 2 I.w.reverse.length + 1) *
            deq2DSize I.v.reverse.length I.w.reverse.length)
          (sqSparseSize I.v.reverse.length I.w.reverse.length) +
        2 * I.w.reverse.length + 32) := by
      simpa [LCSAlphaOneSideInstance.fitsWidth_iff, alphaOneSideTotalSize_eq] using hFitAll
    obtain ⟨y, hy, hyAns⟩ := exec_alphaOneSideCore (v := I.v.reverse) (w := I.w.reverse)
      (by rw [List.length_reverse]; exact hm0) (by simpa using I.hmn) I.hsigma
      (fun a ha ↦ I.hv_alpha a (List.mem_reverse.mp ha)) hvalid hs4C
      (by simpa using hs4M) (by simpa using hs4N) hs4Sig hs4VB hs4WB hs4GB hs4LB
      (by simpa using hs4PB)
      (fun i hi ↦ by
        have hilen : i < m := by simpa [m] using hi
        rw [hs4mem, hs3Mod _ (by
          simp only [Block.mem_footprint, Block.Owns]
          clear * - hilen; omega)]
        exact hs2v i hi)
      (fun j hj ↦ by rw [hs4mem]; exact hs3w j hj)
      hgc (by simp only [List.length_reverse]; clear * -; omega)
      (by simp only [List.length_reverse]; clear * -; omega)
      (by clear * -; omega) hZero hFcore
      (fun a ha ↦ hFitV a (List.mem_reverse.mp ha))
      (fun b hb ↦ hFitW b (List.mem_reverse.mp hb))
    have hmn_le : m ≤ n := I.hmn
    exact ⟨y, (hs0.seq (ExecWithin.branch_pos hc
      (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy)))))).mono (by
        simp only [List.length_reverse]
        change 7 + (6 + (9 * m + 3 + (9 * n + 3 + (5 +
          (300 * (m * n) * min (Nat.log 2 n + 1) σ + 40 * n + 60)))) + 1) ≤
          300 * (m * n) * min (Nat.log 2 n + 1) σ + 60 * n + 119
        clear * - hmn_le; omega),
      by rw [hyAns, ← lcsAlphaLLength_eq_lcsAlphaRLength_reverse]⟩
  · have hc : ¬(Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    have hm_eq : m = 0 := by omega
    have h0 : ExecWithin (B := .standard) width (ram[ dqAns ← #0 ]) s0 (s0.set dqAns 0) 1 := by
      wram_exec
    have hlcs0 : lcsAlphaLLength I.v I.w I.gcFn = 0 := by
      have := lcsAlphaLength_le_left I.v I.w I.gcFn (fun _ ↦ GapConstraint.trivial I.w.length)
      simp only [lcsAlphaLLength_eq]; omega
    exact ⟨s0.set dqAns 0, (hs0.seq (ExecWithin.branch_neg hc h0)).mono (by clear * -; omega),
      by simp [hlcs0]⟩

/-- Section 3.3 (`sec:alphc`, `main.tex:493-497`): `LCS-ΣL` is uniformly computable on a
standard-basis Word-RAM in `O(N * min (log n + 1) σ + n + 1)` instructions. -/
public theorem uniformComputableInTime_lcsAlphaL :
    UniformComputableInTime .standard
      (fun I : LCSAlphaOneSideInstance ↦ lcsAlphaLLength I.v I.w I.gcFn)
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 300 * (I.v.length * I.w.length) * min (Nat.log 2 I.w.length + 1) I.sigma +
        60 * I.w.length + 120)
      (fun I w ↦ I.FitsWidth w) :=
  ⟨30, lcsAlphaLProgram, computesInTime_lcsAlphaLProgram,
    fun I ↦ LCSAlphaOneSideInstance.inputAdmissible I⟩

/-- Clean `O(N * min (log N + 1) σ)` specialization of `LCS-ΣL` (`main.tex:493-497`) for all
nonempty instances (`1 ≤ |v| ≤ |w|`). -/
public theorem uniformComputableInTime_lcsAlphaL_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSAlphaOneSideInstance // 1 ≤ I.v.length } ↦
        lcsAlphaLLength I.1.v I.1.w I.1.gcFn)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 500 * (I.1.v.length * I.1.w.length) *
        min (Nat.log 2 (I.1.v.length * I.1.w.length) + 1) I.1.sigma)
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨30, lcsAlphaLProgram, ?_, fun I ↦ LCSAlphaOneSideInstance.inputAdmissible I.1⟩
  intro ⟨I, hm1⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaLProgram I w hw hif
  refine ⟨t, ht, htle.trans ?_⟩
  set m := I.v.length
  set n := I.w.length
  set σ := I.sigma
  have hN1 : 1 ≤ m * n := Nat.mul_le_mul hm1 (hm1.trans I.hmn)
  have hn_le_N : n ≤ m * n := Nat.le_mul_of_pos_left n hm1
  have hlog_mono : Nat.log 2 n ≤ Nat.log 2 (m * n) := Nat.log_mono_right hn_le_N
  have hmin_mono : min (Nat.log 2 n + 1) σ ≤ min (Nat.log 2 (m * n) + 1) σ :=
    min_le_min_right σ (by omega)
  have hmin1 : 1 ≤ min (Nat.log 2 (m * n) + 1) σ := le_min (by omega) I.hsigma
  have hN_le : m * n ≤ (m * n) * min (Nat.log 2 (m * n) + 1) σ :=
    Nat.le_mul_of_pos_right _ hmin1
  have hmul_le : (m * n) * min (Nat.log 2 n + 1) σ ≤
      (m * n) * min (Nat.log 2 (m * n) + 1) σ := Nat.mul_le_mul_left _ hmin_mono
  change 300 * (m * n) * min (Nat.log 2 n + 1) σ + 60 * n + 120 ≤
    500 * (m * n) * min (Nat.log 2 (m * n) + 1) σ
  have h1 : 300 * (m * n) * min (Nat.log 2 n + 1) σ =
      300 * ((m * n) * min (Nat.log 2 n + 1) σ) := by ring
  have h2 : 500 * (m * n) * min (Nat.log 2 (m * n) + 1) σ =
      500 * ((m * n) * min (Nat.log 2 (m * n) + 1) σ) := by ring
  clear * - hN1 hn_le_N hN_le hmul_le h1 h2; omega

/-! ## Concrete Non-Vacuity Witnesses for `LCS-ΣR` and `LCS-ΣL` -/

/-- Shared concrete palindrome strings `v = [0, 1, 1, 0]` and `w = [0, 1, 0, 1, 0]` and distinct
gap constraints `[⟨1, 2⟩, ⟨0, 1⟩]` for `LCS-ΣR` / `LCS-ΣL` non-vacuity. -/
private def alphaOneSideWitnessInst : LCSAlphaOneSideInstance where
  v := [0, 1, 1, 0]
  w := [0, 1, 0, 1, 0]
  sigma := 2
  gc := [⟨1, 2⟩, ⟨0, 1⟩]
  hmn := by decide
  hsigma := by decide
  hv_alpha := by decide
  hw_alpha := by decide
  hgc_len := rfl
  hgc_valid := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- No `(leftFn, rightFn)`-subsequence of `[0, 1, 1, 0]` has length `4` when `rightFn 0 = ⟨1, 2⟩`.
-/
public theorem alphaWitness_no_len4 {leftFn rightFn : ℕ → GapConstraint} (hr0 : rightFn 0 = ⟨1, 2⟩)
    {s : List ℕ} (hs : s.length = 4)
    (hsv : IsAlphaGCSubseq leftFn rightFn s [0, 1, 1, 0]) : False := by
  rcases hsv with ⟨ev, -, hsat⟩
  have hbij : ∀ k : Fin s.length, (ev k).1 = k.1 := by
    intro k
    have hge : k.1 ≤ (ev k).1 := by
      induction h : k.1 generalizing k with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt : ev ⟨t, by omega⟩ < ev k := ev.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have := ih ⟨t, by omega⟩ rfl
        exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
    have hle : (ev k).1 + (s.length - 1 - k.1) ≤ 3 := by
      have hstep : ∀ d (hd : k.1 + d < s.length), (ev k).1 + d ≤ (ev ⟨k.1 + d, hd⟩).1 := by
        intro d
        induction d with
        | zero => intro hd; simp
        | succ d ih =>
          intro hd
          have hlt : ev ⟨k.1 + d, by omega⟩ < ev ⟨k.1 + (d + 1), hd⟩ :=
            ev.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
      have htop := hstep (s.length - 1 - k.1) (by omega)
      have hlt4 : (ev ⟨k.1 + (s.length - 1 - k.1), by omega⟩).1 < 4 := (ev _).2
      omega
    omega
  have h23 := (hsat 2 (by omega)).2
  have he2 : (ev ⟨2, by omega⟩).1 = 2 := hbij ⟨2, by omega⟩
  have he3 : (ev ⟨3, by omega⟩).1 = 3 := hbij ⟨3, by omega⟩
  have hgap : gapLen ev 2 (by omega) = 0 := by simp only [gapLen_eq]; rw [he2, he3]
  have hsym : ([0, 1, 1, 0] : List ℕ)[(ev ⟨3, by omega⟩).1]'(ev _).2 = 0 := by simp [he3]
  rw [hgap, hsym, hr0] at h23
  exact absurd h23.1 (by decide)

/-- Witness embedding of `[0, 1, 0]` into `[0, 1, 1, 0]` at indices `0, 1, 3`. -/
public def alphaWitnessEmbV : Fin 3 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ match i.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩)
    (by decide)

/-- Witness embedding of `[0, 1, 0]` into `[0, 1, 0, 1, 0]` at indices `0, 1, 4`. -/
public def alphaWitnessEmbW : Fin 3 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ match i.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨4, by decide⟩)
    (by decide)

/-- Exact optimal length `3` on `alphaOneSideWitnessInst` for `LCS-ΣR`. -/
private theorem alphaOneSideWitnessInst_lcsR :
    lcsAlphaRLength alphaOneSideWitnessInst.v alphaOneSideWitnessInst.w
      alphaOneSideWitnessInst.gcFn = 3 := by
  have hgc0 : alphaOneSideWitnessInst.gcFn 0 = ⟨1, 2⟩ := by
    simp [alphaOneSideWitnessInst, LCSAlphaOneSideInstance.gcFn_eq]
  have hgc1 : alphaOneSideWitnessInst.gcFn 1 = ⟨0, 1⟩ := by
    simp [alphaOneSideWitnessInst, LCSAlphaOneSideInstance.gcFn_eq]
  apply lcsAlphaLength_eq_of_isGreatest
  refine ⟨⟨[0, 1, 0], rfl, ⟨alphaWitnessEmbV, by decide, ?_⟩,
    ⟨alphaWitnessEmbW, by decide, ?_⟩⟩, ?_⟩
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    rcases hi2 with rfl | rfl
    · change (GapConstraint.trivial 5).Contains 0 ∧ (alphaOneSideWitnessInst.gcFn 1).Contains 0
      rw [hgc1]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · change (GapConstraint.trivial 5).Contains 1 ∧ (alphaOneSideWitnessInst.gcFn 0).Contains 1
      rw [hgc0]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    rcases hi2 with rfl | rfl
    · change (GapConstraint.trivial 5).Contains 0 ∧ (alphaOneSideWitnessInst.gcFn 1).Contains 0
      rw [hgc1]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · change (GapConstraint.trivial 5).Contains 2 ∧ (alphaOneSideWitnessInst.gcFn 0).Contains 2
      rw [hgc0]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · rintro k ⟨s, rfl, hsv, -⟩
    have hle : s.length ≤ 4 := by
      have := hsv.length_le
      simpa [alphaOneSideWitnessInst] using this
    by_contra hgt
    exact alphaWitness_no_len4 (rightFn := alphaOneSideWitnessInst.gcFn) hgc0
      (show s.length = 4 by omega) hsv

/-- Non-vacuity witness for `LCS-ΣR` (`lcsAlphaRProgram`) on a concrete `|v| = 4`, `|w| = 5`,
`σ = 2` instance where the symbol gap constraints strictly reduce the LCS from `4` to `3`. -/
public theorem lcsAlphaR_nonvacuity_witness :
    ∃ I : LCSAlphaOneSideInstance, I.sigma = 2 ∧ I.v.length = 4 ∧ I.w.length = 5 ∧
      lcsAlphaRLength I.v I.w I.gcFn = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcsAlphaRProgram (.init I.encode) 3 t ∧
          t ≤ 450 * (I.v.length * I.w.length) *
            min (Nat.log 2 (I.v.length * I.w.length) + 1) I.sigma := by
  let I := alphaOneSideWitnessInst
  obtain ⟨w, hw, hif⟩ := LCSAlphaOneSideInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaRProgram I w hw hif
  refine ⟨I, rfl, rfl, rfl, alphaOneSideWitnessInst_lcsR, w, hw, t,
    alphaOneSideWitnessInst_lcsR ▸ ht, ?_⟩
  have hm : I.v.length = 4 := rfl
  have hn : I.w.length = 5 := rfl
  have hs : I.sigma = 2 := rfl
  have hlog5 : Nat.log 2 5 = 2 := by decide
  have hlog20 : Nat.log 2 (4 * 5) = 4 := by decide
  dsimp only at htle
  rw [hm, hn, hs, hlog5] at htle
  rw [hm, hn, hs, hlog20]
  exact htle.trans (by decide)

/-- Non-vacuity witness for `LCS-ΣL` (`lcsAlphaLProgram`) on a concrete `|v| = 4`, `|w| = 5`,
`σ = 2` instance with exact optimal length `3`. -/
public theorem lcsAlphaL_nonvacuity_witness :
    ∃ I : LCSAlphaOneSideInstance, I.sigma = 2 ∧ I.v.length = 4 ∧ I.w.length = 5 ∧
      lcsAlphaLLength I.v I.w I.gcFn = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcsAlphaLProgram (.init I.encode) 3 t ∧
          t ≤ 500 * (I.v.length * I.w.length) *
            min (Nat.log 2 (I.v.length * I.w.length) + 1) I.sigma := by
  let I := alphaOneSideWitnessInst
  have hlcsL : lcsAlphaLLength I.v I.w I.gcFn = 3 := by
    rw [lcsAlphaLLength_eq_lcsAlphaRLength_reverse]
    have hvrev : I.v.reverse = I.v := rfl
    have hwrev : I.w.reverse = I.w := rfl
    rw [hvrev, hwrev]
    exact alphaOneSideWitnessInst_lcsR
  obtain ⟨w, hw, hif⟩ := LCSAlphaOneSideInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaLProgram I w hw hif
  refine ⟨I, rfl, rfl, rfl, hlcsL, w, hw, t, hlcsL ▸ ht, ?_⟩
  have hm : I.v.length = 4 := rfl
  have hn : I.w.length = 5 := rfl
  have hs : I.sigma = 2 := rfl
  have hlog5 : Nat.log 2 5 = 2 := by decide
  have hlog20 : Nat.log 2 (4 * 5) = 4 := by decide
  dsimp only at htle
  rw [hm, hn, hs, hlog5] at htle
  rw [hm, hn, hs, hlog20]
  exact htle.trans (by decide)

end Papers.arxiv_2304_05270
