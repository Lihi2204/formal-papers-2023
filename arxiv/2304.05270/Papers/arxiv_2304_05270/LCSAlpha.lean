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
public import Papers.arxiv_2304_05270.LCSAlphaOneSide
public import Papers.arxiv_2304_05270.LCSAlphaTwoDeq
public import Papers.arxiv_2304_05270.LCSAlphaTwoSparse
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Word-RAM Algorithm for Two-Sided `LCS-Σ`

Combines the multi-sparse-table engine (`LCSAlphaTwoSparse`) and the Lemma 4 multi-deque engine
(`LCSAlphaTwoDeq`) via a runtime branch on `Nat.log 2 n + 1 < σ` to obtain the exact uniform
Word-RAM algorithm of Section 3.3 (`sec:alphc`, `main.tex:493-497`) of Adamson, Kosche, Koß,
Manea, and Siemer (`arXiv:2304.05270`) for two-sided symbol gap constraints (`LCS-Σ`) in
`O(N * σ * min (log N + 1) σ)` time, while re-exporting `LCSAlphaOneSide` (`LCS-ΣR` and `LCS-ΣL`).

## Main definitions

* `lcsAlphaProgram`: 30-register standard-basis Word-RAM program for `LCS-Σ`.

## Main results

* `uniformComputableInTime_lcsAlpha`, `uniformComputableInTime_lcsAlpha_pos`: `LCS-Σ` in
  `O(N * σ * min (log N + 1) σ)` instructions.
* `lcsAlpha_nonvacuity_witness`: concrete non-degenerate execution witness with distinct
  nontrivial `leftC` and `rightC` tables.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Header Setup Subroutines for `LCS-Σ` -/

/-- Writes the 4-word header `[leftBase, rightBase, hdrBase + 4, sqSparseSize m n]` at
`hdrBase = spGCBase` for `alphaTwoSparseCode` (`spT4 = Nat.log 2 n + 1`). -/
private def alphaTwoSparseSetupCode : Code .standard 30 :=
  .seq (addMulCode spT4 spMN spT5 spT0)
    (.seq (ram[
        spT1 ← spWBase + spN;
        spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
        spT3 ← #4; spT3 ← spGCBase + spT3 ])
      (ram[
        *spGCBase ← spT1;
        spT0 ← spGCBase + spOne; *spT0 ← spT2;
        spT0 ← spT0 + spOne; *spT0 ← spT3;
        spT0 ← spT0 + spOne; *spT0 ← spT5 ]))

/-- Exact `O(log n + 1)` execution certificate for `alphaTwoSparseSetupCode`. -/
private theorem exec_alphaTwoSparseSetup {hdrBase vBase wBase m n σ width : ℕ} {x : Data 30}
    (hC : SpConstEnv x) (hM : x.regs spM = m) (hN : x.regs spN = n)
    (hMN : x.regs spMN = m * n) (hK : x.regs spK = Nat.log 2 n)
    (hT4 : x.regs spT4 = Nat.log 2 n + 1)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hHB : x.regs spGCBase = hdrBase) (hSig : x.regs spSigma = σ)
    (hFit : Fits width (hdrBase + sqSparseSize m n + 8))
    (hWle : wBase + n + 2 * σ ≤ hdrBase) :
    ∃ y, ExecWithin width alphaTwoSparseSetupCode x y (4 * (Nat.log 2 n + 1) + 17) ∧
      SpConstEnv y ∧
      y.regs spM = m ∧ y.regs spN = n ∧ y.regs spMN = m * n ∧ y.regs spK = Nat.log 2 n ∧
      y.regs spLogBase = x.regs spLogBase ∧ y.regs spPowBase = x.regs spPowBase ∧
      y.regs spVBase = vBase ∧ y.regs spWBase = wBase ∧
      y.regs spGCBase = hdrBase ∧ y.regs spSigma = σ ∧
      y.mem hdrBase = wBase + n ∧ y.mem (hdrBase + 1) = wBase + n + 2 * σ ∧
      y.mem (hdrBase + 2) = hdrBase + 4 ∧ y.mem (hdrBase + 3) = sqSparseSize m n ∧
      Modifies (Block.mk hdrBase 4).footprint x.mem y.mem := by
  have hFmul : Fits width ((Nat.log 2 n + 1) * (m * n) + (Nat.log 2 n + 1) + 1) :=
    hFit.of_le (by
      have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      simp only [sqSparseSize_eq]; clear * - hlog_le hWle; omega)
  obtain ⟨s1, hs1, hs1T5, hs1mem, hs1Keep⟩ := exec_addMul
    (rCount := spT4) (rStep := spMN) (rDst := spT5) (rIdx := spT0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hC.hone hT4 hMN hFmul
  have hs1T5' : s1.regs spT5 = sqSparseSize m n := hs1T5
  have hF1 : Fits width (wBase + n) := hFit.of_le (by clear * - hWle; omega)
  have hF2 : Fits width (wBase + n + σ) := hFit.of_le (by clear * - hWle; omega)
  have hF3 : Fits width (wBase + n + σ + σ) := hFit.of_le (by clear * - hWle; omega)
  have hF4 : Fits width 4 := hFit.of_le (by clear * -; omega)
  have hF5 : Fits width (hdrBase + 4) := hFit.of_le (by clear * -; omega)
  have hF6 : Fits width (hdrBase + 1) := hFit.of_le (by clear * -; omega)
  have hF7 : Fits width (hdrBase + 2) := hFit.of_le (by clear * -; omega)
  have hF8 : Fits width (hdrBase + 3) := hFit.of_le (by clear * -; omega)
  have hFs2 : ∃ s2, ExecWithin (B := .standard) width (ram[
      spT1 ← spWBase + spN;
      spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
      spT3 ← #4; spT3 ← spGCBase + spT3 ]) s1 s2 5 ∧
      s2.mem = x.mem ∧ SpConstEnv s2 ∧
      s2.regs spT1 = wBase + n ∧ s2.regs spT2 = wBase + n + 2 * σ ∧
      s2.regs spT3 = hdrBase + 4 ∧ s2.regs spT5 = sqSparseSize m n ∧
      s2.regs spM = m ∧ s2.regs spN = n ∧ s2.regs spMN = m * n ∧ s2.regs spK = Nat.log 2 n ∧
      s2.regs spLogBase = x.regs spLogBase ∧ s2.regs spPowBase = x.regs spPowBase ∧
      s2.regs spVBase = vBase ∧ s2.regs spWBase = wBase ∧
      s2.regs spGCBase = hdrBase ∧ s2.regs spSigma = σ := by
    let s2 : Data 30 := (((((s1.set spT1 (wBase + n)).set spT2 (wBase + n + σ)).set spT2
      (wBase + n + σ + σ)).set spT3 4).set spT3 (hdrBase + 4))
    have hst : ExecWithin (B := .standard) width (ram[
        spT1 ← spWBase + spN;
        spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
        spT3 ← #4; spT3 ← spGCBase + spT3 ]) s1 s2 5 := by
      wram_exec [(hs1Keep spWBase (by decide) (by decide)).trans hWB,
        (hs1Keep spN (by decide) (by decide)).trans hN,
        (hs1Keep spSigma (by decide) (by decide)).trans hSig,
        (hs1Keep spGCBase (by decide) (by decide)).trans hHB]
    refine ⟨s2, hst, hs1mem,
      ⟨(hs1Keep spZero (by decide) (by decide)).trans hC.hzero,
       (hs1Keep spOne (by decide) (by decide)).trans hC.hone,
       (hs1Keep spTwo (by decide) (by decide)).trans hC.htwo⟩,
      rfl, by change wBase + n + σ + σ = wBase + n + 2 * σ; omega, rfl, hs1T5',
      (hs1Keep spM (by decide) (by decide)).trans hM,
      (hs1Keep spN (by decide) (by decide)).trans hN,
      (hs1Keep spMN (by decide) (by decide)).trans hMN,
      (hs1Keep spK (by decide) (by decide)).trans hK,
      hs1Keep spLogBase (by decide) (by decide),
      hs1Keep spPowBase (by decide) (by decide),
      (hs1Keep spVBase (by decide) (by decide)).trans hVB,
      (hs1Keep spWBase (by decide) (by decide)).trans hWB,
      (hs1Keep spGCBase (by decide) (by decide)).trans hHB,
      (hs1Keep spSigma (by decide) (by decide)).trans hSig⟩
  obtain ⟨s2, hs2, hs2mem, hs2C, hs2T1, hs2T2, hs2T3, hs2T5, hs2M, hs2N, hs2MN, hs2K,
    hs2LB, hs2PB, hs2VB, hs2WB, hs2HB, hs2Sig⟩ := hFs2
  let s3 : Data 30 := (((((((s2.write hdrBase (wBase + n)).set spT0 (hdrBase + 1)).write
    (hdrBase + 1) (wBase + n + 2 * σ)).set spT0 (hdrBase + 1 + 1)).write (hdrBase + 1 + 1)
    (hdrBase + 4)).set spT0 (hdrBase + 1 + 1 + 1)).write (hdrBase + 1 + 1 + 1) (sqSparseSize m n))
  have hst3 : ExecWithin (B := .standard) width (ram[
      *spGCBase ← spT1;
      spT0 ← spGCBase + spOne; *spT0 ← spT2;
      spT0 ← spT0 + spOne; *spT0 ← spT3;
      spT0 ← spT0 + spOne; *spT0 ← spT5 ]) s2 s3 7 := by
    wram_exec [hs2HB, hs2T1, hs2C.hone, hs2T2, hs2T3, hs2T5]
  refine ⟨s3, (hs1.seq (hs2.seq hst3)).mono (by omega),
    ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, hs2M, hs2N, hs2MN, hs2K, hs2LB, hs2PB,
    hs2VB, hs2WB, hs2HB, hs2Sig,
    by change Function.update (Function.update (Function.update (Function.update s2.mem
        hdrBase (wBase + n)) (hdrBase + 1) (wBase + n + 2 * σ)) (hdrBase + 1 + 1) (hdrBase + 4))
        (hdrBase + 1 + 1 + 1) (sqSparseSize m n) hdrBase = wBase + n
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_self],
    by change Function.update (Function.update (Function.update (Function.update s2.mem
        hdrBase (wBase + n)) (hdrBase + 1) (wBase + n + 2 * σ)) (hdrBase + 1 + 1) (hdrBase + 4))
        (hdrBase + 1 + 1 + 1) (sqSparseSize m n) (hdrBase + 1) = wBase + n + 2 * σ
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_self],
    by change Function.update (Function.update (Function.update (Function.update s2.mem
        hdrBase (wBase + n)) (hdrBase + 1) (wBase + n + 2 * σ)) (hdrBase + 1 + 1) (hdrBase + 4))
        (hdrBase + 1 + 1 + 1) (sqSparseSize m n) (hdrBase + 2) = hdrBase + 4
       rw [Function.update_of_ne (by omega), show hdrBase + 1 + 1 = hdrBase + 2 by omega,
         Function.update_self],
    by change Function.update (Function.update (Function.update (Function.update s2.mem
        hdrBase (wBase + n)) (hdrBase + 1) (wBase + n + 2 * σ)) (hdrBase + 1 + 1) (hdrBase + 4))
        (hdrBase + 1 + 1 + 1) (sqSparseSize m n) (hdrBase + 3) = sqSparseSize m n
       rw [show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega, Function.update_self],
    fun a ha ↦ by
      simp only [Block.mem_footprint, Block.Owns] at ha
      change Function.update (Function.update (Function.update (Function.update s2.mem
        hdrBase _) (hdrBase + 1) _) (hdrBase + 1 + 1) _) (hdrBase + 1 + 1 + 1) _ a = x.mem a
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hs2mem]⟩

/-- Writes the read-only header slots `0..7` and `11` at `hdrBase = spGCBase` for
`alphaTwoDeqMainCode` and copies `(m, n, hdrBase)` into `(dqM, dqN, dqExtra0)`. -/
private def alphaTwoDeqSetupCode : Code .standard 30 :=
  .seq (addMulCode spSigma spSigma spT5 spT0)
    (.seq (ram[
        spT4 ← spMN + spMN; spT4 ← spT4 + spMN;
        spT1 ← spN + spN; spT1 ← spT1 + spT1; spT1 ← spT1 + spN;
        spT4 ← spT4 + spT1 ])
      (.seq (addMulCode spSigma spT4 spT6 spT0)
        (.seq (ram[
            spT1 ← spWBase + spN;
            spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
            *spGCBase ← spSigma;
            spT3 ← spGCBase + spOne; *spT3 ← spT5;
            spT3 ← spT3 + spOne; *spT3 ← spT4 ])
          (.seq (ram[
              spT3 ← spT3 + spOne; *spT3 ← spT1;
              spT3 ← spT3 + spOne; *spT3 ← spT2;
              spT7 ← #12; spT7 ← spGCBase + spT7;
              spT3 ← spT3 + spOne; *spT3 ← spT7 ])
            (ram[
              spT7 ← spT7 + spT5; spT3 ← spT3 + spOne; *spT3 ← spT7;
              spT7 ← spT7 + spT5; spT3 ← spT3 + spOne; *spT3 ← spT7;
              spT3 ← #11; spT3 ← spGCBase + spT3; *spT3 ← spT6;
              dqM ← spM; dqN ← spN; dqExtra0 ← spGCBase ])))))

/-- Exact `O(σ)` execution certificate for `alphaTwoDeqSetupCode`. -/
private theorem exec_alphaTwoDeqSetup {hdrBase vBase wBase m n σ width : ℕ} {x : Data 30}
    (hσ : 1 ≤ σ) (hC : SpConstEnv x) (hM : x.regs spM = m) (hN : x.regs spN = n)
    (hMN : x.regs spMN = m * n) (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hHB : x.regs spGCBase = hdrBase) (hSig : x.regs spSigma = σ)
    (hWle : wBase + n + 2 * σ ≤ hdrBase)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8)) :
    ∃ y, ExecWithin width alphaTwoDeqSetupCode x y (8 * σ + 43) ∧
      DeqConstEnv y ∧
      y.regs dqM = m ∧ y.regs dqN = n ∧ y.regs dqExtra0 = hdrBase ∧
      y.regs dqVBase = vBase ∧ y.regs dqWBase = wBase ∧
      y.mem hdrBase = σ ∧ y.mem (hdrBase + 1) = σ * σ ∧
      y.mem (hdrBase + 2) = deq2DSize m n ∧
      y.mem (hdrBase + 3) = wBase + n ∧ y.mem (hdrBase + 4) = wBase + n + 2 * σ ∧
      y.mem (hdrBase + 5) = hdrBase + 12 ∧ y.mem (hdrBase + 6) = hdrBase + 12 + σ * σ ∧
      y.mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ) ∧
      y.mem (hdrBase + 11) = σ * deq2DSize m n ∧
      Modifies (Block.mk hdrBase 12).footprint x.mem y.mem := by
  have hsig_le : σ ≤ σ * σ := Nat.le_mul_self σ
  have hdeq_le1 : deq2DSize m n ≤ σ * deq2DSize m n := Nat.le_mul_of_pos_left _ hσ
  have hdeq_le2 : σ * deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
    Nat.mul_le_mul_right _ hsig_le
  have hdeq_le : deq2DSize m n ≤ (σ * σ) * deq2DSize m n := hdeq_le1.trans hdeq_le2
  have hFmul1 : Fits width (σ * σ + σ + 1) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * - hsig_le; omega)
  obtain ⟨s1, hs1, hs1T5, hs1mem, hs1Keep⟩ := exec_addMul
    (rCount := spSigma) (rStep := spSigma) (rDst := spT5) (rIdx := spT0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hC.hone hSig hSig hFmul1
  have hdeq_eq : deq2DSize m n = 3 * (m * n) + 5 * n := by simp only [deq2DSize_eq]; ring
  have hF2mn : Fits width (m * n + m * n) :=
    hFit.of_le (by
      simp only [alphaTwoDeqTotalSize_eq]; rw [hdeq_eq] at hdeq_le ⊢
      clear * - hdeq_le; omega)
  have hF3mn : Fits width (m * n + m * n + m * n) :=
    hFit.of_le (by
      simp only [alphaTwoDeqTotalSize_eq]; rw [hdeq_eq] at hdeq_le ⊢
      clear * - hdeq_le; omega)
  have hF2n : Fits width (n + n) :=
    hFit.of_le (by
      simp only [alphaTwoDeqTotalSize_eq]; rw [hdeq_eq] at hdeq_le ⊢
      clear * - hdeq_le; omega)
  have hF4n : Fits width (n + n + (n + n)) :=
    hFit.of_le (by
      simp only [alphaTwoDeqTotalSize_eq]; rw [hdeq_eq] at hdeq_le ⊢
      clear * - hdeq_le; omega)
  have hF5n : Fits width (n + n + (n + n) + n) :=
    hFit.of_le (by
      simp only [alphaTwoDeqTotalSize_eq]; rw [hdeq_eq] at hdeq_le ⊢
      clear * - hdeq_le; omega)
  have hFdeq : Fits width ((m * n + m * n + m * n) + (n + n + (n + n) + n)) :=
    hFit.of_le (by
      have heq : (m * n + m * n + m * n) + (n + n + (n + n) + n) = deq2DSize m n := by
        simp only [deq2DSize_eq]; ring
      rw [heq]; simp only [alphaTwoDeqTotalSize_eq]; clear * - hdeq_le; omega)
  have hFs2 : ∃ s2, ExecWithin (B := .standard) width (ram[
      spT4 ← spMN + spMN; spT4 ← spT4 + spMN;
      spT1 ← spN + spN; spT1 ← spT1 + spT1; spT1 ← spT1 + spN;
      spT4 ← spT4 + spT1 ]) s1 s2 6 ∧
      s2.mem = x.mem ∧ SpConstEnv s2 ∧
      s2.regs spT4 = deq2DSize m n ∧ s2.regs spT5 = σ * σ ∧
      s2.regs spM = m ∧ s2.regs spN = n ∧ s2.regs spVBase = vBase ∧ s2.regs spWBase = wBase ∧
      s2.regs spGCBase = hdrBase ∧ s2.regs spSigma = σ := by
    let s2 : Data 30 := ((((((s1.set spT4 (m * n + m * n)).set spT4 (m * n + m * n + m * n)).set
      spT1 (n + n)).set spT1 (n + n + (n + n))).set spT1 (n + n + (n + n) + n)).set spT4
      ((m * n + m * n + m * n) + (n + n + (n + n) + n)))
    have hst : ExecWithin (B := .standard) width (ram[
        spT4 ← spMN + spMN; spT4 ← spT4 + spMN;
        spT1 ← spN + spN; spT1 ← spT1 + spT1; spT1 ← spT1 + spN;
        spT4 ← spT4 + spT1 ]) s1 s2 6 := by
      wram_exec [(hs1Keep spMN (by decide) (by decide)).trans hMN,
        (hs1Keep spN (by decide) (by decide)).trans hN]
    refine ⟨s2, hst, hs1mem,
      ⟨(hs1Keep spZero (by decide) (by decide)).trans hC.hzero,
       (hs1Keep spOne (by decide) (by decide)).trans hC.hone,
       (hs1Keep spTwo (by decide) (by decide)).trans hC.htwo⟩,
      by change (m * n + m * n + m * n) + (n + n + (n + n) + n) = deq2DSize m n
         simp only [deq2DSize_eq]; ring,
      hs1T5,
      (hs1Keep spM (by decide) (by decide)).trans hM,
      (hs1Keep spN (by decide) (by decide)).trans hN,
      (hs1Keep spVBase (by decide) (by decide)).trans hVB,
      (hs1Keep spWBase (by decide) (by decide)).trans hWB,
      (hs1Keep spGCBase (by decide) (by decide)).trans hHB,
      (hs1Keep spSigma (by decide) (by decide)).trans hSig⟩
  obtain ⟨s2, hs2, hs2mem, hs2C, hs2T4, hs2T5, hs2M, hs2N, hs2VB, hs2WB, hs2HB, hs2Sig⟩ := hFs2
  have hFmul2 : Fits width (σ * deq2DSize m n + σ + 1) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * - hsig_le hdeq_le2; omega)
  obtain ⟨s3, hs3, hs3T6, hs3mem, hs3Keep⟩ := exec_addMul
    (rCount := spSigma) (rStep := spT4) (rDst := spT6) (rIdx := spT0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs2C.hone hs2Sig hs2T4 hFmul2
  have hF_wn : Fits width (wBase + n) := hFit.of_le (by clear * - hWle; omega)
  have hF_wns : Fits width (wBase + n + σ) := hFit.of_le (by clear * - hWle; omega)
  have hF_wn2s : Fits width (wBase + n + σ + σ) := hFit.of_le (by clear * - hWle; omega)
  have hF_h1 : Fits width (hdrBase + 1) := hFit.of_le (by clear * -; omega)
  have hF_h2 : Fits width (hdrBase + 2) := hFit.of_le (by clear * -; omega)
  have hF_h3 : Fits width (hdrBase + 3) := hFit.of_le (by clear * -; omega)
  have hF_h4 : Fits width (hdrBase + 4) := hFit.of_le (by clear * -; omega)
  have hF_h5 : Fits width (hdrBase + 5) := hFit.of_le (by clear * -; omega)
  have hF_h6 : Fits width (hdrBase + 6) := hFit.of_le (by clear * -; omega)
  have hF_h7 : Fits width (hdrBase + 7) := hFit.of_le (by clear * -; omega)
  have hF_h11 : Fits width (hdrBase + 11) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * -; omega)
  have hF_h12 : Fits width (hdrBase + 12) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * -; omega)
  have hF_h12s : Fits width (hdrBase + 12 + σ * σ) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * -; omega)
  have hF_h122s : Fits width (hdrBase + 12 + σ * σ + σ * σ) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; clear * -; omega)
  have hFs4 : ∃ s4, ExecWithin (B := .standard) width (ram[
      spT1 ← spWBase + spN;
      spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
      *spGCBase ← spSigma;
      spT3 ← spGCBase + spOne; *spT3 ← spT5;
      spT3 ← spT3 + spOne; *spT3 ← spT4 ]) s3 s4 8 ∧
      s4.mem hdrBase = σ ∧ s4.mem (hdrBase + 1) = σ * σ ∧ s4.mem (hdrBase + 2) = deq2DSize m n ∧
      (∀ a, a ≠ hdrBase → a ≠ hdrBase + 1 → a ≠ hdrBase + 2 → s4.mem a = x.mem a) ∧
      SpConstEnv s4 ∧ s4.regs spT1 = wBase + n ∧ s4.regs spT2 = wBase + n + 2 * σ ∧
      s4.regs spT3 = hdrBase + 2 ∧ s4.regs spT5 = σ * σ ∧ s4.regs spT6 = σ * deq2DSize m n ∧
      s4.regs spM = m ∧ s4.regs spN = n ∧ s4.regs spVBase = vBase ∧ s4.regs spWBase = wBase ∧
      s4.regs spGCBase = hdrBase := by
    let s4 : Data 30 := ((((((((s3.set spT1 (wBase + n)).set spT2 (wBase + n + σ)).set spT2
      (wBase + n + σ + σ)).write hdrBase σ).set spT3 (hdrBase + 1)).write (hdrBase + 1)
      (σ * σ)).set spT3 (hdrBase + 1 + 1)).write (hdrBase + 1 + 1) (deq2DSize m n))
    have hst : ExecWithin (B := .standard) width (ram[
        spT1 ← spWBase + spN;
        spT2 ← spT1 + spSigma; spT2 ← spT2 + spSigma;
        *spGCBase ← spSigma;
        spT3 ← spGCBase + spOne; *spT3 ← spT5;
        spT3 ← spT3 + spOne; *spT3 ← spT4 ]) s3 s4 8 := by
      wram_exec [(hs3Keep spWBase (by decide) (by decide)).trans hs2WB,
        (hs3Keep spN (by decide) (by decide)).trans hs2N,
        (hs3Keep spSigma (by decide) (by decide)).trans hs2Sig,
        (hs3Keep spGCBase (by decide) (by decide)).trans hs2HB,
        (hs3Keep spOne (by decide) (by decide)).trans hs2C.hone,
        (hs3Keep spT5 (by decide) (by decide)).trans hs2T5,
        (hs3Keep spT4 (by decide) (by decide)).trans hs2T4]
    refine ⟨s4, hst,
      by change Function.update (Function.update (Function.update s3.mem hdrBase σ)
          (hdrBase + 1) (σ * σ)) (hdrBase + 1 + 1) (deq2DSize m n) hdrBase = σ
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_self],
      by change Function.update (Function.update (Function.update s3.mem hdrBase σ)
          (hdrBase + 1) (σ * σ)) (hdrBase + 1 + 1) (deq2DSize m n) (hdrBase + 1) = σ * σ
         rw [Function.update_of_ne (by omega), Function.update_self],
      by change Function.update (Function.update (Function.update s3.mem hdrBase σ)
          (hdrBase + 1) (σ * σ)) (hdrBase + 1 + 1) (deq2DSize m n) (hdrBase + 2) = deq2DSize m n
         rw [show hdrBase + 1 + 1 = hdrBase + 2 by omega, Function.update_self],
      fun a h0 h1 h2 ↦ ?_,
      ⟨(hs3Keep spZero (by decide) (by decide)).trans hs2C.hzero,
       (hs3Keep spOne (by decide) (by decide)).trans hs2C.hone,
       (hs3Keep spTwo (by decide) (by decide)).trans hs2C.htwo⟩,
      rfl, by change wBase + n + σ + σ = wBase + n + 2 * σ; omega,
      by change hdrBase + 1 + 1 = hdrBase + 2; omega,
      (hs3Keep spT5 (by decide) (by decide)).trans hs2T5, hs3T6,
      (hs3Keep spM (by decide) (by decide)).trans hs2M,
      (hs3Keep spN (by decide) (by decide)).trans hs2N,
      (hs3Keep spVBase (by decide) (by decide)).trans hs2VB,
      (hs3Keep spWBase (by decide) (by decide)).trans hs2WB,
      (hs3Keep spGCBase (by decide) (by decide)).trans hs2HB⟩
    change Function.update (Function.update (Function.update s3.mem hdrBase _) (hdrBase + 1) _)
      (hdrBase + 1 + 1) _ a = x.mem a
    rw [Function.update_of_ne (by omega), Function.update_of_ne h1, Function.update_of_ne h0,
      hs3mem, hs2mem]
  obtain ⟨s4, hs4, hs4m0, hs4m1, hs4m2, hs4keep, hs4C, hs4T1, hs4T2, hs4T3, hs4T5, hs4T6,
    hs4M, hs4N, hs4VB, hs4WB, hs4HB⟩ := hFs4
  have hFs5 : ∃ s5, ExecWithin (B := .standard) width (ram[
      spT3 ← spT3 + spOne; *spT3 ← spT1;
      spT3 ← spT3 + spOne; *spT3 ← spT2;
      spT7 ← #12; spT7 ← spGCBase + spT7;
      spT3 ← spT3 + spOne; *spT3 ← spT7 ]) s4 s5 8 ∧
      s5.mem hdrBase = σ ∧ s5.mem (hdrBase + 1) = σ * σ ∧ s5.mem (hdrBase + 2) = deq2DSize m n ∧
      s5.mem (hdrBase + 3) = wBase + n ∧ s5.mem (hdrBase + 4) = wBase + n + 2 * σ ∧
      s5.mem (hdrBase + 5) = hdrBase + 12 ∧
      (∀ a, a < hdrBase ∨ hdrBase + 6 ≤ a → s5.mem a = x.mem a) ∧
      SpConstEnv s5 ∧ s5.regs spT3 = hdrBase + 5 ∧ s5.regs spT5 = σ * σ ∧
      s5.regs spT6 = σ * deq2DSize m n ∧ s5.regs spT7 = hdrBase + 12 ∧
      s5.regs spM = m ∧ s5.regs spN = n ∧ s5.regs spVBase = vBase ∧ s5.regs spWBase = wBase ∧
      s5.regs spGCBase = hdrBase := by
    let s5 : Data 30 := ((((((((s4.set spT3 (hdrBase + 2 + 1)).write (hdrBase + 2 + 1)
      (wBase + n)).set spT3 (hdrBase + 2 + 1 + 1)).write (hdrBase + 2 + 1 + 1)
      (wBase + n + 2 * σ)).set spT7 12).set spT7 (hdrBase + 12)).set spT3
      (hdrBase + 2 + 1 + 1 + 1)).write (hdrBase + 2 + 1 + 1 + 1) (hdrBase + 12))
    have hst : ExecWithin (B := .standard) width (ram[
        spT3 ← spT3 + spOne; *spT3 ← spT1;
        spT3 ← spT3 + spOne; *spT3 ← spT2;
        spT7 ← #12; spT7 ← spGCBase + spT7;
        spT3 ← spT3 + spOne; *spT3 ← spT7 ]) s4 s5 8 := by
      wram_exec [hs4T3, hs4C.hone, hs4T1, hs4T2, hs4HB]
    refine ⟨s5, hst,
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1) _)
          (hdrBase + 2 + 1 + 1) _) (hdrBase + 2 + 1 + 1 + 1) _ hdrBase = _
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega)]; exact hs4m0,
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1) _)
          (hdrBase + 2 + 1 + 1) _) (hdrBase + 2 + 1 + 1 + 1) _ (hdrBase + 1) = _
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega)]; exact hs4m1,
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1) _)
          (hdrBase + 2 + 1 + 1) _) (hdrBase + 2 + 1 + 1 + 1) _ (hdrBase + 2) = _
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega)]; exact hs4m2,
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1)
          (wBase + n)) (hdrBase + 2 + 1 + 1) (wBase + n + 2 * σ)) (hdrBase + 2 + 1 + 1 + 1)
          (hdrBase + 12) (hdrBase + 3) = wBase + n
         rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           show hdrBase + 2 + 1 = hdrBase + 3 by omega, Function.update_self],
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1)
          (wBase + n)) (hdrBase + 2 + 1 + 1) (wBase + n + 2 * σ)) (hdrBase + 2 + 1 + 1 + 1)
          (hdrBase + 12) (hdrBase + 4) = wBase + n + 2 * σ
         rw [Function.update_of_ne (by omega), show hdrBase + 2 + 1 + 1 = hdrBase + 4 by omega,
           Function.update_self],
      by change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1)
          (wBase + n)) (hdrBase + 2 + 1 + 1) (wBase + n + 2 * σ)) (hdrBase + 2 + 1 + 1 + 1)
          (hdrBase + 12) (hdrBase + 5) = hdrBase + 12
         rw [show hdrBase + 2 + 1 + 1 + 1 = hdrBase + 5 by omega, Function.update_self],
      fun a ha ↦ by
        change Function.update (Function.update (Function.update s4.mem (hdrBase + 2 + 1) _)
          (hdrBase + 2 + 1 + 1) _) (hdrBase + 2 + 1 + 1 + 1) _ a = x.mem a
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hs4keep a (by omega) (by omega) (by omega),
      ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩,
      by change hdrBase + 2 + 1 + 1 + 1 = hdrBase + 5; omega, hs4T5, hs4T6, rfl,
      hs4M, hs4N, hs4VB, hs4WB, hs4HB⟩
  obtain ⟨s5, hs5, hs5m0, hs5m1, hs5m2, hs5m3, hs5m4, hs5m5, hs5keep, hs5C, hs5T3, hs5T5,
    hs5T6, hs5T7, hs5M, hs5N, hs5VB, hs5WB, hs5HB⟩ := hFs5
  let s6 : Data 30 := ((((((((((((s5.set spT7 (hdrBase + 12 + σ * σ)).set spT3
    (hdrBase + 5 + 1)).write (hdrBase + 5 + 1) (hdrBase + 12 + σ * σ)).set spT7
    (hdrBase + 12 + σ * σ + σ * σ)).set spT3 (hdrBase + 5 + 1 + 1)).write (hdrBase + 5 + 1 + 1)
    (hdrBase + 12 + σ * σ + σ * σ)).set spT3 11).set spT3 (hdrBase + 11)).write (hdrBase + 11)
    (σ * deq2DSize m n)).set dqM m).set dqN n).set dqExtra0 hdrBase)
  have hst6 : ExecWithin (B := .standard) width (ram[
      spT7 ← spT7 + spT5; spT3 ← spT3 + spOne; *spT3 ← spT7;
      spT7 ← spT7 + spT5; spT3 ← spT3 + spOne; *spT3 ← spT7;
      spT3 ← #11; spT3 ← spGCBase + spT3; *spT3 ← spT6;
      dqM ← spM; dqN ← spN; dqExtra0 ← spGCBase ]) s5 s6 12 := by
    wram_exec [hs5T7, hs5T5, hs5T3, hs5C.hone, hs5HB, hs5T6, hs5M, hs5N]
  refine ⟨s6, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hst6))))).mono (by omega),
    ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩, rfl, rfl, rfl, hs5VB, hs5WB,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ hdrBase = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m0,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ (hdrBase + 1) = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m1,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ (hdrBase + 2) = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m2,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ (hdrBase + 3) = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m3,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ (hdrBase + 4) = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m4,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ (hdrBase + 5) = _
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega)]; exact hs5m5,
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1)
        (hdrBase + 12 + σ * σ)) (hdrBase + 5 + 1 + 1) (hdrBase + 12 + σ * σ + σ * σ))
        (hdrBase + 11) (σ * deq2DSize m n) (hdrBase + 6) = hdrBase + 12 + σ * σ
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         show hdrBase + 5 + 1 = hdrBase + 6 by omega, Function.update_self],
    by change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1)
        (hdrBase + 12 + σ * σ)) (hdrBase + 5 + 1 + 1) (hdrBase + 12 + σ * σ + σ * σ))
        (hdrBase + 11) (σ * deq2DSize m n) (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ)
       rw [Function.update_of_ne (by omega), show hdrBase + 5 + 1 + 1 = hdrBase + 7 by omega,
         Function.update_self]; omega,
    by simp [s6],
    fun a ha ↦ by
      simp only [Block.mem_footprint, Block.Owns] at ha
      change Function.update (Function.update (Function.update s5.mem (hdrBase + 5 + 1) _)
        (hdrBase + 5 + 1 + 1) _) (hdrBase + 11) _ a = x.mem a
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hs5keep a (by omega)⟩

/-! ## Top-Level Word-RAM Program for `LCS-Σ` -/

/-- Structured Word-RAM code for `LCS-Σ`. -/
private def lcsAlphaCode : Code .standard 30 :=
  .seq (ram[
      spZero ← #0; spOne ← #1; spTwo ← #2;
      spM ← *spOne; spN ← *spTwo;
      spT0 ← #3; spSigma ← *spT0 ])
    (.branch (.lt spZero spM)
      (.seq (ram[
          spVBase ← #4; spWBase ← spVBase + spM;
          spLogBase ← spWBase + spN;
          spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
          spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
          spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ])
        (.seq (addMulCode spM spN spMN spT0)
          (.seq sqSparseLogCode
            (.seq (ram[
                spGCBase ← spLogBase + spN; spGCBase ← spGCBase + spN;
                spGCBase ← spGCBase + spTwo; spT4 ← spK + spOne ])
              (.branch (.lt spT4 spSigma)
                (.seq alphaTwoSparseSetupCode
                  (.seq alphaTwoSparseCode (ram[ dqAns ← spAns ])))
                (.seq alphaTwoDeqSetupCode alphaTwoDeqMainCode))))))
      (ram[ dqAns ← #0 ]))

/-- 30-register standard-basis Word-RAM program solving `LCS-Σ` (`main.tex:493-497`) in
`O(N * σ * min (log N + 1) σ)` time. -/
public def lcsAlphaProgram : Program .standard 30 :=
  lcsAlphaCode.program dqAns

/-- Exact time and correctness certificate for `lcsAlphaProgram`. -/
public theorem computesInTime_lcsAlphaProgram :
    lcsAlphaProgram.ComputesInTime
      (fun _ (I : LCSAlphaInstance) ↦ I.encode)
      (fun I _ ↦ 400 * (I.v.length * I.w.length) * I.sigma *
        min (Nat.log 2 I.w.length + 1) I.sigma + 50 * I.w.length + 120)
      (fun I w ↦ I.FitsWidth w)
      (fun I ↦ lcsAlphaLength I.v I.w I.leftFn I.rightFn) := by
  unfold lcsAlphaProgram
  refine lcsAlphaCode.computesInTime_program
    (encode := fun _ (I : LCSAlphaInstance) ↦ I.encode)
    (time := fun I _ ↦ 400 * (I.v.length * I.w.length) * I.sigma *
      min (Nat.log 2 I.w.length + 1) I.sigma + 50 * I.w.length + 119)
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I ↦ lcsAlphaLength I.v I.w I.leftFn I.rightFn) dqAns fun I width hFitAll _ ↦ ?_
  set m := I.v.length
  set n := I.w.length
  set σ := I.sigma
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hF3 : Fits width 3 := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
  have hFm : Fits width m := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
  have hFn : Fits width n := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
  have hFs : Fits width σ := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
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
  · have hc0 : (Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    set workBase := 4 + m + n + 4 * σ
    have hF_4 : Fits width 4 := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_4m : Fits width (4 + m) := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_4mn : Fits width (4 + m + n) := hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_s1 : Fits width (4 + m + n + σ) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_s2 : Fits width (4 + m + n + σ + σ) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_s3 : Fits width (4 + m + n + σ + σ + σ) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_s4 : Fits width (4 + m + n + σ + σ + σ + σ) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_p1 : Fits width (4 + m + n + σ + σ + σ + σ + n) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hF_p2 : Fits width (4 + m + n + σ + σ + σ + σ + n + 1) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; omega)
    have hs1_ex : ∃ s1, ExecWithin (B := .standard) width (ram[
        spVBase ← #4; spWBase ← spVBase + spM;
        spLogBase ← spWBase + spN;
        spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
        spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
        spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s0 s1 9 ∧
        s1.mem = s0.mem ∧ SpConstEnv s1 ∧
        s1.regs spM = m ∧ s1.regs spN = n ∧ s1.regs spSigma = σ ∧
        s1.regs spVBase = 4 ∧ s1.regs spWBase = 4 + m ∧
        s1.regs spLogBase = workBase ∧ s1.regs spPowBase = workBase + n + 1 := by
      let s1 : Data 30 := (((((((((s0.set spVBase 4).set spWBase (4 + m)).set spLogBase
        (4 + m + n)).set spLogBase (4 + m + n + σ)).set spLogBase (4 + m + n + σ + σ)).set
        spLogBase (4 + m + n + σ + σ + σ)).set spLogBase (4 + m + n + σ + σ + σ + σ)).set
        spPowBase (4 + m + n + σ + σ + σ + σ + n)).set spPowBase
        (4 + m + n + σ + σ + σ + σ + n + 1))
      have hst : ExecWithin (B := .standard) width (ram[
          spVBase ← #4; spWBase ← spVBase + spM;
          spLogBase ← spWBase + spN;
          spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
          spLogBase ← spLogBase + spSigma; spLogBase ← spLogBase + spSigma;
          spPowBase ← spLogBase + spN; spPowBase ← spPowBase + spOne ]) s0 s1 9 := by
        wram_exec [hs0M, hs0N, hs0Sig, hs0C.hone]
      exact ⟨s1, hst, rfl, ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, hs0M, hs0N, hs0Sig, rfl, rfl,
        by change 4 + m + n + σ + σ + σ + σ = workBase; unfold workBase; omega,
        by change 4 + m + n + σ + σ + σ + σ + n + 1 = workBase + n + 1; unfold workBase; omega⟩
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1M, hs1N, hs1Sig, hs1VB, hs1WB, hs1LB, hs1PB⟩ := hs1_ex
    have hFmul : Fits width (m * n + m + 1) := hFitAll.of_le (by
      have hmn_le : m * n ≤ σ * (m * n) := Nat.le_mul_of_pos_left _ I.hsigma
      have hmn' : m ≤ n := I.hmn
      have hmx := le_max_left
        (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
        (σ * sqSparseSize m n)
      change m * n + m + 1 ≤ alphaTotalSize m n σ
      simp only [alphaTotalSize_eq]; clear * - hmn_le hmn' hmx; omega)
    obtain ⟨s2, hs2, hs2MN, hs2mem, hs2Keep⟩ := exec_addMul
      (rCount := spM) (rStep := spN) (rDst := spMN) (rIdx := spT0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs1C.hone hs1M hs1N hFmul
    have hs2C : SpConstEnv s2 :=
      ⟨(hs2Keep spZero (by decide) (by decide)).trans hs1C.hzero,
       (hs2Keep spOne (by decide) (by decide)).trans hs1C.hone,
       (hs2Keep spTwo (by decide) (by decide)).trans hs1C.htwo⟩
    have hFlog : Fits width (max (workBase + n + 4) ((workBase + n + 1) + 2 * n + 4)) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq, workBase]; clear * -; omega)
    obtain ⟨s3, hs3, hs3K, hs3Log, hs3Mod, hs3C, hs3Lo, hs3Hi⟩ := exec_sqSparseLog
      (by have := I.hmn; omega) hs2C
      ((hs2Keep spN (by decide) (by decide)).trans hs1N)
      ((hs2Keep spLogBase (by decide) (by decide)).trans hs1LB)
      ((hs2Keep spPowBase (by decide) (by decide)).trans hs1PB)
      (Or.inl (by clear * -; omega)) hFlog
    have hFh1 : Fits width (workBase + n) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq, workBase]; clear * -; omega)
    have hFh2 : Fits width (workBase + n + n) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq, workBase]; clear * -; omega)
    have hFh3 : Fits width (workBase + n + n + 2) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq, workBase]; clear * -; omega)
    have hFh4 : Fits width (Nat.log 2 n + 1) :=
      hFitAll.of_le (by simp only [alphaTotalSize_eq]; clear * - hlog_le; omega)
    have hs4_ex : ∃ s4, ExecWithin (B := .standard) width (ram[
        spGCBase ← spLogBase + spN; spGCBase ← spGCBase + spN;
        spGCBase ← spGCBase + spTwo; spT4 ← spK + spOne ]) s3 s4 4 ∧
        s4.mem = s3.mem ∧ SpConstEnv s4 ∧
        s4.regs spGCBase = workBase + 2 * n + 2 ∧ s4.regs spT4 = Nat.log 2 n + 1 ∧
        s4.regs spM = m ∧ s4.regs spN = n ∧ s4.regs spMN = m * n ∧ s4.regs spK = Nat.log 2 n ∧
        s4.regs spLogBase = workBase ∧ s4.regs spPowBase = workBase + n + 1 ∧
        s4.regs spVBase = 4 ∧ s4.regs spWBase = 4 + m ∧ s4.regs spSigma = σ := by
      let s4 : Data 30 := ((((s3.set spGCBase (workBase + n)).set spGCBase
        (workBase + n + n)).set spGCBase (workBase + n + n + 2)).set spT4 (Nat.log 2 n + 1))
      have hst : ExecWithin (B := .standard) width (ram[
          spGCBase ← spLogBase + spN; spGCBase ← spGCBase + spN;
          spGCBase ← spGCBase + spTwo; spT4 ← spK + spOne ]) s3 s4 4 := by
        wram_exec [(hs3Lo spLogBase (by decide) (by decide)).trans
            ((hs2Keep spLogBase (by decide) (by decide)).trans hs1LB),
          (hs3Lo spN (by decide)
            (by decide)).trans ((hs2Keep spN (by decide) (by decide)).trans hs1N),
          hs3C.htwo, hs3K, hs3C.hone]
      exact ⟨s4, hst, rfl, ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩,
        by change workBase + n + n + 2 = workBase + 2 * n + 2; omega, rfl,
        (hs3Lo spM (by decide)
          (by decide)).trans ((hs2Keep spM (by decide) (by decide)).trans hs1M),
        (hs3Lo spN (by decide)
          (by decide)).trans ((hs2Keep spN (by decide) (by decide)).trans hs1N),
        (hs3Lo spMN (by decide) (by decide)).trans hs2MN, hs3K,
        (hs3Lo spLogBase (by decide) (by decide)).trans
          ((hs2Keep spLogBase (by decide) (by decide)).trans hs1LB),
        (hs3Lo spPowBase (by decide) (by decide)).trans
          ((hs2Keep spPowBase (by decide) (by decide)).trans hs1PB),
        (hs3Hi spVBase (by decide)).trans ((hs2Keep spVBase (by decide) (by decide)).trans hs1VB),
        (hs3Hi spWBase (by decide)).trans ((hs2Keep spWBase (by decide) (by decide)).trans hs1WB),
        (hs3Hi spSigma (by decide)).trans ((hs2Keep spSigma (by decide) (by decide)).trans hs1Sig)⟩
    obtain ⟨s4, hs4, hs4mem, hs4C, hs4HB, hs4T4, hs4M, hs4N, hs4MN, hs4K, hs4LB, hs4PB,
      hs4VB, hs4WB, hs4Sig⟩ := hs4_ex
    have hs4_lt : ∀ a, a < workBase → s4.mem a = (Data.init I.encode : Data 30).mem a :=
      fun a ha ↦ by
        rw [hs4mem, hs3Mod a (by
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
          clear * - ha; omega), hs2mem, hs1mem, hs0mem]
    have hs4_ge : ∀ a, workBase + 2 * n + 2 ≤ a → s4.mem a = 0 := fun a ha ↦ by
      rw [hs4mem, hs3Mod a (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
        clear * - ha hlog_le; omega), hs2mem, hs1mem, hs0mem]
      exact Data.init_mem_of_length_lt (r := 30) (by
        rw [I.length_encode]
        change 3 + m + n + 4 * σ < a
        unfold workBase at ha; clear * - ha; omega)
    have hleftV : ∀ a < σ, (I.leftFn a).Valid n := fun a ha ↦ by
      simp only [LCSAlphaInstance.leftFn_eq]; rw [dite_eq_left (I.hleft_len ▸ ha)]
      exact I.hleft_valid _ (List.getElem_mem _)
    have hrightV : ∀ a < σ, (I.rightFn a).Valid n := fun a ha ↦ by
      simp only [LCSAlphaInstance.rightFn_eq]; rw [dite_eq_left (I.hright_len ▸ ha)]
      exact I.hright_valid _ (List.getElem_mem _)
    have hEqLcs := matMaxPrefix_alphaCellBest_eq_lcsAlphaLength (leftFn := I.leftFn)
      (rightFn := I.rightFn) I.hmn I.hv_alpha
    have hN_ge_m : m ≤ m * n := Nat.le_mul_of_pos_right m (by have := I.hmn; omega)
    have hN_le_Ns : m * n ≤ (m * n) * σ := Nat.le_mul_of_pos_right _ I.hsigma
    by_cases hlt : Nat.log 2 n + 1 < σ
    · have hc1 : (Cond.lt spT4 spSigma).Holds s4 := by
        rw [Cond.holds_lt, hs4T4, hs4Sig]; exact hlt
      have hFset : Fits width ((workBase + 2 * n + 2) + sqSparseSize m n + 8) :=
        hFitAll.of_le (by
          have h1 : sqSparseSize m n ≤ σ * sqSparseSize m n :=
            Nat.le_mul_of_pos_left _ I.hsigma
          have hmx := le_max_right
            (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
            (σ * sqSparseSize m n)
          change (workBase + 2 * n + 2) + sqSparseSize m n + 8 ≤ alphaTotalSize m n σ
          simp only [alphaTotalSize_eq, workBase]; clear * - h1 hmx; omega)
      obtain ⟨s5, hs5, hs5C, hs5M, hs5N, hs5MN, hs5K, hs5LB, hs5PB, hs5VB, hs5WB, hs5HB, hs5Sig,
        hs5h0, hs5h1, hs5h2, hs5h3, hs5Mod⟩ := exec_alphaTwoSparseSetup hs4C hs4M hs4N hs4MN hs4K
        hs4T4 hs4VB hs4WB hs4HB hs4Sig hFset (by unfold workBase; clear * -; omega)
      have hs5_lt : ∀ a, a < workBase → s5.mem a = (Data.init I.encode : Data 30).mem a :=
        fun a ha ↦ by
          rw [hs5Mod a (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega)]
          exact hs4_lt a ha
      have hRO : AlphaTwoReadOnly 4 (4 + m) (4 + m + n) (4 + m + n + 2 * σ) workBase
          (workBase + n + 1) (workBase + 2 * n + 2) (workBase + 2 * n + 6)
          I.v I.w σ I.leftFn I.rightFn s5.mem :=
        ⟨fun i hi ↦ (hs5_lt _ (by
            have hi' : i < m := hi
            unfold workBase; clear * - hi'; omega)).trans (I.init_mem_v hi),
         fun j hj ↦ (hs5_lt _ (by
            have hj' : j < n := hj
            unfold workBase; clear * - hj'; omega)).trans (I.init_mem_w hj),
         fun p hp ↦ by
           have hl := I.init_mem_left (r := 30) hp
           simp only [LCSAlphaInstance.leftFn_eq]; rw [dite_eq_left (I.hleft_len ▸ hp)]
           exact ⟨(hs5_lt _ (by unfold workBase; clear * - hp; omega)).trans hl.1,
             (hs5_lt _ (by unfold workBase; clear * - hp; omega)).trans hl.2⟩,
         fun a ha ↦ by
           have hr := I.init_mem_right (r := 30) ha
           simp only [LCSAlphaInstance.rightFn_eq]; rw [dite_eq_left (I.hright_len ▸ ha)]
           exact ⟨(hs5_lt _ (by unfold workBase; clear * - ha; omega)).trans hr.1,
             (hs5_lt _ (by unfold workBase; clear * - ha; omega)).trans hr.2⟩,
         ⟨by simpa using hs5h0, by simpa [Nat.add_assoc] using hs5h1,
          by simpa [Nat.add_assoc] using hs5h2, hs5h3⟩,
         (hs4mem ▸ hs3Log).of_modifies (Or.inl (by clear * -; omega))
           (Or.inl (by clear * - hlog_le; omega)) hs5Mod,
         by change 4 + m ≤ workBase + 2 * n + 6; unfold workBase; clear * -; omega,
         by change 4 + m + n ≤ workBase + 2 * n + 6; unfold workBase; clear * -; omega,
         by unfold workBase; clear * -; omega, by unfold workBase; clear * -; omega,
         by change workBase + (n + 1) ≤ workBase + 2 * n + 6; clear * -; omega,
         by change workBase + n + 1 + (Nat.log 2 n + 1) ≤ workBase + 2 * n + 6
            clear * - hlog_le; omega,
         by clear * -; omega⟩
      have hFsp : Fits width ((workBase + 2 * n + 6) + σ * sqSparseSize m n + 2 * n + 8) :=
        hFitAll.of_le (by
          have hmx := le_max_right
            (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
            (σ * sqSparseSize m n)
          change (workBase + 2 * n + 6) + σ * sqSparseSize m n + 2 * n + 8 ≤ alphaTotalSize m n σ
          simp only [alphaTotalSize_eq, workBase]; clear * - hmx; omega)
      have hFitV : ∀ a ∈ I.v, Fits width a := fun a ha ↦
        hFitAll.of_le (by
          have h := I.hv_alpha a ha
          change a ≤ alphaTotalSize I.v.length I.w.length I.sigma
          simp only [alphaTotalSize_eq]; clear * - h; omega)
      have hFitW : ∀ b ∈ I.w, Fits width b := fun b hb ↦
        hFitAll.of_le (by
          have h := I.hw_alpha b hb
          change b ≤ alphaTotalSize I.v.length I.w.length I.sigma
          simp only [alphaTotalSize_eq]; clear * - h; omega)
      obtain ⟨s6, hs6, hs6Ans, _⟩ := exec_alphaTwoSparse I.hmn I.hsigma I.hv_alpha hleftV hrightV
        hs5C hs5M hs5N hs5MN hs5K (hs5LB.trans hs4LB) (hs5PB.trans hs4PB) hs5VB hs5WB hs5HB hs5Sig
        hRO hFsp hFitV hFitW
      have hcopy : ExecWithin (B := .standard) width (ram[ dqAns ← spAns ]) s6
          (s6.set dqAns (matMaxPrefix (alphaCellBest I.v I.w σ I.leftFn I.rightFn) n (m * n))) 1 :=
        by wram_exec [hs6Ans]
      have hmin : min (Nat.log 2 n + 1) σ = Nat.log 2 n + 1 :=
        Nat.min_eq_left (by clear * - hlt; omega)
      have hmn_le : m ≤ n := I.hmn
      have hT : 7 + (9 + (4 * I.v.length + 4 + (15 * I.w.length + 9 + (4 +
          (4 * (Nat.log 2 I.w.length + 1) + 17 +
            (I.v.length * (I.w.length * (I.sigma * (35 * Nat.log 2 I.w.length + 124) + 30) + 6) +
              4 + 1) + 1)))) + 1) ≤
          400 * (I.v.length * I.w.length) * I.sigma * min (Nat.log 2 I.w.length + 1) I.sigma +
            50 * I.w.length + 119 := by
        change 7 + (9 + (4 * m + 4 + (15 * n + 9 + (4 + (4 * (Nat.log 2 n + 1) + 17 +
          (m * (n * (σ * (35 * Nat.log 2 n + 124) + 30) + 6) + 4 + 1) + 1)))) + 1) ≤
          400 * (m * n) * σ * min (Nat.log 2 n + 1) σ + 50 * n + 119
        rw [hmin]
        have h1 : m * (n * (σ * (35 * Nat.log 2 n + 124) + 30) + 6) =
            35 * (((m * n) * σ) * Nat.log 2 n) + 124 * ((m * n) * σ) + 30 * (m * n) + 6 * m := by
          ring
        have h2 : 400 * (m * n) * σ * (Nat.log 2 n + 1) =
            400 * (((m * n) * σ) * Nat.log 2 n) + 400 * ((m * n) * σ) := by ring
        clear * - hm0 hmn_le hlog_le hN_ge_m hN_le_Ns h1 h2; omega
      have hExec : ExecWithin width lcsAlphaCode (.init I.encode) _
          (7 + (9 + (4 * I.v.length + 4 + (15 * I.w.length + 9 + (4 +
            (4 * (Nat.log 2 I.w.length + 1) + 17 +
              (I.v.length * (I.w.length * (I.sigma * (35 * Nat.log 2 I.w.length + 124) + 30) + 6) +
                4 + 1) + 1)))) + 1)) :=
        hs0.seq (ExecWithin.branch_pos hc0 (hs1.seq (hs2.seq (hs3.seq (hs4.seq
          (ExecWithin.branch_pos hc1 (hs5.seq (hs6.seq hcopy))))))))
      exact ⟨_, hExec.mono hT, by
        change matMaxPrefix (alphaCellBest I.v I.w I.sigma I.leftFn I.rightFn) I.w.length
          (I.v.length * I.w.length) = lcsAlphaLength I.v I.w I.leftFn I.rightFn
        exact hEqLcs⟩
    · have hc1 : ¬(Cond.lt spT4 spSigma).Holds s4 := by
        rw [Cond.holds_lt, hs4T4, hs4Sig]; exact hlt
      have hmin : min σ (Nat.log 2 n + 1) = σ := Nat.min_eq_left (by clear * - hlt; omega)
      have hmin' : min (Nat.log 2 n + 1) σ = σ := Nat.min_eq_right (by clear * - hlt; omega)
      have hFdeq : Fits width ((workBase + 2 * n + 2) + alphaTwoDeqTotalSize m n σ + 8) :=
        hFitAll.of_le (by
          have hmx := le_max_left
            (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
            (σ * sqSparseSize m n)
          change (workBase + 2 * n + 2) + alphaTwoDeqTotalSize m n σ + 8 ≤ alphaTotalSize m n σ
          simp only [alphaTotalSize_eq, workBase, alphaTwoDeqTotalSize_eq]
          rw [hmin] at hmx ⊢; clear * - hmx; omega)
      obtain ⟨s5, hs5, hs5C, hs5M, hs5N, hs5T, hs5V, hs5W, hs5h0, hs5h1, hs5h2, hs5h3, hs5h4,
        hs5h5, hs5h6, hs5h7, hs5h11, hs5Mod⟩ := exec_alphaTwoDeqSetup I.hsigma hs4C hs4M hs4N
        hs4MN hs4VB hs4WB hs4HB hs4Sig (by unfold workBase; clear * -; omega) hFdeq
      have hs5_lt : ∀ a, a < workBase → s5.mem a = (Data.init I.encode : Data 30).mem a :=
        fun a ha ↦ by
          rw [hs5Mod a (by simp only [Block.mem_footprint, Block.Owns]; clear * - ha; omega)]
          exact hs4_lt a ha
      have hRO : AlphaTwoDeqReadOnly 4 (4 + m) (4 + m + n) (4 + m + n + 2 * σ)
          (workBase + 2 * n + 2) I.v I.w σ I.leftFn I.rightFn s5.mem :=
        ⟨fun i hi ↦ (hs5_lt _ (by
            have hi' : i < m := hi
            unfold workBase; clear * - hi'; omega)).trans (I.init_mem_v hi),
         fun j hj ↦ (hs5_lt _ (by
            have hj' : j < n := hj
            unfold workBase; clear * - hj'; omega)).trans (I.init_mem_w hj),
         fun p hp ↦ by
           have hl := I.init_mem_left (r := 30) hp
           simp only [LCSAlphaInstance.leftFn_eq]; rw [dite_eq_left (I.hleft_len ▸ hp)]
           exact ⟨(hs5_lt _ (by unfold workBase; clear * - hp; omega)).trans hl.1,
             (hs5_lt _ (by unfold workBase; clear * - hp; omega)).trans hl.2⟩,
         fun a ha ↦ by
           have hr := I.init_mem_right (r := 30) ha
           simp only [LCSAlphaInstance.rightFn_eq]; rw [dite_eq_left (I.hright_len ▸ ha)]
           exact ⟨(hs5_lt _ (by unfold workBase; clear * - ha; omega)).trans hr.1,
             (hs5_lt _ (by unfold workBase; clear * - ha; omega)).trans hr.2⟩,
         ⟨hs5h0, hs5h1, hs5h2, by simpa using hs5h3, by simpa [Nat.add_assoc] using hs5h4,
          hs5h5, hs5h6, hs5h7, hs5h11⟩,
         by change 4 + m ≤ workBase + 2 * n + 2; unfold workBase; clear * -; omega,
         by change 4 + m + n ≤ workBase + 2 * n + 2; unfold workBase; clear * -; omega,
         by unfold workBase; clear * -; omega, by unfold workBase; clear * -; omega⟩
      have hZ5 : ∀ k, 12 ≤ k → k < alphaTwoDeqTotalSize m n σ →
          s5.mem ((workBase + 2 * n + 2) + k) = 0 := fun k hk _ ↦ by
        rw [hs5Mod _ (by simp only [Block.mem_footprint, Block.Owns]; clear * - hk; omega)]
        exact hs4_ge _ (by clear * -; omega)
      obtain ⟨y, hy, hyAns⟩ := exec_alphaTwoDeq I.hsigma I.hv_alpha hleftV hrightV
        hs5C hs5M hs5N hs5V hs5W hs5T hRO hZ5 hFdeq
      have hss_le : m * (σ * σ) ≤ (m * n) * (σ * σ) := Nat.mul_le_mul_right _ hN_ge_m
      have hN_le_ss : m * n ≤ (m * n) * (σ * σ) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos I.hsigma I.hsigma)
      have hsig_le_n1 : σ ≤ n + 1 := by clear * - hlt hlog_le; omega
      have hmn_le : m ≤ n := I.hmn
      have hT : 7 + (9 + (4 * I.v.length + 4 + (15 * I.w.length + 9 + (4 +
          (8 * I.sigma + 43 +
            (I.v.length * (I.w.length * (278 * (I.sigma * I.sigma) + 52) +
              7 * (I.sigma * I.sigma) + 18) + 6) + 2)))) + 1) ≤
          400 * (I.v.length * I.w.length) * I.sigma * min (Nat.log 2 I.w.length + 1) I.sigma +
            50 * I.w.length + 119 := by
        change 7 + (9 + (4 * m + 4 + (15 * n + 9 + (4 + (8 * σ + 43 +
          (m * (n * (278 * (σ * σ) + 52) + 7 * (σ * σ) + 18) + 6) + 2)))) + 1) ≤
          400 * (m * n) * σ * min (Nat.log 2 n + 1) σ + 50 * n + 119
        rw [hmin']
        have h1 : m * (n * (278 * (σ * σ) + 52) + 7 * (σ * σ) + 18) =
            278 * ((m * n) * (σ * σ)) + 52 * (m * n) + 7 * (m * (σ * σ)) + 18 * m := by ring
        have h2 : 400 * (m * n) * σ * σ = 400 * ((m * n) * (σ * σ)) := by ring
        clear * - hm0 hmn_le hsig_le_n1 hN_ge_m hss_le hN_le_ss h1 h2; omega
      have hExec : ExecWithin width lcsAlphaCode (.init I.encode) y
          (7 + (9 + (4 * I.v.length + 4 + (15 * I.w.length + 9 + (4 +
            (8 * I.sigma + 43 +
              (I.v.length * (I.w.length * (278 * (I.sigma * I.sigma) + 52) +
                7 * (I.sigma * I.sigma) + 18) + 6) + 2)))) + 1)) :=
        hs0.seq (ExecWithin.branch_pos hc0 (hs1.seq (hs2.seq (hs3.seq (hs4.seq
          (ExecWithin.branch_neg hc1 (hs5.seq hy)))))))
      exact ⟨y, hExec.mono hT, by rw [hyAns, hEqLcs]⟩
  · have hc0 : ¬(Cond.lt spZero spM).Holds s0 := by rw [Cond.holds_lt, hs0C.hzero, hs0M]; exact hm0
    have hm_eq : m = 0 := by omega
    have h0 : ExecWithin (B := .standard) width (ram[ dqAns ← #0 ]) s0 (s0.set dqAns 0) 1 := by
      wram_exec
    have hlcs0 : lcsAlphaLength I.v I.w I.leftFn I.rightFn = 0 := by
      have := lcsAlphaLength_le_left I.v I.w I.leftFn I.rightFn; omega
    exact ⟨s0.set dqAns 0, (hs0.seq (ExecWithin.branch_neg hc0 h0)).mono (by clear * -; omega),
      by simp [hlcs0]⟩

/-- Section 3.3 (`sec:alphc`, `main.tex:493-497`): `LCS-Σ` is uniformly computable on a
standard-basis Word-RAM in `O(N * σ * min (log n + 1) σ + n + 1)` instructions. -/
public theorem uniformComputableInTime_lcsAlpha :
    UniformComputableInTime .standard
      (fun I : LCSAlphaInstance ↦ lcsAlphaLength I.v I.w I.leftFn I.rightFn)
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 400 * (I.v.length * I.w.length) * I.sigma *
        min (Nat.log 2 I.w.length + 1) I.sigma + 50 * I.w.length + 120)
      (fun I w ↦ I.FitsWidth w) :=
  ⟨30, lcsAlphaProgram, computesInTime_lcsAlphaProgram,
    fun I ↦ LCSAlphaInstance.inputAdmissible I⟩

/-- Clean `O(N * σ * min (log N + 1) σ)` specialization of `LCS-Σ` (`main.tex:493-497`) for all
nonempty instances (`1 ≤ |v| ≤ |w|`). -/
public theorem uniformComputableInTime_lcsAlpha_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSAlphaInstance // 1 ≤ I.v.length } ↦
        lcsAlphaLength I.1.v I.1.w I.1.leftFn I.1.rightFn)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 600 * (I.1.v.length * I.1.w.length) * I.1.sigma *
        min (Nat.log 2 (I.1.v.length * I.1.w.length) + 1) I.1.sigma)
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨30, lcsAlphaProgram, ?_, fun I ↦ LCSAlphaInstance.inputAdmissible I.1⟩
  intro ⟨I, hm1⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaProgram I w hw hif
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
  have hNs : m * n ≤ (m * n) * σ := Nat.le_mul_of_pos_right _ I.hsigma
  have hN_le : m * n ≤ (m * n) * σ * min (Nat.log 2 (m * n) + 1) σ :=
    hNs.trans (Nat.le_mul_of_pos_right _ hmin1)
  have hmul_le : (m * n) * σ * min (Nat.log 2 n + 1) σ ≤
      (m * n) * σ * min (Nat.log 2 (m * n) + 1) σ := Nat.mul_le_mul_left _ hmin_mono
  change 400 * (m * n) * σ * min (Nat.log 2 n + 1) σ + 50 * n + 120 ≤
    600 * (m * n) * σ * min (Nat.log 2 (m * n) + 1) σ
  have h1 : 400 * (m * n) * σ * min (Nat.log 2 n + 1) σ =
      400 * ((m * n) * σ * min (Nat.log 2 n + 1) σ) := by ring
  have h2 : 600 * (m * n) * σ * min (Nat.log 2 (m * n) + 1) σ =
      600 * ((m * n) * σ * min (Nat.log 2 (m * n) + 1) σ) := by ring
  clear * - hN1 hn_le_N hN_le hmul_le h1 h2; omega

/-! ## Concrete Non-Vacuity Witness for `LCS-Σ` -/

/-- Shared concrete `LCS-Σ` instance with distinct nontrivial `leftC` and `rightC` tables. -/
private def alphaTwoWitnessInst : LCSAlphaInstance where
  v := [0, 1, 1, 0]
  w := [0, 1, 0, 1, 0]
  sigma := 2
  leftC := [⟨0, 1⟩, ⟨1, 2⟩]
  rightC := [⟨1, 2⟩, ⟨0, 1⟩]
  hmn := by decide
  hsigma := by decide
  hv_alpha := by decide
  hw_alpha := by decide
  hleft_len := rfl
  hright_len := rfl
  hleft_valid := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩
  hright_valid := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- Non-vacuity witness for `LCS-Σ` (`lcsAlphaProgram`) on a concrete `|v| = 4`, `|w| = 5`,
`σ = 2` instance with distinct nontrivial `leftC` and `rightC` tables and exact optimal length `3`.
-/
public theorem lcsAlpha_nonvacuity_witness :
    ∃ I : LCSAlphaInstance, I.sigma = 2 ∧ I.v.length = 4 ∧ I.w.length = 5 ∧
      lcsAlphaLength I.v I.w I.leftFn I.rightFn = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcsAlphaProgram (.init I.encode) 3 t ∧
          t ≤ 600 * (I.v.length * I.w.length) * I.sigma *
            min (Nat.log 2 (I.v.length * I.w.length) + 1) I.sigma := by
  let I := alphaTwoWitnessInst
  have hl0 : I.leftFn 0 = ⟨0, 1⟩ := by simp [I, alphaTwoWitnessInst, LCSAlphaInstance.leftFn_eq]
  have hl1 : I.leftFn 1 = ⟨1, 2⟩ := by simp [I, alphaTwoWitnessInst, LCSAlphaInstance.leftFn_eq]
  have hr0 : I.rightFn 0 = ⟨1, 2⟩ := by simp [I, alphaTwoWitnessInst, LCSAlphaInstance.rightFn_eq]
  have hr1 : I.rightFn 1 = ⟨0, 1⟩ := by simp [I, alphaTwoWitnessInst, LCSAlphaInstance.rightFn_eq]
  let embV : Fin 3 ↪o Fin 4 :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ match i.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩)
      (by decide)
  let embW : Fin 3 ↪o Fin 5 :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ match i.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨4, by decide⟩)
      (by decide)
  have hlcs : lcsAlphaLength I.v I.w I.leftFn I.rightFn = 3 := by
    apply lcsAlphaLength_eq_of_isGreatest
    refine ⟨⟨[0, 1, 0], rfl, ⟨embV, by decide, ?_⟩, ⟨embW, by decide, ?_⟩⟩, ?_⟩
    · intro i hi
      have hi2 : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
      rcases hi2 with rfl | rfl
      · change (I.leftFn 0).Contains 0 ∧ (I.rightFn 1).Contains 0
        rw [hl0, hr1]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
      · change (I.leftFn 1).Contains 1 ∧ (I.rightFn 0).Contains 1
        rw [hl1, hr0]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · intro i hi
      have hi2 : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
      rcases hi2 with rfl | rfl
      · change (I.leftFn 0).Contains 0 ∧ (I.rightFn 1).Contains 0
        rw [hl0, hr1]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
      · change (I.leftFn 1).Contains 2 ∧ (I.rightFn 0).Contains 2
        rw [hl1, hr0]; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · rintro k ⟨s, rfl, hsv, -⟩
      have hle : s.length ≤ 4 := by
        have := hsv.length_le
        simpa [I, alphaTwoWitnessInst] using this
      by_contra hgt
      exact alphaWitness_no_len4 (rightFn := I.rightFn) hr0 (show s.length = 4 by omega) hsv
  obtain ⟨w, hw, hif⟩ := LCSAlphaInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsAlphaProgram I w hw hif
  refine ⟨I, rfl, rfl, rfl, hlcs, w, hw, t, hlcs ▸ ht, ?_⟩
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
