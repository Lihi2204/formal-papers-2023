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
public import Papers.arxiv_2304_05270.LCSSyncPhaseA
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Multi-Class 2D Max-Deque Phase B & Full Synchronized DP Word-RAM Engine

Completes the shared `O(h * m * n + h * m + 1)` standard-basis Word-RAM engine (`syncDPCode`)
for synchronized and partition-synchronized gap constraints (`main.tex:404-407`), pairing Phase A
(`LCSSyncPhaseA.lean`) with Phase B cell writes and the outer row/column loops.

## Main definitions

* `syncPhaseBCode`: Phase B match check, answer update, matrix write, and scratch clear.
* `syncDPCode`: full 30-register `h`-class 2D max-deque Word-RAM DP engine.

## Main results

* `exec_syncPhaseB`: exact execution certificate for Phase B at cell `(i, j)`.
* `exec_syncDP`: exact correctness and `O(h * m * n + h * m + 1)` amortized time certificate.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM


/-- Write `M_r[i, j] ← maxArr[r]` (when matched) or `0` (when mismatched) and clear `maxArr[r]`. -/
private def syncWriteRowCode (isMatch : Bool) : Code .standard 30 :=
  .seq (ram[
      dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
      dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1;
      dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
      dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
      dqS0 ← *dqExtra0; dqExtra1 ← #0 ])
    (.loop (.lt dqExtra1 dqS0)
      (if isMatch then
        ram[
          dqIdxBase ← dqS2 + dqExtra1; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
          dqValBase ← dqBase + dqKey; *dqValBase ← dqVal;
          dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]
      else
        ram[
          dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
          dqValBase ← dqBase + dqKey; *dqValBase ← dqZero;
          dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]))

/-- Phase B at cell `(i, j)`: check `v[i] = w[j]`, update `dqAns`, store `M_r[i, j]`, and reset
`candBest` and `maxArr[0..h-1]` to `0`. -/
public def syncPhaseBCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
      dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ])
    (.branch (.eq dqS0 dqS1)
      (.seq (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          dqVal ← *dqS0; *dqS0 ← dqZero ])
        (.seq (.branch (.lt dqVal dqOne) (ram[ dqVal ← #1 ]) (ram[ dqS2 ← dqZero ]))
          (.seq (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS2 ← dqZero ]))
            (.seq (.branch (.lt dqOne dqM)
                (.seq (ram[
                    dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqKey ← *dqS1;
                    dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
                    dqS2 ← *dqS1 ])
                  (.branch (.lt dqS2 dqOne) (ram[ *dqS1 ← dqOne ]) (ram[ dqS2 ← dqZero ])))
                (ram[ dqS2 ← dqZero ]))
              (syncWriteRowCode true)))))
      (.seq (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          *dqS0 ← dqZero ])
        (syncWriteRowCode false)))

/-- Helper: execution of `syncWriteRowCode isMatch` (`≤ 9 * h + 15` instructions). -/
private theorem exec_syncWriteRow {tblBase m n h i j w : ℕ} (isMatch : Bool)
    {Mval : ℕ → ℕ} {x : Data 30}
    (hh1 : 1 ≤ h) (hi : i < m) (hj : j < n) (hC : DeqConstEnv x) (hN : x.regs dqN = n)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j) (hT : x.regs dqExtra0 = tblBase)
    (hh : x.mem tblBase = h) (hblk : x.mem (tblBase + 1) = deq2DSize m n)
    (hdeqs : x.mem (tblBase + 2) = syncDeqsBase tblBase m h)
    (hmaxB : x.mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h)
    (hmaxVal : ∀ r < h, x.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = Mval r)
    (hFitVal : ∀ r < h, Fits w (Mval r))
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w (syncWriteRowCode isMatch) x y (9 * h + 15) ∧
      (∀ r < h, y.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0 ∧
        y.mem (syncBlkBase tblBase m n h r + i * n + j) = if isMatch then Mval r else 0) ∧
      (∀ a, (∀ r < h, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r ∧
          a ≠ syncBlkBase tblBase m n h r + i * n + j) → y.mem a = x.mem a) ∧
      DeqConstEnv y ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → y.regs reg = x.regs reg) := by
  have hij_lt : i * n + j < m * n := matIdx_lt hi hj
  have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
  have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have hF0 : Fits w (i * n + j) :=
    hFit.of_le (by simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  have hF1 : Fits w (syncDeqsBase tblBase m h) :=
    hFit.of_le (by simp only [syncDeqsBase_eq, syncTotalSize_eq]; omega)
  have hF2 : Fits w (deq2DSize m n) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
  have hF3 : Fits w (syncRwBase tblBase m h + 1 + 3 * h) :=
    hFit.of_le (by simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
  have hF7 : Fits w (tblBase + 7) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
  have hpre_ex : ∃ s0, ExecWithin w (ram[
        dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
        dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1;
        dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
        dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
        dqS0 ← *dqExtra0; dqExtra1 ← #0 ]) x s0 11 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqKey = i * n + j ∧ s0.regs dqBase = syncBlkBase tblBase m n h 0 ∧
      s0.regs dqS2 = syncRwBase tblBase m h + 1 + 2 * h ∧ s0.regs dqHead = deq2DSize m n ∧
      s0.regs dqS0 = h ∧ s0.regs dqExtra1 = 0 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → s0.regs reg = x.regs reg) := by
    have h0 : ExecWithin w (ram[
        dqKey ← dqI * dqN; dqKey ← dqKey + dqJ;
        dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1;
        dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
        dqHead ← dqExtra0 + dqOne; dqHead ← *dqHead;
        dqS0 ← *dqExtra0; dqExtra1 ← #0 ]) x
        (((((((((((x.set dqKey (i * n)).set dqKey (i * n + j)).set dqS1 (tblBase + 2)).set
          dqBase (syncDeqsBase tblBase m h)).set dqS2 7).set dqS2 (tblBase + 7)).set dqS2
          (syncRwBase tblBase m h + 1 + 2 * h)).set dqHead (tblBase + 1)).set dqHead
          (deq2DSize m n)).set dqS0 h).set dqExtra1 0) 11 := by
      wram_exec [hI, hN, hJ, hT, hC.htwo, hdeqs, hmaxB, hC.hone, hblk, hh]
    refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl,
      by simp only [syncBlkBase_eq, Nat.zero_mul, Nat.add_zero]; rfl, rfl, rfl, rfl,
      rfl, fun reg hreg hB hE ↦ ?_⟩
    have hne : reg ≠ dqKey ∧ reg ≠ dqS1 ∧ reg ≠ dqS2 ∧ reg ≠ dqHead ∧ reg ≠ dqS0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
    simp only [Data.set, Function.update_of_ne hE, Function.update_of_ne hne.2.2.2.2,
      Function.update_of_ne hne.2.2.2.1, Function.update_of_ne hne.2.2.1,
      Function.update_of_ne hB, Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0Key, hs0B, hs0S2, hs0Hd, hs0S0, hs0E, hs0Hi⟩ := hpre_ex
  let Inv : Data 30 → Prop := fun s ↦
    let k := s.regs dqExtra1
    k ≤ h ∧ s.regs dqKey = i * n + j ∧ s.regs dqBase = syncBlkBase tblBase m n h k ∧
    s.regs dqS2 = syncRwBase tblBase m h + 1 + 2 * h ∧ s.regs dqHead = deq2DSize m n ∧
    s.regs dqS0 = h ∧
    (∀ r < k, s.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0 ∧
      s.mem (syncBlkBase tblBase m n h r + i * n + j) = if isMatch then Mval r else 0) ∧
    (∀ a, (∀ r < k, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r ∧
        a ≠ syncBlkBase tblBase m n h r + i * n + j) → s.mem a = x.mem a) ∧
    DeqConstEnv s ∧
    (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → s.regs reg = x.regs reg)
  let Φ : Data 30 → ℕ := fun s ↦ (h - s.regs dqExtra1) * 9
  have hInv0 : Inv s0 := ⟨by omega, hs0Key, by rw [hs0E]; exact hs0B, hs0S2, hs0Hd, hs0S0,
    fun _ hk ↦ by omega, fun a _ ↦ by rw [hs0mem], hs0C, hs0Hi⟩
  obtain ⟨s1, hs1, hInv1, hstop⟩ := ExecWithin.loop_potential (w := w)
    (cond := .lt dqExtra1 dqS0)
    (body := if isMatch then
      ram[
        dqIdxBase ← dqS2 + dqExtra1; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
        dqValBase ← dqBase + dqKey; *dqValBase ← dqVal;
        dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]
    else
      ram[
        dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
        dqValBase ← dqBase + dqKey; *dqValBase ← dqZero;
        dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) Inv Φ
    (fun s hI hc ↦ by
      rcases hI with ⟨hkle, hsKey, hsB, hsS2, hsHd, hsS0, hdone, hpres, hsC, hsHi⟩
      set r := s.regs dqExtra1 with hr_eq
      have hrlth : r < h := by rw [Cond.holds_lt, hsS0, ← hr_eq] at hc; exact hc
      have hblk_end := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hrlth
      rw [syncRw_end_eq] at hblk_end
      have hFnext : Fits w (syncBlkBase tblBase m n h r + deq2DSize m n) :=
        hFit.of_le (by omega)
      have hFcell : Fits w (syncBlkBase tblBase m n h r + (i * n + j)) :=
        hFit.of_le (by simp only [deq2DSize_eq] at hblk_end; omega)
      have hFmaxr : Fits w (syncRwBase tblBase m h + 1 + 2 * h + r) := hF3.of_le (by omega)
      have hFr1 : Fits w (r + 1) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
      have hnext : syncBlkBase tblBase m n h r + deq2DSize m n =
          syncBlkBase tblBase m n h (r + 1) := by
            simp only [syncBlkBase_eq]; rw [Nat.succ_mul]; omega
      have hmax_s : s.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = Mval r := by
        rw [hpres _ fun r0 hr0 ↦ ⟨by omega, by
          simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega⟩]
        exact hmaxVal r hrlth
      have hcell_ne_max : syncBlkBase tblBase m n h r + (i * n + j) ≠
          syncRwBase tblBase m h + 1 + 2 * h + r := by
        simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega
      have hstep : ∃ sn, ExecWithin w
            (if isMatch then
              ram[
                dqIdxBase ← dqS2 + dqExtra1; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
                dqValBase ← dqBase + dqKey; *dqValBase ← dqVal;
                dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]
            else
              ram[
                dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
                dqValBase ← dqBase + dqKey; *dqValBase ← dqZero;
                dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) s sn 7 ∧
          sn.mem = Function.update
            (Function.update s.mem (syncRwBase tblBase m h + 1 + 2 * h + r) 0)
            (syncBlkBase tblBase m n h r + (i * n + j)) (if isMatch then Mval r else 0) ∧
          sn.regs dqKey = i * n + j ∧ sn.regs dqBase = syncBlkBase tblBase m n h (r + 1) ∧
          sn.regs dqS2 = syncRwBase tblBase m h + 1 + 2 * h ∧ sn.regs dqHead = deq2DSize m n ∧
          sn.regs dqS0 = h ∧ sn.regs dqExtra1 = r + 1 ∧ DeqConstEnv sn ∧
          (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 →
            sn.regs reg = x.regs reg) := by
        cases isMatch
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : ExecWithin w (ram[
              dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
              dqValBase ← dqBase + dqKey; *dqValBase ← dqZero;
              dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) s
              ((((((s.set dqIdxBase (syncRwBase tblBase m h + 1 + 2 * h + r)).write
                (syncRwBase tblBase m h + 1 + 2 * h + r) 0).set dqValBase
                (syncBlkBase tblBase m n h r + (i * n + j))).write
                (syncBlkBase tblBase m n h r + (i * n + j)) 0).set dqBase
                (syncBlkBase tblBase m n h r + deq2DSize m n)).set dqExtra1 (r + 1)) 6 := by
            wram_exec [hsS2, ← hr_eq, hsC.hzero, hsB, hsKey, hsHd, hsC.hone]
          refine ⟨_, h0.mono (by omega), rfl, hsKey, hnext, hsS2, hsHd, hsS0, rfl,
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, fun reg hreg hB hE ↦ ?_⟩
          have hne : reg ≠ dqIdxBase ∧ reg ≠ dqValBase :=
            ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
          simp only [Data.set, Data.write, Function.update_of_ne hE, Function.update_of_ne hB,
            Function.update_of_ne hne.2, Function.update_of_ne hne.1]
          exact hsHi reg hreg hB hE
        · simp only [↓reduceIte]
          have hFv : Fits w (Mval r) := hFitVal r hrlth
          have h0 : ExecWithin w (ram[
              dqIdxBase ← dqS2 + dqExtra1; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
              dqValBase ← dqBase + dqKey; *dqValBase ← dqVal;
              dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) s
              (((((((s.set dqIdxBase (syncRwBase tblBase m h + 1 + 2 * h + r)).set dqVal
                (Mval r)).write (syncRwBase tblBase m h + 1 + 2 * h + r) 0).set dqValBase
                (syncBlkBase tblBase m n h r + (i * n + j))).write
                (syncBlkBase tblBase m n h r + (i * n + j)) (Mval r)).set dqBase
                (syncBlkBase tblBase m n h r + deq2DSize m n)).set dqExtra1 (r + 1)) 7 := by
            wram_exec [hsS2, ← hr_eq, hmax_s, hsC.hzero, hsB, hsKey, hsHd, hsC.hone]
          refine ⟨_, h0, rfl, hsKey, hnext, hsS2, hsHd, hsS0, rfl,
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, fun reg hreg hB hE ↦ ?_⟩
          have hne : reg ≠ dqIdxBase ∧ reg ≠ dqValBase ∧ reg ≠ dqVal := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
          simp only [Data.set, Data.write, Function.update_of_ne hE, Function.update_of_ne hB,
            Function.update_of_ne hne.2.1, Function.update_of_ne hne.2.2,
            Function.update_of_ne hne.1]
          exact hsHi reg hreg hB hE
      obtain ⟨sn, hsn, hsnmem, hsnKey, hsnB, hsnS2, hsnHd, hsnS0, hsnE, hsnC, hsnHi⟩ := hstep
      refine ⟨sn, 7, hsn, ⟨by rw [hsnE]; omega, hsnKey, by rw [hsnE]; exact hsnB, hsnS2, hsnHd,
        hsnS0,
        fun r0 hr0 ↦ by
          rw [hsnE] at hr0; rw [hsnmem]
          by_cases hrr0 : r0 = r
          · subst hrr0
            have ha_eq : syncBlkBase tblBase m n h r + i * n + j =
                syncBlkBase tblBase m n h r + (i * n + j) := by omega
            exact ⟨by rw [Function.update_of_ne hcell_ne_max.symm, Function.update_self],
              by rw [ha_eq, Function.update_self]⟩
          · have hne1 : syncRwBase tblBase m h + 1 + 2 * h + r0 ≠
                syncBlkBase tblBase m n h r + (i * n + j) := by
              simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega
            have hne2 : syncBlkBase tblBase m n h r0 + i * n + j ≠
                syncBlkBase tblBase m n h r + (i * n + j) := fun heq ↦
              syncBlk_disj (tblBase := tblBase) (m := m) (n := n) (h := h)
                (a := syncBlkBase tblBase m n h r0 + i * n + j) hrr0
                (by omega) (by simp only [deq2DSize_eq]; omega)
                (by rw [heq]; omega) (by rw [heq]; simp only [deq2DSize_eq]; omega)
            have hne3 : syncBlkBase tblBase m n h r0 + i * n + j ≠
                syncRwBase tblBase m h + 1 + 2 * h + r := by
              simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega
            rw [Function.update_of_ne hne1, Function.update_of_ne (by omega),
              Function.update_of_ne hne2, Function.update_of_ne hne3]
            exact hdone r0 (by omega),
        fun a ha ↦ by
          rw [hsnE] at ha
          have har := ha r (by omega)
          have hne_c : a ≠ syncBlkBase tblBase m n h r + (i * n + j) := by
            have : syncBlkBase tblBase m n h r + (i * n + j) =
                syncBlkBase tblBase m n h r + i * n + j := by omega
            rw [this]; exact har.2
          rw [hsnmem, Function.update_of_ne hne_c, Function.update_of_ne har.1]
          exact hpres a fun r0 hr0 ↦ ha r0 (by omega),
        hsnC, hsnHi⟩, by
          dsimp only [Φ]; rw [hsnE, ← hr_eq]
          have : h - r = (h - (r + 1)) + 1 := by omega
          omega⟩) hInv0
  rcases hInv1 with ⟨hkle1, _, _, _, _, hS0_1, hdone1, hpres1, hs1C, hs1Hi⟩
  have hkeq : s1.regs dqExtra1 = h := by rw [Cond.holds_lt, hS0_1] at hstop; omega
  rw [hkeq] at hdone1 hpres1
  exact ⟨s1, (hs0.seq hs1).mono (by dsimp only [Φ]; rw [hs0E]; omega), hdone1, hpres1, hs1C, hs1Hi⟩

/-- Full execution certificate for `syncPhaseBCode` at cell `(i, j)`. -/
public theorem exec_syncPhaseB {tblBase vBase wBase m n h i j ans w : ℕ}
    {v wStr : List ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ} {x : Data 30}
    (hh1 : 1 ≤ h) (hvlen : v.length = m) (hwlen : wStr.length = n) (hi : i < m) (hj : j < n)
    (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j) (hAns : x.regs dqAns = ans)
    (hV : x.regs dqVBase = vBase) (hW : x.regs dqWBase = wBase) (hT : x.regs dqExtra0 = tblBase)
    (hRO : SyncReadOnlyInv tblBase vBase wBase m n h v wStr rep lbl x.mem)
    (hCand : x.mem (syncRwBase tblBase m h) =
      (Finset.range h).sup (fun r' ↦
        let q := syncWinMax v wStr h rep lbl r' i j
        if 0 < q then q + 1 else 0))
    (hMax : ∀ r < h, x.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
      (Finset.range h).sup (fun r' ↦
        let q := syncWinMax v wStr h rep lbl r' i j
        if 0 < q ∧ q + 1 < m ∧ lbl q = r then q + 1 else 0))
    (hMat : ∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i j x.mem)
    (hCols : ∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i (j + 1) x.mem)
    (hRows : ∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
      (syncDP v wStr h rep lbl r) i (j + 1)
      (x.mem (syncRwBase tblBase m h + 1 + r)) (x.mem (syncRwBase tblBase m h + 1 + h + r)) x.mem)
    (hFv : Fits w (v[i]'(hvlen ▸ hi))) (hFw : Fits w (wStr[j]'(hwlen ▸ hj)))
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncPhaseBCode x y (9 * h + 48) ∧
      y.regs dqAns = max ans (syncCellBest v wStr h rep lbl i j) ∧
      y.mem (syncRwBase tblBase m h) = 0 ∧
      (∀ r < h, y.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0) ∧
      (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i (j + 1) y.mem) ∧
      (∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i (j + 1) y.mem) ∧
      (∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
        (syncDP v wStr h rep lbl r) i (j + 1)
        (y.mem (syncRwBase tblBase m h + 1 + r)) (y.mem (syncRwBase tblBase m h + 1 + h + r))
        y.mem) ∧
      syncColPot tblBase m n h y.mem = syncColPot tblBase m n h x.mem ∧
      syncRowPot tblBase m h y.mem = syncRowPot tblBase m h x.mem ∧
      Modifies (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqAns → reg ≠ dqBase → reg ≠ dqExtra1 →
        y.regs reg = x.regs reg) := by
  have hi' : i < v.length := hvlen ▸ hi
  have hj' : j < wStr.length := hwlen ▸ hj
  have hFvi : Fits w (vBase + i) := hFit.of_le (by
    have := hRO.hv_lt; simp only [syncRwBase_eq, syncTotalSize_eq] at *; omega)
  have hFwj : Fits w (wBase + j) := hFit.of_le (by
    have := hRO.hw_lt; simp only [syncRwBase_eq, syncTotalSize_eq] at *; omega)
  have hld_ex : ∃ s0, ExecWithin w (ram[
        dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x s0 4 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqS0 = v[i]'hi' ∧ s0.regs dqS1 = wStr[j]'hj' ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → s0.regs reg = x.regs reg) := by
    have h0 : ExecWithin w (ram[
        dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x
        ((((x.set dqS0 (vBase + i)).set dqS0 (v[i]'hi')).set dqS1 (wBase + j)).set dqS1
          (wStr[j]'hj')) 4 := by
      wram_exec [hV, hI, hRO.hv i hi', hW, hJ, hRO.hw j hj']
    refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, fun reg hreg ↦ ?_⟩
    have hne : reg ≠ dqS0 ∧ reg ≠ dqS1 :=
      ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
    simp only [Data.set, Function.update_of_ne hne.2, Function.update_of_ne hne.1]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0S0, hs0S1, hs0Hi⟩ := hld_ex
  have hvw_iff : v[i]? = wStr[j]? ↔ v[i]'hi' = wStr[j]'hj' := by
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.some.injEq]
  have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
  have hcand_le : x.mem (syncRwBase tblBase m h) ≤ m + 1 := by
    rw [hCand]; refine Finset.sup_le fun r' _ ↦ ?_
    dsimp only; split_ifs with hp
    · have : syncWinMax v wStr h rep lbl r' i j ≤ m := by
        simp only [syncWinMax_eq, rectWindowMax_eq]
        refine Finset.sup_le fun j' _ ↦ Finset.sup_le fun i' _ ↦ ?_
        by_cases hp' : 0 < syncDP v wStr h rep lbl r' i' j'
        · have := syncDP_lt_length hp'; omega
        · omega
      omega
    · omega
  have hpres_aux : ∀ (y : Data 30),
      (∀ a, a ≠ syncRwBase tblBase m h →
        (∀ r < h, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r ∧
          a ≠ syncBlkBase tblBase m n h r + i * n + j) → y.mem a = x.mem a) →
      (∀ r < h, y.mem (syncBlkBase tblBase m n h r + i * n + j) = syncDP v wStr h rep lbl r i j) →
      (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i (j + 1) y.mem) ∧
      (∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i (j + 1) y.mem) ∧
      (∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
        (syncDP v wStr h rep lbl r) i (j + 1)
        (y.mem (syncRwBase tblBase m h + 1 + r)) (y.mem (syncRwBase tblBase m h + 1 + h + r))
        y.mem) ∧
      syncColPot tblBase m n h y.mem = syncColPot tblBase m n h x.mem ∧
      syncRowPot tblBase m h y.mem = syncRowPot tblBase m h x.mem ∧
      Modifies (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint x.mem y.mem := by
    intro y hkeep hcell
    have hne_cell : ∀ r0 < h, ∀ r1 < h, ∀ a,
        syncBlkBase tblBase m n h r0 + m * n ≤ a →
        a < syncBlkBase tblBase m n h r0 + deq2DSize m n →
        a ≠ syncBlkBase tblBase m n h r1 + i * n + j := fun r0 _ r1 _ a ha1 ha2 heq ↦ by
      have hij_lt : i * n + j < m * n := matIdx_lt hi hj
      by_cases hrr : r0 = r1
      · subst hrr; omega
      · exact syncBlk_disj hrr (by omega) ha2 (by rw [heq]; omega)
          (by rw [heq]; simp only [deq2DSize_eq]; omega)
    have hht_eq : ∀ r0 < h,
        y.mem (syncRwBase tblBase m h + 1 + r0) = x.mem (syncRwBase tblBase m h + 1 + r0) ∧
        y.mem (syncRwBase tblBase m h + 1 + h + r0) = x.mem (syncRwBase tblBase m h + 1 + h + r0) :=
      fun r0 hr0 ↦
        ⟨hkeep _ (by omega) fun r1 _ ↦ ⟨by omega,
          by simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega⟩,
         hkeep _ (by omega) fun r1 _ ↦ ⟨by omega,
           by simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega⟩⟩
    refine ⟨fun r hr i' hi' j' hj' hlt ↦ ?_,
      fun r hr ↦ (hCols r hr).of_mem_eq (by omega) hi (by omega) fun a ha1 ha2 ↦
        hkeep a (by
            simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega)
          fun r1 hr1 ↦ ⟨by
              simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega,
            hne_cell r hr r1 hr1 a ha1 (by simp only [deq2DSize_eq]; omega)⟩,
      fun r hr ↦ by
        obtain ⟨h1, h2⟩ := hht_eq r hr; rw [h1, h2]
        exact (hRows r hr).of_mem_eq (by omega) (by omega) fun a ha1 ha2 ↦
          hkeep a (by
              simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega)
            fun r1 hr1 ↦ ⟨by
                simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1
                simp only [syncRwBase_eq]; omega,
              hne_cell r hr r1 hr1 a (by omega) (by simp only [deq2DSize_eq]; omega)⟩,
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_range] at hr
        exact colDeqPot_of_mem_eq fun a ha1 ha2 ↦
          hkeep a (by
              simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega)
            fun r1 hr1 ↦ ⟨by
                simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1
                simp only [syncRwBase_eq]; omega,
              hne_cell r hr r1 hr1 a (by omega) (by simp only [deq2DSize_eq]; omega)⟩,
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_range] at hr
        obtain ⟨h1, h2⟩ := hht_eq r hr; rw [h1, h2],
      fun a ha ↦ hkeep a (fun h' ↦ ha (by
          rw [h']; simp only [Block.mem_footprint, Block.Owns]; simp only [syncRwSize_eq]; omega))
        fun r hr ↦ ⟨fun h' ↦ ha (by
            rw [h']; simp only [Block.mem_footprint, Block.Owns]; simp only [syncRwSize_eq]; omega),
          fun h' ↦ ha (by
            have hbe := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hr
            have hij_lt : i * n + j < m * n := matIdx_lt hi hj
            rw [h']; simp only [Block.mem_footprint, Block.Owns]
            simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq,
              deq2DSize_eq] at hbe ⊢; omega)⟩⟩
    · by_cases heq : i' = i ∧ j' = j
      · rcases heq with ⟨rfl, rfl⟩; exact hcell r hr
      · have hprev : i' < i ∨ (i' = i ∧ j' < j) := by omega
        rw [hkeep _ (by
            simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega) fun r1 hr1 ↦
          ⟨by simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega, by
            intro h'
            have hij1 : i' * n + j' < m * n := matIdx_lt hi' hj'
            have hij2 : i * n + j < m * n := matIdx_lt hi hj
            by_cases hrr : r = r1
            · subst hrr
              obtain ⟨rfl, rfl⟩ := matIdx_inj hj' hj h'
              exact heq ⟨rfl, rfl⟩
            · exact syncBlk_disj (tblBase := tblBase) (m := m) (n := n) (h := h)
                (a := syncBlkBase tblBase m n h r + i' * n + j') hrr
                (by omega) (by simp only [deq2DSize_eq]; omega)
                (by rw [h']; omega) (by rw [h']; simp only [deq2DSize_eq]; omega)⟩]
        exact hMat r hr i' hi' j' hj' hprev
  by_cases hvw : v[i]'hi' = wStr[j]'hj'
  · have hceq : (Cond.eq dqS0 dqS1).Holds s0 := by rw [Cond.holds_eq, hs0S0, hs0S1]; exact hvw
    set cVal := x.mem (syncRwBase tblBase m h)
    have hFcVal : Fits w cVal := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
    have hF5 : Fits w (tblBase + 5) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFrw1 : Fits w (syncRwBase tblBase m h + 1) :=
      hFit.of_le (by simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
    have hs1_ex : ∃ s1, ExecWithin w (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          dqVal ← *dqS0; *dqS0 ← dqZero ]) s0 s1 6 ∧
        s1.mem = Function.update x.mem (syncRwBase tblBase m h) 0 ∧
        DeqConstEnv s1 ∧ s1.regs dqVal = cVal ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → s1.regs reg = x.regs reg) := by
      have h0 : ExecWithin w (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          dqVal ← *dqS0; *dqS0 ← dqZero ]) s0
          ((((((s0.set dqS0 5).set dqS0 (tblBase + 5)).set dqS0 (syncRwBase tblBase m h + 1)).set
            dqS0 (syncRwBase tblBase m h)).set dqVal cVal).write (syncRwBase tblBase m h) 0) 6 := by
        wram_exec [show s0.regs dqExtra0 = tblBase from (hs0Hi _ (by decide)).trans hT,
          show s0.mem (tblBase + 5) = syncRwBase tblBase m h + 1 from hs0mem ▸ hRO.hrHeadBase,
          hs0C.hone, show s0.mem (syncRwBase tblBase m h) = cVal from hs0mem ▸ rfl, hs0C.hzero]
      refine ⟨_, h0, by change Function.update s0.mem _ 0 = _; rw [hs0mem],
        ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, rfl, fun reg hreg ↦ ?_⟩
      have hne : reg ≠ dqS0 ∧ reg ≠ dqVal :=
        ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
      simp only [Data.set, Data.write, Function.update_of_ne hne.2, Function.update_of_ne hne.1]
      exact hs0Hi reg hreg
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1Val, hs1Hi⟩ := hs1_ex
    set cellVal := max 1 cVal
    have hcellVal_eq : cellVal = syncCellBest v wStr h rep lbl i j := by
      rw [syncCellBest_eq, ite_eq_left ⟨hi', hj', hvw_iff.mpr hvw⟩, ← hCand]
    have hs2_ex : ∃ s2, ExecWithin (B := .standard) w
          (.branch (.lt dqVal dqOne) (ram[ dqVal ← #1 ]) (ram[ dqS2 ← dqZero ])) s1 s2 3 ∧
        s2.mem = s1.mem ∧ DeqConstEnv s2 ∧ s2.regs dqVal = cellVal ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → s2.regs reg = x.regs reg) := by
      by_cases hlt : cVal < 1
      · have hc : (Cond.lt dqVal dqOne).Holds s1 := by
          rw [Cond.holds_lt, hs1Val, hs1C.hone]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ dqVal ← #1 ]) s1 (s1.set dqVal 1) 1 := by
          wram_exec
        refine ⟨s1.set dqVal 1, (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
          ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, by dsimp only [cellVal]; change 1 = _; omega,
          fun reg hreg ↦ by
            have hne : reg ≠ dqVal := fun h' ↦ by subst h'; simp at hreg
            simp [Data.set, hne, hs1Hi reg hreg]⟩
      · have hc : ¬(Cond.lt dqVal dqOne).Holds s1 := by
          rw [Cond.holds_lt, hs1Val, hs1C.hone]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) s1 (s1.set dqS2 0) 1 := by
          wram_exec [hs1C.hzero]
        refine ⟨s1.set dqS2 0, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
          ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
          by dsimp only [cellVal]; change s1.regs dqVal = _; rw [hs1Val]; omega,
          fun reg hreg ↦ by
            have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
            simp [Data.set, hne, hs1Hi reg hreg]⟩
    obtain ⟨s2, hs2, hs2mem, hs2C, hs2Val, hs2Hi⟩ := hs2_ex
    have hs3_ex : ∃ s3, ExecWithin (B := .standard) w
          (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS2 ← dqZero ])) s2 s3 3 ∧
        s3.mem = s1.mem ∧ DeqConstEnv s3 ∧ s3.regs dqAns = max ans cellVal ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqAns → s3.regs reg = x.regs reg) := by
      by_cases hlt : ans < cellVal
      · have hc : (Cond.lt dqAns dqVal).Holds s2 := by
          rw [Cond.holds_lt, hs2Hi dqAns (by decide), hAns, hs2Val]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ dqAns ← dqVal ]) s2
            (s2.set dqAns cellVal) 1 := by wram_exec [hs2Val]
        refine ⟨s2.set dqAns cellVal, (ExecWithin.branch_pos hc hst).mono (by omega), hs2mem,
          ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, by change cellVal = _; omega,
          fun reg hreg hne ↦ by simp [Data.set, hne, hs2Hi reg hreg]⟩
      · have hc : ¬(Cond.lt dqAns dqVal).Holds s2 := by
          rw [Cond.holds_lt, hs2Hi dqAns (by decide), hAns, hs2Val]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) s2 (s2.set dqS2 0) 1 := by
          wram_exec [hs2C.hzero]
        refine ⟨s2.set dqS2 0, (ExecWithin.branch_neg hc hst).mono (by omega), hs2mem,
          ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩,
          by change s2.regs dqAns = _; rw [hs2Hi dqAns (by decide), hAns]; omega,
          fun reg hreg _ ↦ by
            have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
            simp [Data.set, hne, hs2Hi reg hreg]⟩
    obtain ⟨s3, hs3, hs3mem, hs3C, hs3Ans, hs3Hi⟩ := hs3_ex
    have hs4_ex : ∃ s4, ExecWithin (B := .standard) w
          (.branch (.lt dqOne dqM)
            (.seq (ram[
                dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqKey ← *dqS1;
                dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
                dqS2 ← *dqS1 ])
              (.branch (.lt dqS2 dqOne) (ram[ *dqS1 ← dqOne ]) (ram[ dqS2 ← dqZero ])))
            (ram[ dqS2 ← dqZero ])) s3 s4 13 ∧
        (∀ r < h, s4.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
          syncDP v wStr h rep lbl r i j) ∧
        (∀ a, (∀ r < h, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r) → s4.mem a = s1.mem a) ∧
        DeqConstEnv s4 ∧ s4.regs dqAns = max ans cellVal ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqAns → s4.regs reg = x.regs reg) := by
      by_cases hm1 : 1 < m
      · have hcm : (Cond.lt dqOne dqM).Holds s3 := by
          rw [Cond.holds_lt, hs3C.hone, hs3Hi dqM (by decide) (by decide), hM]; exact hm1
        obtain ⟨hlbl0, hdest0⟩ := hRO.hlbl 0 (by omega)
        set d0 := lbl 0
        set oldM := x.mem (syncRwBase tblBase m h + 1 + 2 * h + d0)
        have hs3lbl : s3.mem (tblBase + 8) = d0 := by
          rw [hs3mem, hs1mem,
            Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]; exact hlbl0
        have hs3mb : s3.mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h := by
          rw [hs3mem, hs1mem, Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]
          exact hRO.hmaxBase
        have hs3old : s3.mem (syncRwBase tblBase m h + 1 + 2 * h + d0) = oldM := by
          rw [hs3mem, hs1mem, Function.update_of_ne (by omega)]
        have hFold : Fits w oldM := hFit.of_le (by
          have : oldM ≤ m := by
            dsimp only [oldM]; rw [hMax d0 hdest0]; refine Finset.sup_le fun _ _ ↦ ?_
            dsimp only; split_ifs <;> omega
          simp only [syncTotalSize_eq]; omega)
        have hFmb : Fits w (syncRwBase tblBase m h + 1 + 2 * h + d0) :=
          hFit.of_le (by simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
        have hF8 : Fits w (tblBase + 8) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
        have hld_d0 : ∃ sa, ExecWithin w (ram[
              dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqKey ← *dqS1;
              dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
              dqS2 ← *dqS1 ]) s3 sa 8 ∧
            sa.mem = s1.mem ∧ DeqConstEnv sa ∧
            sa.regs dqS1 = syncRwBase tblBase m h + 1 + 2 * h + d0 ∧ sa.regs dqS2 = oldM ∧
            sa.regs dqAns = max ans cellVal ∧
            (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqAns → sa.regs reg = x.regs reg) := by
          have h0 : ExecWithin w (ram[
              dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqKey ← *dqS1;
              dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
              dqS2 ← *dqS1 ]) s3
              ((((((((s3.set dqS1 8).set dqS1 (tblBase + 8)).set dqKey d0).set dqS1 7).set dqS1
                (tblBase + 7)).set dqS1 (syncRwBase tblBase m h + 1 + 2 * h)).set dqS1
                (syncRwBase tblBase m h + 1 + 2 * h + d0)).set dqS2 oldM) 8 := by
            wram_exec [show s3.regs dqExtra0 = tblBase from (hs3Hi _ (by decide) (by decide)).trans
              hT, hs3lbl, hs3mb, hs3old]
          refine ⟨_, h0, hs3mem, ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩, rfl, rfl, hs3Ans,
            fun reg hreg hA ↦ ?_⟩
          have hne : reg ≠ dqS1 ∧ reg ≠ dqS2 ∧ reg ≠ dqKey := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
          simp only [Data.set, Function.update_of_ne hne.2.1, Function.update_of_ne hne.1,
            Function.update_of_ne hne.2.2]
          exact hs3Hi reg hreg hA
        obtain ⟨sa, hsa, hsamem, hsaC, hsaS1, hsaS2, hsaAns, hsaHi⟩ := hld_d0
        have hbr0 : ∃ s4, ExecWithin (B := .standard) w
              (.branch (.lt dqS2 dqOne) (ram[ *dqS1 ← dqOne ]) (ram[ dqS2 ← dqZero ])) sa s4 3 ∧
            s4.mem = Function.update s1.mem (syncRwBase tblBase m h + 1 + 2 * h + d0) (max oldM 1) ∧
            DeqConstEnv s4 ∧ s4.regs dqAns = max ans cellVal ∧
            (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqAns → s4.regs reg = x.regs reg) := by
          by_cases hlt : oldM < 1
          · have hc : (Cond.lt dqS2 dqOne).Holds sa := by
              rw [Cond.holds_lt, hsaS2, hsaC.hone]; exact hlt
            have hst : ExecWithin (B := .standard) w (ram[ *dqS1 ← dqOne ]) sa
                (sa.write (syncRwBase tblBase m h + 1 + 2 * h + d0) 1) 1 := by
              wram_exec [hsaS1, hsaC.hone]
            refine ⟨_, (ExecWithin.branch_pos hc hst).mono (by omega), ?_,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, hsaAns, hsaHi⟩
            change Function.update sa.mem _ 1 = _
            rw [hsamem, max_eq_right (by omega)]
          · have hc : ¬(Cond.lt dqS2 dqOne).Holds sa := by
              rw [Cond.holds_lt, hsaS2, hsaC.hone]; exact hlt
            have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) sa
                (sa.set dqS2 0) 1 := by wram_exec [hsaC.hzero]
            refine ⟨_, (ExecWithin.branch_neg hc hst).mono (by omega), ?_,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, hsaAns, fun reg hreg hA ↦ by
                have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
                simp [Data.set, hne, hsaHi reg hreg hA]⟩
            change sa.mem = _
            rw [hsamem, max_eq_left (by omega)]
            have : s1.mem (syncRwBase tblBase m h + 1 + 2 * h + d0) = oldM := by
              rw [hs1mem, Function.update_of_ne (by omega)]
            rw [← this]; exact (Function.update_eq_self _ _).symm
        obtain ⟨s4, hs4, hs4mem, hs4C, hs4Ans, hs4Hi⟩ := hbr0
        refine ⟨s4, (ExecWithin.branch_pos hcm (hsa.seq hs4)).mono (by omega),
          fun r hr ↦ by
            rw [hs4mem, syncDP_eq, ite_eq_left ⟨hi', hj', hvw_iff.mpr hvw, hr⟩]
            by_cases hrd : r = d0
            · subst hrd
              rw [Function.update_self, ite_eq_left ⟨hvlen ▸ hm1, rfl⟩, max_comm]
              dsimp only [oldM]; rw [hMax d0 hr, hvlen]
            · rw [Function.update_of_ne (by omega), hs1mem, Function.update_of_ne (by omega),
                ite_eq_right (fun h' ↦ hrd h'.2.symm), Nat.zero_max, hMax r hr, hvlen],
          fun a ha ↦ by rw [hs4mem, Function.update_of_ne (ha d0 hdest0)],
          hs4C, hs4Ans, hs4Hi⟩
      · have hcm : ¬(Cond.lt dqOne dqM).Holds s3 := by
          rw [Cond.holds_lt, hs3C.hone, hs3Hi dqM (by decide) (by decide), hM]; exact hm1
        have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) s3 (s3.set dqS2 0) 1 := by
          wram_exec [hs3C.hzero]
        refine ⟨s3.set dqS2 0, (ExecWithin.branch_neg hcm hst).mono (by omega),
          fun r hr ↦ by
            change s3.mem _ = _
            rw [hs3mem, hs1mem, Function.update_of_ne (by omega), syncDP_eq,
              ite_eq_left ⟨hi', hj', hvw_iff.mpr hvw, hr⟩,
              ite_eq_right (fun h' ↦ hm1 (hvlen ▸ h'.1)), Nat.zero_max, hMax r hr, hvlen],
          fun a _ ↦ hs3mem ▸ rfl, ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩, hs3Ans,
          fun reg hreg hA ↦ by
            have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
            simp [Data.set, hne, hs3Hi reg hreg hA]⟩
    obtain ⟨s4, hs4, hs4max, hs4pres, hs4C, hs4Ans, hs4Hi⟩ := hs4_ex
    have hs4_hdr : ∀ k < 8, s4.mem (tblBase + k) = x.mem (tblBase + k) := fun k hk ↦ by
      rw [hs4pres _ (fun r _ ↦ by simp only [syncRwBase_eq]; omega), hs1mem,
        Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]
    obtain ⟨y, hy, hydone, hypres, hyC, hyHi⟩ := exec_syncWriteRow (tblBase := tblBase) (m := m)
      (n := n) (h := h) (i := i) (j := j) true (Mval := fun r ↦ syncDP v wStr h rep lbl r i j)
      hh1 hi hj hs4C ((hs4Hi _ (by decide) (by decide)).trans hN)
      ((hs4Hi _ (by decide) (by decide)).trans hI) ((hs4Hi _ (by decide) (by decide)).trans hJ)
      ((hs4Hi _ (by decide) (by decide)).trans hT)
      (by rw [show tblBase = tblBase + 0 by omega, hs4_hdr 0 (by omega)]; exact hRO.hh)
      (by rw [hs4_hdr 1 (by omega)]; exact hRO.hblk)
      (by rw [hs4_hdr 2 (by omega)]; exact hRO.hdeqs)
      (by rw [hs4_hdr 7 (by omega)]; exact hRO.hmaxBase) hs4max
      (fun r _ ↦ hFit.of_le (by
        by_cases hp : 0 < syncDP v wStr h rep lbl r i j
        · have := syncDP_lt_length hp; simp only [syncTotalSize_eq]; omega
        · omega)) hFit
    have hkeep : ∀ a, a ≠ syncRwBase tblBase m h →
        (∀ r < h, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r ∧
          a ≠ syncBlkBase tblBase m n h r + i * n + j) → y.mem a = x.mem a := fun a ha0 har ↦ by
      rw [hypres a har, hs4pres a (fun r hr ↦ (har r hr).1), hs1mem, Function.update_of_ne ha0]
    obtain ⟨hM', hC', hR', hCP', hRP', hMod'⟩ := hpres_aux y hkeep fun r hr ↦ by
      simpa using (hydone r hr).2
    refine ⟨y,
      (hs0.seq (ExecWithin.branch_pos hceq (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy)))))).mono
        (by omega),
      by rw [hyHi dqAns (by decide) (by decide) (by decide), hs4Ans, hcellVal_eq],
      by
        rw [hypres _ (fun r _ ↦ ⟨by omega, by
            simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega⟩),
          hs4pres _ (fun r _ ↦ by omega), hs1mem, Function.update_self],
      fun r hr ↦ (hydone r hr).1, hM', hC', hR', hCP', hRP', hMod', hyC,
      fun reg hreg hA hB hE ↦ (hyHi reg hreg hB hE).trans (hs4Hi reg hreg hA)⟩
  · have hceq : ¬(Cond.eq dqS0 dqS1).Holds s0 := by rw [Cond.holds_eq, hs0S0, hs0S1]; exact hvw
    have hF5 : Fits w (tblBase + 5) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFrw1 : Fits w (syncRwBase tblBase m h + 1) :=
      hFit.of_le (by simp only [syncRwBase_eq, syncTotalSize_eq]; omega)
    have hs1_ex : ∃ s1, ExecWithin w (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          *dqS0 ← dqZero ]) s0 s1 5 ∧
        s1.mem = Function.update x.mem (syncRwBase tblBase m h) 0 ∧
        DeqConstEnv s1 ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → s1.regs reg = x.regs reg) := by
      have h0 : ExecWithin w (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 - dqOne;
          *dqS0 ← dqZero ]) s0
          (((((s0.set dqS0 5).set dqS0 (tblBase + 5)).set dqS0 (syncRwBase tblBase m h + 1)).set
            dqS0 (syncRwBase tblBase m h)).write (syncRwBase tblBase m h) 0) 5 := by
        wram_exec [show s0.regs dqExtra0 = tblBase from (hs0Hi _ (by decide)).trans hT,
          show s0.mem (tblBase + 5) = syncRwBase tblBase m h + 1 from hs0mem ▸ hRO.hrHeadBase,
          hs0C.hone, hs0C.hzero]
      refine ⟨_, h0, by change Function.update s0.mem _ 0 = _; rw [hs0mem],
        ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, fun reg hreg ↦ ?_⟩
      have hne : reg ≠ dqS0 := fun h' ↦ by subst h'; simp at hreg
      simp only [Data.set, Data.write, Function.update_of_ne hne]
      exact hs0Hi reg hreg
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1Hi⟩ := hs1_ex
    obtain ⟨y, hy, hydone, hypres, hyC, hyHi⟩ := exec_syncWriteRow (tblBase := tblBase) (m := m)
      (n := n) (h := h) (i := i) (j := j) false
      (Mval := fun r ↦ s1.mem (syncRwBase tblBase m h + 1 + 2 * h + r)) hh1 hi hj hs1C
      ((hs1Hi _ (by decide)).trans hN) ((hs1Hi _ (by decide)).trans hI)
      ((hs1Hi _ (by decide)).trans hJ) ((hs1Hi _ (by decide)).trans hT)
      (by rw [hs1mem, Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]; exact hRO.hh)
      (by rw [hs1mem, Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]; exact hRO.hblk)
      (by rw [hs1mem, Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]; exact hRO.hdeqs)
      (by rw [hs1mem,
        Function.update_of_ne (by simp only [syncRwBase_eq]; omega)]; exact hRO.hmaxBase)
      (fun _ _ ↦ rfl) (fun r hr ↦ hFit.of_le (by
        rw [hs1mem, Function.update_of_ne (by omega), hMax r hr]
        have : (Finset.range h).sup (fun r' ↦
            let q := syncWinMax v wStr h rep lbl r' i j
            if 0 < q ∧ q + 1 < m ∧ lbl q = r then q + 1 else 0) ≤ m :=
          Finset.sup_le fun _ _ ↦ by dsimp only; split_ifs <;> omega
        rw [syncTotalSize_eq]; omega)) hFit
    have hkeep : ∀ a, a ≠ syncRwBase tblBase m h →
        (∀ r < h, a ≠ syncRwBase tblBase m h + 1 + 2 * h + r ∧
          a ≠ syncBlkBase tblBase m n h r + i * n + j) → y.mem a = x.mem a := fun a ha0 har ↦ by
      rw [hypres a har, hs1mem, Function.update_of_ne ha0]
    have hcell0 : ∀ r < h, y.mem (syncBlkBase tblBase m n h r + i * n + j) =
        syncDP v wStr h rep lbl r i j := fun r hr ↦ by
      rw [(hydone r hr).2, syncDP_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (fun h' ↦ hvw (hvw_iff.mp h'.2.2.1))]
    obtain ⟨hM', hC', hR', hCP', hRP', hMod'⟩ := hpres_aux y hkeep hcell0
    have hbest0 : syncCellBest v wStr h rep lbl i j = 0 := by
      rw [syncCellBest_eq, ite_eq_right (fun h' ↦ hvw (hvw_iff.mp h'.2.2))]
    refine ⟨y,
      (hs0.seq (ExecWithin.branch_neg hceq (hs1.seq hy))).mono (by omega),
      by rw [hyHi dqAns (by decide) (by decide) (by decide), hs1Hi dqAns (by decide), hAns,
          hbest0, Nat.max_zero],
      by
        rw [hypres _ (fun r _ ↦ ⟨by omega, by
            simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega⟩),
          hs1mem, Function.update_self],
      fun r hr ↦ (hydone r hr).1, hM', hC', hR', hCP', hRP', hMod', hyC,
      fun reg hreg _ hB hE ↦ (hyHi reg hreg hB hE).trans (hs1Hi reg hreg)⟩

/-! ## Full Synchronized `h`-Class 2D Max-Deque Engine (`O(h * m * n + h * m + 1)`) -/

/-- Shared 30-register Word-RAM DP engine over all `(i, j) ∈ [0, m) × [0, n)` for `h` classes. -/
public def syncDPCode : Code .standard 30 :=
  .seq (ram[ dqI ← #0; dqAns ← #0 ])
    (.loop (.lt dqI dqM)
      (.seq syncResetRowDeqsCode
        (.seq (ram[ dqJ ← #0 ])
          (.seq (.loop (.lt dqJ dqN)
              (.seq syncPhaseACode (.seq syncPhaseBCode (ram[ dqJ ← dqJ + dqOne ]))))
            (ram[ dqI ← dqI + dqOne ])))))

/-- Full amortized execution certificate for `syncDPCode`: runs in at most
`m * (n * (260 * h + 60) + 7 * h + 20) + 4` standard-basis Word-RAM instructions and leaves
`dqAns = matMaxPrefix (syncCellBest v wStr h rep lbl) n (m * n)`. -/
public theorem exec_syncDP {tblBase vBase wBase m n h w : ℕ}
    {v wStr : List ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ} {x : Data 30}
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hh1 : 1 ≤ h) (hvlen : v.length = m) (hwlen : wStr.length = n)
    (hvalid : ∀ r < h, (rep r).Valid n)
    (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hV : x.regs dqVBase = vBase) (hW : x.regs dqWBase = wBase) (hT : x.regs dqExtra0 = tblBase)
    (hRO : SyncReadOnlyInv tblBase vBase wBase m n h v wStr rep lbl x.mem)
    (hZero : ∀ k < syncRwSize m n h, x.mem (syncRwBase tblBase m h + k) = 0)
    (hFv : ∀ i (hi : i < v.length), Fits w (v[i]'hi))
    (hFw : ∀ j (hj : j < wStr.length), Fits w (wStr[j]'hj))
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncDPCode x y (m * (n * (260 * h + 60) + 7 * h + 20) + 4) ∧
      y.regs dqAns = matMaxPrefix (syncCellBest v wStr h rep lbl) n (m * n) ∧
      Modifies (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint x.mem y.mem := by
  let S_all := (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint
  have hpre : ExecWithin (B := .standard) w (ram[ dqI ← #0; dqAns ← #0 ]) x
      ((x.set dqI 0).set dqAns 0) 2 := by wram_exec
  let s0 := (x.set dqI 0).set dqAns 0
  have hCols0 : ∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) 0 0 x.mem ∧
      colDeqPot (syncBlkBase tblBase m n h r) m n x.mem = 0 := fun r hr ↦ by
    refine deq2DColsState_zero_init fun k hk ↦ ?_
    have hbe := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hr
    have haddr : syncBlkBase tblBase m n h r + k =
        syncRwBase tblBase m h + (1 + 3 * h + r * deq2DSize m n + k) := by
      simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega
    rw [haddr]
    exact hZero _ (by
      simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq] at hbe
      simp only [syncRwSize_eq] at hbe ⊢; omega)
  have hColPot0 : syncColPot tblBase m n h x.mem = 0 :=
    Finset.sum_eq_zero fun r hr ↦ (hCols0 r (Finset.mem_range.mp hr)).2
  let K_cell := 260 * h + 60
  let I_out : Data 30 → Prop := fun s ↦
    let i := s.regs dqI
    i ≤ m ∧ DeqConstEnv s ∧
    s.regs dqM = m ∧ s.regs dqN = n ∧ s.regs dqVBase = vBase ∧ s.regs dqWBase = wBase ∧
    s.regs dqExtra0 = tblBase ∧
    s.regs dqAns = matMaxPrefix (syncCellBest v wStr h rep lbl) n (i * n) ∧
    s.mem (syncRwBase tblBase m h) = 0 ∧
    (∀ r < h, s.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0) ∧
    (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i 0 s.mem) ∧
    (∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i 0 s.mem) ∧
    Modifies S_all x.mem s.mem
  let Φ_out : Data 30 → ℕ := fun s ↦
    (m - s.regs dqI) * (n * K_cell + 7 * h + 20) + 16 * syncColPot tblBase m n h s.mem
  have hI0 : I_out s0 := ⟨Nat.zero_le _, ⟨hC.hzero, hC.hone, hC.htwo⟩, hM, hN, hV, hW, hT,
    by change 0 = matMaxPrefix _ n (0 * n); simp [matMaxPrefix_zero],
    hZero 0 (by simp only [syncRwSize_eq]; omega),
    fun r hr ↦ by
      have ha : syncRwBase tblBase m h + 1 + 2 * h + r =
          syncRwBase tblBase m h + (1 + 2 * h + r) := by omega
      rw [ha]; exact hZero (1 + 2 * h + r) (by simp only [syncRwSize_eq]; omega),
    fun _ _ i' _ j' _ hlt ↦ by change i' < 0 ∨ (i' = 0 ∧ j' < 0) at hlt; omega,
    fun r hr ↦ (hCols0 r hr).1, fun _ _ ↦ rfl⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := w)
    (cond := .lt dqI dqM)
    (body := .seq syncResetRowDeqsCode
      (.seq (ram[ dqJ ← #0 ])
        (.seq (.loop (.lt dqJ dqN)
            (.seq syncPhaseACode (.seq syncPhaseBCode (ram[ dqJ ← dqJ + dqOne ]))))
          (ram[ dqI ← dqI + dqOne ])))) I_out Φ_out
    (fun s hI hc ↦ by
      rcases hI with ⟨hile, hsC, hsM, hsN, hsV, hsW, hsT, hsAns, hsCand, hsMax, hsMat, hsCols,
        hsMod⟩
      set i := s.regs dqI with hi_eq
      have hi : i < m := by rw [Cond.holds_lt, hsM, ← hi_eq] at hc; exact hc
      have hsRO := hRO.of_modifies hvlen hwlen hsMod
      obtain ⟨sa, hsa, hsaHT, hsaMod, hsaC, hsaHi⟩ := exec_syncResetRowDeqs hsC hsT hsRO.hh
        hsRO.hrHeadBase hsRO.hrTailBase hFit
      have hsaMod_all : Modifies S_all x.mem sa.mem :=
        modifies_trans hsMod (modifies_mono hsaMod (by omega) (by simp only [syncRwSize_eq]; omega))
      have hsa_other : ∀ a, a < syncRwBase tblBase m h + 1 ∨
          syncRwBase tblBase m h + 1 + 2 * h ≤ a → sa.mem a = s.mem a := fun a ha ↦
        hsaMod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
      have hsetJ : ExecWithin (B := .standard) w (ram[ dqJ ← #0 ]) sa (sa.set dqJ 0) 1 := by
        wram_exec
      let t0 := sa.set dqJ 0
      have ht0mem : t0.mem = sa.mem := rfl
      have hRowPot0 : syncRowPot tblBase m h t0.mem = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          obtain ⟨h1, h2⟩ := hsaHT r (Finset.mem_range.mp hr)
          rw [ht0mem, h1, h2]; rfl
      have hColPot_t0 : syncColPot tblBase m n h t0.mem = syncColPot tblBase m n h s.mem :=
        Finset.sum_congr rfl fun r hr ↦ colDeqPot_of_mem_eq fun a ha1 _ ↦
          hsa_other a (Or.inr (by
            simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega))
      let I_in : Data 30 → Prop := fun u ↦
        let j := u.regs dqJ
        j ≤ n ∧ u.regs dqI = i ∧ DeqConstEnv u ∧
        u.regs dqM = m ∧ u.regs dqN = n ∧ u.regs dqVBase = vBase ∧ u.regs dqWBase = wBase ∧
        u.regs dqExtra0 = tblBase ∧
        u.regs dqAns = matMaxPrefix (syncCellBest v wStr h rep lbl) n (i * n + j) ∧
        u.mem (syncRwBase tblBase m h) = 0 ∧
        (∀ r < h, u.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0) ∧
        (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i j u.mem) ∧
        (∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
          ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i j u.mem) ∧
        (∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
          ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
          (syncDP v wStr h rep lbl r) i j
          (u.mem (syncRwBase tblBase m h + 1 + r))
          (u.mem (syncRwBase tblBase m h + 1 + h + r)) u.mem) ∧
        Modifies S_all x.mem u.mem
      let Φ_in : Data 30 → ℕ := fun u ↦
        (n - u.regs dqJ) * K_cell + 16 * syncColPot tblBase m n h u.mem +
          16 * syncRowPot tblBase m h u.mem
      have hIin0 : I_in t0 := ⟨Nat.zero_le _, (hsaHi _ (by decide) (by decide)).trans hi_eq.symm,
        ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, (hsaHi _ (by decide) (by decide)).trans hsM,
        (hsaHi _ (by decide) (by decide)).trans hsN, (hsaHi _ (by decide) (by decide)).trans hsV,
        (hsaHi _ (by decide) (by decide)).trans hsW, (hsaHi _ (by decide) (by decide)).trans hsT,
        by
          change sa.regs dqAns = matMaxPrefix _ n (i * n + 0)
          rw [hsaHi _ (by decide) (by decide), hsAns, Nat.add_zero],
        by rw [ht0mem, hsa_other _ (Or.inl (by omega))]; exact hsCand,
        fun r hr ↦ by rw [ht0mem, hsa_other _ (Or.inr (by omega))]; exact hsMax r hr,
        fun r hr i' hi' j' hj' hlt ↦ by
          rw [ht0mem, hsa_other _ (Or.inr (by
            simp only [syncBlkBase_eq, syncDeqsBase_eq, syncRwBase_eq]; omega))]
          exact hsMat r hr i' hi' j' hj' hlt,
        fun r hr ↦ (hsCols r hr).of_mem_eq (by omega) hi (Nat.zero_le _) fun a ha1 _ ↦
          hsa_other a (Or.inr (by
            simp only [syncBlkBase_eq, syncDeqsBase_eq] at ha1; simp only [syncRwBase_eq]; omega)),
        fun r hr ↦ by
          obtain ⟨h1, h2⟩ := hsaHT r hr
          rw [ht0mem, h1, h2]; exact Deq2DRowState.empty,
        hsaMod_all⟩
      obtain ⟨t1, T_in, ht1, hIt1, hstop_in, hTin⟩ := ExecWithin.loop_potential_retain (w := w)
        (cond := .lt dqJ dqN)
        (body := .seq syncPhaseACode (.seq syncPhaseBCode (ram[ dqJ ← dqJ + dqOne ])))
        I_in Φ_in
        (fun u hu hcu ↦ by
          rcases hu with ⟨_, huI, huC, huM, huN, huV, huW, huT, huAns, huCand, huMax, huMat,
            huCols, huRows, huMod⟩
          set j := u.regs dqJ with hj_eq
          have hj : j < n := by rw [Cond.holds_lt, huN, ← hj_eq] at hcu; exact hcu
          have huRO := hRO.of_modifies hvlen hwlen huMod
          obtain ⟨u1, T_A, hu1, hpotA, hu1Cand, hu1Max, hu1Mat, hu1Cols, hu1Rows, hu1Mod, hu1C,
            hu1Hi⟩ := exec_syncPhaseA hvlen hwlen hi hj hvalid huC huM huN huI hj_eq.symm huT huRO
            huMat huCols huRows huCand huMax hFit
          have hu1Mod_all : Modifies S_all x.mem u1.mem := modifies_trans huMod hu1Mod
          have hu1RO := hRO.of_modifies hvlen hwlen hu1Mod_all
          have hu1Keep : ∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 →
              reg ≠ dqU2 → reg ≠ dqBase → reg ≠ dqRHead → reg ≠ dqRTail → reg ≠ dqExtra1 →
              u1.regs reg = u.regs reg := hu1Hi
          obtain ⟨u2, hu2, hu2Ans, hu2Cand, hu2Max, hu2Mat, hu2Cols, hu2Rows, hu2CP, hu2RP, hu2Mod,
            hu2C, hu2Hi⟩ := exec_syncPhaseB hh1 hvlen hwlen hi hj hu1C
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huM)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huN)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huI)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans hj_eq.symm)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huAns)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huV)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huW)
            ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)).trans huT)
            hu1RO hu1Cand hu1Max hu1Mat hu1Cols hu1Rows
            (hFv i (hvlen ▸ hi)) (hFw j (hwlen ▸ hj)) hFit
          have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
          have hFj1 : Fits w (j + 1) :=
            hFit.of_le (by simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
          have hu2J : u2.regs dqJ = j := (hu2Hi _ (by decide) (by decide) (by decide)
            (by decide)).trans ((hu1Keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj_eq.symm)
          have hincJ : ExecWithin (B := .standard) w (ram[ dqJ ← dqJ + dqOne ]) u2
              (u2.set dqJ (j + 1)) 1 := by wram_exec [hu2J, hu2C.hone]
          let u3 := u2.set dqJ (j + 1)
          have hu3Ans : u3.regs dqAns =
              matMaxPrefix (syncCellBest v wStr h rep lbl) n (i * n + (j + 1)) := by
            change u2.regs dqAns = _
            rw [hu2Ans, ← Nat.add_assoc, matMaxPrefix_succ _ hj]
          refine ⟨u3, T_A + (9 * h + 48) + 1, (hu1.seq (hu2.seq hincJ)).mono (by omega),
            ⟨by change j + 1 ≤ n; omega,
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huI),
             ⟨hu2C.hzero, hu2C.hone, hu2C.htwo⟩,
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huM),
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huN),
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huV),
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huW),
             (hu2Hi _ (by decide) (by decide) (by decide) (by decide)).trans
               ((hu1Keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide)).trans huT),
             hu3Ans, hu2Cand, hu2Max, hu2Mat, hu2Cols, hu2Rows, modifies_trans hu1Mod_all hu2Mod⟩,
            by
              dsimp only [Φ_in, K_cell]
              change _ + ((n - (j + 1)) * (260 * h + 60) + 16 * syncColPot tblBase m n h u2.mem +
                16 * syncRowPot tblBase m h u2.mem) ≤
                (n - j) * (260 * h + 60) + 16 * syncColPot tblBase m n h u.mem +
                  16 * syncRowPot tblBase m h u.mem
              rw [hu2CP, hu2RP]
              have hn_step : (n - j) * (260 * h + 60) =
                  (n - (j + 1)) * (260 * h + 60) + (260 * h + 60) := by
                have : n - j = (n - (j + 1)) + 1 := by omega
                rw [this]; ring
              omega⟩) hIin0
      rcases hIt1 with ⟨hjle1, ht1I, ht1C, ht1M, ht1N, ht1V, ht1W, ht1T, ht1Ans, ht1Cand, ht1Max,
        ht1Mat, ht1Cols, _, ht1Mod⟩
      have hj_eq1 : t1.regs dqJ = n := by rw [Cond.holds_lt, ht1N] at hstop_in; omega
      have hFi1 : Fits w (i + 1) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
      have hincI : ExecWithin (B := .standard) w (ram[ dqI ← dqI + dqOne ]) t1
          (t1.set dqI (i + 1)) 1 := by wram_exec [ht1I, ht1C.hone]
      let sn := t1.set dqI (i + 1)
      have hsnAns : sn.regs dqAns =
          matMaxPrefix (syncCellBest v wStr h rep lbl) n ((i + 1) * n) := by
        change t1.regs dqAns = _
        rw [ht1Ans, hj_eq1, Nat.succ_mul]
      refine ⟨sn, (7 * h + 11) + 1 + T_in + 1,
        (hsa.seq (hsetJ.seq (ht1.seq hincI))).mono (by omega),
        ⟨by change i + 1 ≤ m; omega, ⟨ht1C.hzero, ht1C.hone, ht1C.htwo⟩, ht1M, ht1N, ht1V, ht1W,
         ht1T, hsnAns, ht1Cand, ht1Max,
         fun r hr i' hi' j' hj' hlt ↦ by
           change i' < i + 1 ∨ (i' = i + 1 ∧ j' < 0) at hlt
           rw [hj_eq1] at ht1Mat
           exact ht1Mat r hr i' hi' j' hj' (by omega),
         fun r hr ↦ by rw [hj_eq1] at ht1Cols; exact (ht1Cols r hr).nextRow, ht1Mod⟩,
        by
          dsimp only [Φ_out, Φ_in] at hTin ⊢
          have ht0J : t0.regs dqJ = 0 := rfl
          rw [ht0J, Nat.sub_zero, hColPot_t0, hRowPot0] at hTin
          have hm_step : (m - i) * (n * K_cell + 7 * h + 20) =
              (m - (i + 1)) * (n * K_cell + 7 * h + 20) + (n * K_cell + 7 * h + 20) := by
            have : m - i = (m - (i + 1)) + 1 := by omega
            rw [this]; ring
          change (7 * h + 11) + 1 + T_in + 1 + 2 +
            ((m - (i + 1)) * (n * K_cell + 7 * h + 20) + 16 * syncColPot tblBase m n h t1.mem) ≤
            (m - i) * (n * K_cell + 7 * h + 20) + 16 * syncColPot tblBase m n h s.mem
          omega⟩) hI0
  rcases hIy with ⟨_, _, hyM, _, _, _, _, hyAns, _, _, _, _, hyMod⟩
  have hyI : y.regs dqI = m := by rw [Cond.holds_lt, hyM] at hstop; omega
  have hΦ0 : Φ_out s0 = m * (n * (260 * h + 60) + 7 * h + 20) := by
    dsimp only [Φ_out, K_cell]
    change (m - 0) * _ + 16 * syncColPot tblBase m n h x.mem = _
    rw [Nat.sub_zero, hColPot0]; ring
  rw [hΦ0] at hy
  exact ⟨y, (hpre.seq hy).mono (by omega), by rw [hyAns, hyI], hyMod⟩

end Papers.arxiv_2304_05270
