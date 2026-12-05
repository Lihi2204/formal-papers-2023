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
public import Papers.arxiv_2304_05270.LCSSyncModel
public import Papers.arxiv_2304_05270.MaxDeque2DKernels
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Synchronized Multi-Class 2D Max-Deque Layout & Phase A Engine

Implements the shared `O(h * m * n + h * m + 1)` standard-basis Word-RAM engine (`syncDPCode`)
for synchronized and partition-synchronized gap constraints (`main.tex:404-407`), maintaining `h`
parallel `deq2DSize m n` sliding-window max-deque blocks from `MaxDeque2DKernels.lean`.

## Main definitions

* `syncRwBase`, `syncDeqsBase`, `syncTotalSize`: contiguous memory layout at `tblBase`.
* `SyncHeaderInv`, `SyncReadOnlyInv`, `SyncClassState`: read-only header and mutable `h`-class
  invariants.
* `syncResetRowDeqsCode`, `syncPhaseACode`: row-reset and Phase A query/update subroutines.

## Main results

* `exec_syncResetRowDeqs`, `exec_syncPhaseA`: amortized execution certificates for Phase A.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Contiguous Memory Layout & Invariants -/

/-- Start of the single contiguous mutable work region (`candBest`, `rHead`, `rTail`, `maxArr`,
and the `h` deque blocks) relative to `tblBase`. -/
@[expose] public def syncRwBase (tblBase m h : ℕ) : ℕ := tblBase + 8 + m + 2 * h

/-- Start of the `h` contiguous `deq2DSize m n` blocks relative to `tblBase`. -/
@[expose] public def syncDeqsBase (tblBase m h : ℕ) : ℕ := tblBase + 9 + m + 5 * h

/-- Total size of the mutable work region `[syncRwBase, syncRwBase + syncRwSize)`. -/
@[expose] public def syncRwSize (m n h : ℕ) : ℕ := 1 + 3 * h + h * deq2DSize m n

/-- Total footprint from `tblBase` to end of all `h` deque blocks. -/
@[expose] public def syncTotalSize (m n h : ℕ) : ℕ :=
  9 + m + 5 * h + h * deq2DSize m n

/-- Helper: address of class `r`'s 2D max-deque block. -/
@[expose] public def syncBlkBase (tblBase m n h r : ℕ) : ℕ :=
  syncDeqsBase tblBase m h + r * deq2DSize m n

/-- Formula for `syncRwBase`. -/
public theorem syncRwBase_eq (tblBase m h : ℕ) :
    syncRwBase tblBase m h = tblBase + 8 + m + 2 * h := rfl

/-- Formula for `syncDeqsBase`. -/
public theorem syncDeqsBase_eq (tblBase m h : ℕ) :
    syncDeqsBase tblBase m h = tblBase + 9 + m + 5 * h := rfl

/-- Formula for `syncRwSize`. -/
public theorem syncRwSize_eq (m n h : ℕ) :
    syncRwSize m n h = 1 + 3 * h + h * deq2DSize m n := rfl

/-- Formula for `syncTotalSize`. -/
public theorem syncTotalSize_eq (m n h : ℕ) :
    syncTotalSize m n h = 9 + m + 5 * h + h * deq2DSize m n := rfl

/-- Formula for `syncBlkBase`. -/
public theorem syncBlkBase_eq (tblBase m n h r : ℕ) :
    syncBlkBase tblBase m n h r = syncDeqsBase tblBase m h + r * deq2DSize m n := rfl

/-- Read-only header and lookup tables at `tblBase` for `syncDPCode`. -/
public structure SyncReadOnlyInv (tblBase vBase wBase m n h : ℕ)
    (v w : List ℕ) (rep : ℕ → GapConstraint) (lbl : ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header slot `0`: number of classes `h`. -/
  hh : mem tblBase = h
  /-- Header slot `1`: block stride `deq2DSize m n`. -/
  hblk : mem (tblBase + 1) = deq2DSize m n
  /-- Header slot `2`: base address of the `h` deque blocks. -/
  hdeqs : mem (tblBase + 2) = syncDeqsBase tblBase m h
  /-- Header slot `3`: base address of `repL[0..h-1]`. -/
  hrepLBase : mem (tblBase + 3) = tblBase + 8 + m
  /-- Header slot `4`: base address of `repU[0..h-1]`. -/
  hrepUBase : mem (tblBase + 4) = tblBase + 8 + m + h
  /-- Header slot `5`: base address of `rHead[0..h-1]` (`= syncRwBase + 1`). -/
  hrHeadBase : mem (tblBase + 5) = syncRwBase tblBase m h + 1
  /-- Header slot `6`: base address of `rTail[0..h-1]`. -/
  hrTailBase : mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h
  /-- Header slot `7`: base address of `maxArr[0..h-1]`. -/
  hmaxBase : mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h
  /-- `lbl[k]` for `k + 1 < m` stored at `tblBase + 8 + k`. -/
  hlbl : ∀ k, k + 1 < m → mem (tblBase + 8 + k) = lbl k ∧ lbl k < h
  /-- `repL[r] = (rep r).lower + 1` for `r < h`. -/
  hrepL : ∀ r < h, mem (tblBase + 8 + m + r) = (rep r).lower + 1
  /-- `repU[r] = (rep r).upper + 1` for `r < h`. -/
  hrepU : ∀ r < h, mem (tblBase + 8 + m + h + r) = (rep r).upper + 1
  /-- Input string `v` lies strictly below `syncRwBase` at `vBase`. -/
  hv : ∀ i (hi : i < v.length), mem (vBase + i) = v[i]
  /-- Input string `w` lies strictly below `syncRwBase` at `wBase`. -/
  hw : ∀ j (hj : j < w.length), mem (wBase + j) = w[j]
  /-- Disjointness of `v` and `w` from the mutable region `≥ syncRwBase`. -/
  hv_lt : vBase + m ≤ syncRwBase tblBase m h
  /-- Disjointness of `w` from the mutable region `≥ syncRwBase`. -/
  hw_lt : wBase + n ≤ syncRwBase tblBase m h

/-- `SyncReadOnlyInv` is preserved whenever memory agrees below `syncRwBase`. -/
public theorem SyncReadOnlyInv.of_modifies {tblBase vBase wBase m n h : ℕ}
    {v w : List ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hvlen : v.length = m) (hwlen : w.length = n)
    (hRO : SyncReadOnlyInv tblBase vBase wBase m n h v w rep lbl mem₁)
    (hMod : Modifies (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint mem₁ mem₂) :
    SyncReadOnlyInv tblBase vBase wBase m n h v w rep lbl mem₂ := by
  have heq : ∀ a < syncRwBase tblBase m h, mem₂ a = mem₁ a := fun a ha ↦
    hMod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
  have hrw : tblBase + 8 + m + 2 * h = syncRwBase tblBase m h := rfl
  refine ⟨by rw [heq _ (by omega)]; exact hRO.hh,
    by rw [heq _ (by omega)]; exact hRO.hblk,
    by rw [heq _ (by omega)]; exact hRO.hdeqs,
    by rw [heq _ (by omega)]; exact hRO.hrepLBase,
    by rw [heq _ (by omega)]; exact hRO.hrepUBase,
    by rw [heq _ (by omega)]; exact hRO.hrHeadBase,
    by rw [heq _ (by omega)]; exact hRO.hrTailBase,
    by rw [heq _ (by omega)]; exact hRO.hmaxBase,
    fun k hk ↦ by rw [heq _ (by omega)]; exact hRO.hlbl k hk,
    fun r hr ↦ by rw [heq _ (by omega)]; exact hRO.hrepL r hr,
    fun r hr ↦ by rw [heq _ (by omega)]; exact hRO.hrepU r hr,
    fun i hi ↦ by rw [heq _ (by have := hRO.hv_lt; omega)]; exact hRO.hv i hi,
    fun j hj ↦ by rw [heq _ (by have := hRO.hw_lt; omega)]; exact hRO.hw j hj,
    hRO.hv_lt, hRO.hw_lt⟩

/-- Prefix matrix invariant for class `r` before cell `(i, j)`. -/
@[expose] public def SyncMatPre (tblBase m n h : ℕ) (v w : List ℕ) (rep : ℕ → GapConstraint)
    (lbl : ℕ → ℕ) (r i j : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i' < m, ∀ j' < n, (i' < i ∨ (i' = i ∧ j' < j)) →
    mem (syncBlkBase tblBase m n h r + i' * n + j') = syncDP v w h rep lbl r i' j'

/-- Total amortized column-deque potential summed over all `h` classes. -/
@[expose] public def syncColPot (tblBase m n h : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range h, colDeqPot (syncBlkBase tblBase m n h r) m n mem

/-- Total row-deque potential summed over all `h` classes. -/
@[expose] public def syncRowPot (tblBase m h : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range h,
    (mem (syncRwBase tblBase m h + 1 + h + r) - mem (syncRwBase tblBase m h + 1 + r))

/-- Helper: disjointness of distinct class deque blocks `r₁ ≠ r₂`. -/
public theorem syncBlk_disj {tblBase m n h r₁ r₂ a : ℕ} (hne : r₁ ≠ r₂)
    (h1 : syncBlkBase tblBase m n h r₁ ≤ a) (h2 : a < syncBlkBase tblBase m n h r₁ + deq2DSize m n)
    (h3 : syncBlkBase tblBase m n h r₂ ≤ a)
    (h4 : a < syncBlkBase tblBase m n h r₂ + deq2DSize m n) : False := by
  unfold syncBlkBase at h1 h2 h3 h4
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (r₁ + 1) * deq2DSize m n ≤ r₂ * deq2DSize m n :=
      Nat.mul_le_mul_right _ hlt
    have hsucc : (r₁ + 1) * deq2DSize m n = r₁ * deq2DSize m n + deq2DSize m n := Nat.succ_mul _ _
    omega
  · have hstep : (r₂ + 1) * deq2DSize m n ≤ r₁ * deq2DSize m n :=
      Nat.mul_le_mul_right _ hgt
    have hsucc : (r₂ + 1) * deq2DSize m n = r₂ * deq2DSize m n + deq2DSize m n := Nat.succ_mul _ _
    omega

/-- Helper: `syncBlkBase ... r + deq2DSize m n ≤ syncRwBase + syncRwSize` when `r < h`. -/
public theorem syncBlk_end_le {tblBase m n h r : ℕ} (hr : r < h) :
    syncBlkBase tblBase m n h r + deq2DSize m n ≤ syncRwBase tblBase m h + syncRwSize m n h := by
  have h1 : (r + 1) * deq2DSize m n ≤ h * deq2DSize m n := Nat.mul_le_mul_right _ hr
  have h2 : (r + 1) * deq2DSize m n = r * deq2DSize m n + deq2DSize m n := Nat.succ_mul _ _
  unfold syncBlkBase syncDeqsBase syncRwBase syncRwSize
  omega

/-- Helper: `syncRwBase + syncRwSize = tblBase + syncTotalSize`. -/
public theorem syncRw_end_eq (tblBase m n h : ℕ) :
    syncRwBase tblBase m h + syncRwSize m n h = tblBase + syncTotalSize m n h := by
  unfold syncRwBase syncRwSize syncTotalSize; omega

/-! ## Subroutine 1: Reset Row Deques (`O(h)`) -/

/-- Zero `rHead[0..h-1]` and `rTail[0..h-1]` at the start of row `i`. -/
public def syncResetRowDeqsCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← *dqExtra0;
      dqS1 ← #5; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1;
      dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
      dqExtra1 ← #0 ])
    (.loop (.lt dqExtra1 dqS0)
      (ram[
        dqIdxBase ← dqS1 + dqExtra1; *dqIdxBase ← dqZero;
        dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
        dqExtra1 ← dqExtra1 + dqOne ]))

/-- Execution certificate for `syncResetRowDeqsCode` (`≤ 7 * h + 11` instructions). -/
public theorem exec_syncResetRowDeqs {tblBase m n h w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = tblBase)
    (hh : x.mem tblBase = h)
    (hRH : x.mem (tblBase + 5) = syncRwBase tblBase m h + 1)
    (hRT : x.mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncResetRowDeqsCode x y (7 * h + 11) ∧
      (∀ r < h, y.mem (syncRwBase tblBase m h + 1 + r) = 0 ∧
        y.mem (syncRwBase tblBase m h + 1 + h + r) = 0) ∧
      Modifies (Block.mk (syncRwBase tblBase m h + 1) (2 * h)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  have hF0 : Fits w (tblBase + 5) := hFit.of_le (by unfold syncTotalSize; omega)
  have hF1 : Fits w (tblBase + 6) := hFit.of_le (by unfold syncTotalSize; omega)
  have hF2 : Fits w (syncRwBase tblBase m h + 1 + 2 * h) :=
    hFit.of_le (by unfold syncRwBase syncTotalSize; omega)
  have hpre_ex : ∃ s0, ExecWithin w (ram[
        dqS0 ← *dqExtra0;
        dqS1 ← #5; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1;
        dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
        dqExtra1 ← #0 ]) x s0 8 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqS0 = h ∧ s0.regs dqS1 = syncRwBase tblBase m h + 1 ∧
      s0.regs dqS2 = syncRwBase tblBase m h + 1 + h ∧ s0.regs dqExtra1 = 0 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqExtra1 → s0.regs r = x.regs r) := by
    have h0 : ExecWithin w (ram[
        dqS0 ← *dqExtra0;
        dqS1 ← #5; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1;
        dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
        dqExtra1 ← #0 ]) x
        ((((((((x.set dqS0 h).set dqS1 5).set dqS1 (tblBase + 5)).set dqS1
          (syncRwBase tblBase m h + 1)).set dqS2 6).set dqS2 (tblBase + 6)).set dqS2
          (syncRwBase tblBase m h + 1 + h)).set dqExtra1 0) 8 := by
      wram_exec [hT, hh, hRH, hRT]
    refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, rfl, rfl, fun r hr hrE ↦ ?_⟩
    have hne : r ≠ dqS0 ∧ r ≠ dqS1 ∧ r ≠ dqS2 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp only [Data.set, Function.update_of_ne hrE, Function.update_of_ne hne.2.2,
      Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0S0, hs0S1, hs0S2, hs0E, hs0Hi⟩ := hpre_ex
  let S := (Block.mk (syncRwBase tblBase m h + 1) (2 * h)).footprint
  let Inv : Data 30 → Prop := fun s ↦
    let r := s.regs dqExtra1
    r ≤ h ∧ s.regs dqS0 = h ∧ s.regs dqS1 = syncRwBase tblBase m h + 1 ∧
    s.regs dqS2 = syncRwBase tblBase m h + 1 + h ∧
    (∀ k < r, s.mem (syncRwBase tblBase m h + 1 + k) = 0 ∧
      s.mem (syncRwBase tblBase m h + 1 + h + k) = 0) ∧
    Modifies S x.mem s.mem ∧ DeqConstEnv s ∧
    (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqExtra1 → s.regs reg = x.regs reg)
  let Φ : Data 30 → ℕ := fun s ↦ (h - s.regs dqExtra1) * 7
  have hInv0 : Inv s0 := ⟨by omega, hs0S0, hs0S1, hs0S2, fun _ hk ↦ by omega,
    by rw [hs0mem]; exact fun _ _ ↦ rfl, hs0C, hs0Hi⟩
  obtain ⟨s1, hs1, hInv1, hstop⟩ := ExecWithin.loop_potential (w := w)
    (cond := .lt dqExtra1 dqS0)
    (body := ram[
      dqIdxBase ← dqS1 + dqExtra1; *dqIdxBase ← dqZero;
      dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
      dqExtra1 ← dqExtra1 + dqOne ]) Inv Φ
    (fun s hI hc ↦ by
      rcases hI with ⟨hrle, hS0, hS1, hS2, hdone, hMod, hsC, hsHi⟩
      set r := s.regs dqExtra1 with hr_eq
      have hlt : r < h := by rw [Cond.holds_lt, hS0, ← hr_eq] at hc; exact hc
      have hFr1 : Fits w (syncRwBase tblBase m h + 1 + r) := hF2.of_le (by omega)
      have hFr2 : Fits w (syncRwBase tblBase m h + 1 + h + r) := hF2.of_le (by omega)
      have hFr3 : Fits w (r + 1) := hF2.of_le (by unfold syncRwBase; omega)
      have hstep : ExecWithin w (ram[
          dqIdxBase ← dqS1 + dqExtra1; *dqIdxBase ← dqZero;
          dqIdxBase ← dqS2 + dqExtra1; *dqIdxBase ← dqZero;
          dqExtra1 ← dqExtra1 + dqOne ]) s
          (((((s.set dqIdxBase (syncRwBase tblBase m h + 1 + r)).write
            (syncRwBase tblBase m h + 1 + r) 0).set dqIdxBase
            (syncRwBase tblBase m h + 1 + h + r)).write
            (syncRwBase tblBase m h + 1 + h + r) 0).set dqExtra1 (r + 1)) 5 := by
        wram_exec [hS1, ← hr_eq, hsC.hzero, hS2, hsC.hone]
      let sn := ((((s.set dqIdxBase (syncRwBase tblBase m h + 1 + r)).write
            (syncRwBase tblBase m h + 1 + r) 0).set dqIdxBase
            (syncRwBase tblBase m h + 1 + h + r)).write
            (syncRwBase tblBase m h + 1 + h + r) 0).set dqExtra1 (r + 1)
      have hsnmem : sn.mem = Function.update
          (Function.update s.mem (syncRwBase tblBase m h + 1 + r) 0)
          (syncRwBase tblBase m h + 1 + h + r) 0 := rfl
      refine ⟨sn, 5, hstep, ⟨by change r + 1 ≤ h; omega, hS0, hS1, hS2,
        fun k hk ↦ by
          change k < r + 1 at hk; rw [hsnmem]
          by_cases hkr : k = r
          · subst hkr
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone k (by omega),
        fun a ha ↦ by
          rw [hsnmem, Function.update_of_ne (fun h' ↦ ha (by
              rw [h']; simp only [S, Block.mem_footprint, Block.Owns]; omega)),
            Function.update_of_ne (fun h' ↦ ha (by
              rw [h']; simp only [S, Block.mem_footprint, Block.Owns]; omega))]
          exact hMod a ha,
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
        fun reg hreg hne ↦ by
          have hI' : reg ≠ dqIdxBase := fun h' ↦ by subst h'; simp at hreg
          change sn.regs reg = x.regs reg
          simp only [sn, Data.set, Data.write, Function.update_of_ne hne, Function.update_of_ne hI']
          exact hsHi reg hreg hne⟩,
        by
          dsimp only [Φ]
          change 5 + 2 + (h - (r + 1)) * 7 ≤ (h - r) * 7
          have : h - r = (h - (r + 1)) + 1 := by omega
          omega⟩) hInv0
  rcases hInv1 with ⟨hrle1, hS0_1, _, _, hdone1, hMod1, hs1C, hs1Hi⟩
  have hge : h ≤ s1.regs dqExtra1 := by rw [Cond.holds_lt, hS0_1] at hstop; omega
  have heq : s1.regs dqExtra1 = h := by omega
  refine ⟨s1, (hs0.seq hs1).mono (by dsimp only [Φ]; rw [hs0E]; omega),
    fun r hr ↦ hdone1 r (by omega), hMod1, hs1C, hs1Hi⟩

/-! ## Subroutine 2: Phase A (Query & Update All `h` Deques at `(i, j)`) -/

/-- Update `candBest` and `maxArr[lbl[q]]` given `dqRes = q`, `dqS0 = rHeadBase`. -/
private def syncPhaseAUpdateMaxCode : Code .standard 30 :=
  .branch (.lt dqZero dqRes)
    (.seq (ram[ dqVal ← dqRes + dqOne; dqS1 ← dqS0 - dqOne; dqS2 ← *dqS1 ])
      (.seq (.branch (.lt dqS2 dqVal) (ram[ *dqS1 ← dqVal ]) (ram[ dqS2 ← dqZero ]))
        (.branch (.lt dqVal dqM)
          (.seq (ram[
              dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqS1 ← dqS1 + dqRes; dqKey ← *dqS1;
              dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
              dqS2 ← *dqS1 ])
            (.branch (.lt dqS2 dqVal) (ram[ *dqS1 ← dqVal ]) (ram[ dqS2 ← dqZero ])))
          (ram[ dqS2 ← dqZero ]))))
    (ram[ dqS2 ← dqZero ])

/-- One step of Phase A for class `r = dqExtra1` at cell `(i, j)` (`dqBase = syncBlkBase ... r`). -/
public def syncPhaseAStepCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqL1 ← *dqS0; dqL2 ← dqL1;
      dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqU1 ← *dqS0; dqU2 ← dqU1 ])
    (.seq deq2DColStepCode
      (.seq (ram[
          dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
          dqRHead ← *dqS0;
          dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
          dqRTail ← *dqS0 ])
        (.seq deq2DRowStepCode
          (.seq (.seq (ram[
              dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
              dqS1 ← dqS0 + dqExtra1; *dqS1 ← dqRHead ])
            (ram[
              dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
              dqS2 ← dqS2 + dqExtra1; *dqS2 ← dqRTail ]))
            (.seq syncPhaseAUpdateMaxCode
              (ram[
                dqS0 ← dqExtra0 + dqOne; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
                dqExtra1 ← dqExtra1 + dqOne; dqS0 ← *dqExtra0 ]))))))

/-- Phase A loop over `r = 0 .. h - 1` at cell `(i, j)`. -/
public def syncPhaseACode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← *dqExtra0; dqExtra1 ← #0;
      dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1 ])
    (.loop (.lt dqExtra1 dqS0) syncPhaseAStepCode)

/-- Helper: opaque execution of loading `dqL1, dqU1, dqL2, dqU2` in Phase A. -/
private theorem exec_syncLoadLU {tblBase m n h r l u w : ℕ} {x : Data 30}
    (hr : r < h) (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = tblBase) (hR : x.regs dqExtra1 = r)
    (hLB : x.mem (tblBase + 3) = tblBase + 8 + m)
    (hUB : x.mem (tblBase + 4) = tblBase + 8 + m + h)
    (hl : x.mem (tblBase + 8 + m + r) = l) (hu : x.mem (tblBase + 8 + m + h + r) = u)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w (ram[
        dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
        dqL1 ← *dqS0; dqL2 ← dqL1;
        dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
        dqU1 ← *dqS0; dqU2 ← dqU1 ]) x y 12 ∧
      y.mem = x.mem ∧ DeqConstEnv y ∧
      y.regs dqL1 = l ∧ y.regs dqL2 = l ∧ y.regs dqU1 = u ∧ y.regs dqU2 = u ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 → reg ≠ dqU2 →
        y.regs reg = x.regs reg) := by
  have hF1 : Fits w (tblBase + 8 + m + h + r) := hFit.of_le (by unfold syncTotalSize; omega)
  have h0 : ExecWithin w (ram[
      dqS0 ← #3; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqL1 ← *dqS0; dqL2 ← dqL1;
      dqS0 ← #4; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqU1 ← *dqS0; dqU2 ← dqU1 ]) x
      ((((((((((((x.set dqS0 3).set dqS0 (tblBase + 3)).set dqS0 (tblBase + 8 + m)).set dqS0
        (tblBase + 8 + m + r)).set dqL1 l).set dqL2 l).set dqS0 4).set dqS0
        (tblBase + 4)).set dqS0 (tblBase + 8 + m + h)).set dqS0
        (tblBase + 8 + m + h + r)).set dqU1 u).set dqU2 u) 12 := by
    wram_exec [hT, hLB, hR, hl, hUB, hu]
  refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, rfl, rfl,
    fun reg hreg h1 h2 h3 h4 ↦ ?_⟩
  have hS0 : reg ≠ dqS0 := fun h' ↦ by subst h'; simp at hreg
  simp only [Data.set, Function.update_of_ne h4, Function.update_of_ne h2,
    Function.update_of_ne hS0, Function.update_of_ne h3, Function.update_of_ne h1]

/-- Helper: opaque load of `dqRHead` and `dqRTail` for class `r`. -/
private theorem exec_syncLoadHT {tblBase m n h r rH rT w : ℕ} {x : Data 30}
    (hr : r < h) (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = tblBase) (hR : x.regs dqExtra1 = r)
    (hRHB : x.mem (tblBase + 5) = syncRwBase tblBase m h + 1)
    (hRTB : x.mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h)
    (hH : x.mem (syncRwBase tblBase m h + 1 + r) = rH)
    (hTa : x.mem (syncRwBase tblBase m h + 1 + h + r) = rT)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w (ram[
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
        dqRHead ← *dqS0;
        dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
        dqRTail ← *dqS0 ]) x y 10 ∧
      y.mem = x.mem ∧ DeqConstEnv y ∧ y.regs dqRHead = rH ∧ y.regs dqRTail = rT ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqRHead → reg ≠ dqRTail → y.regs reg = x.regs reg) := by
  have hF1 : Fits w (syncRwBase tblBase m h + 1 + h + r) :=
    hFit.of_le (by unfold syncRwBase syncTotalSize; omega)
  have h0 : ExecWithin w (ram[
      dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqRHead ← *dqS0;
      dqS0 ← #6; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0; dqS0 ← dqS0 + dqExtra1;
      dqRTail ← *dqS0 ]) x
      ((((((((((x.set dqS0 5).set dqS0 (tblBase + 5)).set dqS0
        (syncRwBase tblBase m h + 1)).set dqS0
        (syncRwBase tblBase m h + 1 + r)).set dqRHead rH).set dqS0 6).set dqS0
        (tblBase + 6)).set dqS0 (syncRwBase tblBase m h + 1 + h)).set dqS0
        (syncRwBase tblBase m h + 1 + h + r)).set dqRTail rT) 10 := by
    wram_exec [hT, hRHB, hR, hH, hRTB, hTa]
  refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, fun reg hreg h1 h2 ↦ ?_⟩
  have hS0 : reg ≠ dqS0 := fun h' ↦ by subst h'; simp at hreg
  simp only [Data.set, Function.update_of_ne h2, Function.update_of_ne hS0,
    Function.update_of_ne h1]

/-- Helper: opaque save of `dqRHead` and `dqRTail` for class `r`, keeping `dqRes` and setting
`dqS0 = rHeadBase`. -/
private theorem exec_syncSaveHT {tblBase m n h r rH rT q w : ℕ} {x : Data 30}
    (hr : r < h) (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = tblBase) (hR : x.regs dqExtra1 = r)
    (hH : x.regs dqRHead = rH) (hTa : x.regs dqRTail = rT) (hRes : x.regs dqRes = q)
    (hRHB : x.mem (tblBase + 5) = syncRwBase tblBase m h + 1)
    (hRTB : x.mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w (.seq (ram[
        dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
        dqS1 ← dqS0 + dqExtra1; *dqS1 ← dqRHead ])
      (ram[
        dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
        dqS2 ← dqS2 + dqExtra1; *dqS2 ← dqRTail ])) x y 10 ∧
      y.mem = Function.update (Function.update x.mem (syncRwBase tblBase m h + 1 + r) rH)
        (syncRwBase tblBase m h + 1 + h + r) rT ∧
      DeqConstEnv y ∧ y.regs dqS0 = syncRwBase tblBase m h + 1 ∧ y.regs dqRes = q ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) := by
  have hF1 : Fits w (syncRwBase tblBase m h + 1 + h + r) :=
    hFit.of_le (by unfold syncRwBase syncTotalSize; omega)
  have hRTB' : Function.update x.mem (syncRwBase tblBase m h + 1 + r) rH (tblBase + 6) =
      syncRwBase tblBase m h + 1 + h := by
    rw [Function.update_of_ne (by unfold syncRwBase; omega)]; exact hRTB
  have h0a : ExecWithin (B := .standard) w (ram[
      dqS0 ← #5; dqS0 ← dqExtra0 + dqS0; dqS0 ← *dqS0;
      dqS1 ← dqS0 + dqExtra1; *dqS1 ← dqRHead ]) x
      (((((x.set dqS0 5).set dqS0 (tblBase + 5)).set dqS0
        (syncRwBase tblBase m h + 1)).set dqS1 (syncRwBase tblBase m h + 1 + r)).write
        (syncRwBase tblBase m h + 1 + r) rH) 5 := by
    wram_exec [hT, hRHB, hR, hH]
  let sa := ((((x.set dqS0 5).set dqS0 (tblBase + 5)).set dqS0
      (syncRwBase tblBase m h + 1)).set dqS1 (syncRwBase tblBase m h + 1 + r)).write
      (syncRwBase tblBase m h + 1 + r) rH
  have hsa_mem : sa.mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h := hRTB'
  have h0b : ExecWithin (B := .standard) w (ram[
      dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; dqS2 ← *dqS2;
      dqS2 ← dqS2 + dqExtra1; *dqS2 ← dqRTail ]) sa
      (((((sa.set dqS2 6).set dqS2 (tblBase + 6)).set dqS2
        (syncRwBase tblBase m h + 1 + h)).set dqS2 (syncRwBase tblBase m h + 1 + h + r)).write
        (syncRwBase tblBase m h + 1 + h + r) rT) 5 := by
    wram_exec [show sa.regs dqExtra0 = tblBase from hT, hsa_mem,
      show sa.regs dqExtra1 = r from hR, show sa.regs dqRTail = rT from hTa]
  refine ⟨_, (h0a.seq h0b).mono (by omega), rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, hRes,
    fun reg hreg ↦ ?_⟩
  have hne : reg ≠ dqS0 ∧ reg ≠ dqS1 ∧ reg ≠ dqS2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
  simp only [sa, Data.set, Data.write, Function.update_of_ne hne.2.2,
    Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]

/-- Helper: opaque execution of `syncPhaseAUpdateMaxCode` updating `candBest` and `maxArr`. -/
private theorem exec_syncPhaseAUpdateMax {tblBase m n h q w : ℕ} {lbl : ℕ → ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hT : x.regs dqExtra0 = tblBase)
    (hS0 : x.regs dqS0 = syncRwBase tblBase m h + 1) (hRes : x.regs dqRes = q)
    (hMaxB : x.mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h)
    (hlbl : ∀ k, k + 1 < m → x.mem (tblBase + 8 + k) = lbl k ∧ lbl k < h)
    (hq_le : q ≤ m) (_hcand_fit : Fits w (x.mem (syncRwBase tblBase m h)))
    (hmax_fit : ∀ r < h, Fits w (x.mem (syncRwBase tblBase m h + 1 + 2 * h + r)))
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncPhaseAUpdateMaxCode x y 24 ∧
      y.mem (syncRwBase tblBase m h) =
        max (x.mem (syncRwBase tblBase m h)) (if 0 < q then q + 1 else 0) ∧
      (∀ r < h, y.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
        max (x.mem (syncRwBase tblBase m h + 1 + 2 * h + r))
          (if 0 < q ∧ q + 1 < m ∧ lbl q = r then q + 1 else 0)) ∧
      Modifies ({syncRwBase tblBase m h} ∪
        (Block.mk (syncRwBase tblBase m h + 1 + 2 * h) h).footprint) x.mem y.mem ∧
      DeqConstEnv y ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) := by
  let S_upd := {syncRwBase tblBase m h} ∪
    (Block.mk (syncRwBase tblBase m h + 1 + 2 * h) h).footprint
  by_cases hq0 : 0 < q
  · have hc0 : (Cond.lt dqZero dqRes).Holds x := by rw [Cond.holds_lt, hC.hzero, hRes]; exact hq0
    have hFq1 : Fits w (q + 1) := hFit.of_le (by unfold syncTotalSize; omega)
    have hFrw : Fits w (syncRwBase tblBase m h + 1) :=
      hFit.of_le (by unfold syncRwBase syncTotalSize; omega)
    set oldC := x.mem (syncRwBase tblBase m h)
    have hpre_ex : ∃ s1, ExecWithin w (ram[
          dqVal ← dqRes + dqOne; dqS1 ← dqS0 - dqOne; dqS2 ← *dqS1 ]) x s1 3 ∧
        s1.mem = x.mem ∧ DeqConstEnv s1 ∧ s1.regs dqVal = q + 1 ∧
        s1.regs dqS1 = syncRwBase tblBase m h ∧ s1.regs dqS2 = oldC ∧ s1.regs dqRes = q ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → s1.regs reg = x.regs reg) := by
      have h0 : ExecWithin w (ram[
          dqVal ← dqRes + dqOne; dqS1 ← dqS0 - dqOne; dqS2 ← *dqS1 ]) x
          (((x.set dqVal (q + 1)).set dqS1 (syncRwBase tblBase m h)).set dqS2 oldC) 3 := by
        wram_exec [hRes, hC.hone, hS0]
      refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, rfl, hRes, fun reg hreg ↦ ?_⟩
      have hne : reg ≠ dqVal ∧ reg ≠ dqS1 ∧ reg ≠ dqS2 := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
      simp only [Data.set, Function.update_of_ne hne.2.2,
        Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]
    obtain ⟨s1, hs1, hs1mem, hs1C, hs1Val, hs1S1, hs1S2, hs1Res, hs1Hi⟩ := hpre_ex
    have hbr1 : ∃ s2, ExecWithin (B := .standard) w
          (.branch (.lt dqS2 dqVal) (ram[ *dqS1 ← dqVal ]) (ram[ dqS2 ← dqZero ])) s1 s2 3 ∧
        s2.mem = Function.update x.mem (syncRwBase tblBase m h) (max oldC (q + 1)) ∧
        DeqConstEnv s2 ∧ s2.regs dqVal = q + 1 ∧ s2.regs dqRes = q ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → s2.regs reg = x.regs reg) := by
      by_cases hlt : oldC < q + 1
      · have hcl : (Cond.lt dqS2 dqVal).Holds s1 := by
          rw [Cond.holds_lt, hs1S2, hs1Val]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ *dqS1 ← dqVal ]) s1
            (s1.write (syncRwBase tblBase m h) (q + 1)) 1 := by wram_exec [hs1S1, hs1Val]
        refine ⟨_, (ExecWithin.branch_pos hcl hst).mono (by omega), ?_,
          ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs1Val, hs1Res, hs1Hi⟩
        change Function.update s1.mem _ (q + 1) = _
        rw [hs1mem, max_eq_right (by omega)]
      · have hcl : ¬(Cond.lt dqS2 dqVal).Holds s1 := by
          rw [Cond.holds_lt, hs1S2, hs1Val]; exact hlt
        have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) s1
            (s1.set dqS2 0) 1 := by wram_exec [hs1C.hzero]
        refine ⟨_, (ExecWithin.branch_neg hcl hst).mono (by omega), ?_,
          ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs1Val, hs1Res, fun reg hreg ↦ by
            have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
            change (s1.set dqS2 0).regs reg = _; simp [Data.set, hne, hs1Hi reg hreg]⟩
        change s1.mem = _
        rw [hs1mem, max_eq_left (by omega)]
        exact (Function.update_eq_self _ _).symm
    obtain ⟨s2, hs2, hs2mem, hs2C, hs2Val, hs2Res, hs2Hi⟩ := hbr1
    have hbr2 : ∃ s3, ExecWithin (B := .standard) w
          (.branch (.lt dqVal dqM)
            (.seq (ram[
                dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqS1 ← dqS1 + dqRes; dqKey ← *dqS1;
                dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
                dqS2 ← *dqS1 ])
              (.branch (.lt dqS2 dqVal) (ram[ *dqS1 ← dqVal ]) (ram[ dqS2 ← dqZero ])))
            (ram[ dqS2 ← dqZero ])) s2 s3 14 ∧
        s3.mem (syncRwBase tblBase m h) = max oldC (q + 1) ∧
        (∀ r < h, s3.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
          max (x.mem (syncRwBase tblBase m h + 1 + 2 * h + r))
            (if q + 1 < m ∧ lbl q = r then q + 1 else 0)) ∧
        Modifies S_upd x.mem s3.mem ∧ DeqConstEnv s3 ∧
        (∀ reg : Fin 30, 14 ≤ reg.1 → s3.regs reg = x.regs reg) := by
      by_cases hqm : q + 1 < m
      · have hcm : (Cond.lt dqVal dqM).Holds s2 := by
          rw [Cond.holds_lt, hs2Val, hs2Hi dqM (by decide), hM]; exact hqm
        obtain ⟨hlblq, hdest_lt⟩ := hlbl q hqm
        set dest := lbl q
        have hs2lbl : s2.mem (tblBase + 8 + q) = dest := by
          rw [hs2mem, Function.update_of_ne (by unfold syncRwBase; omega)]; exact hlblq
        have hs2mb : s2.mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h := by
          rw [hs2mem, Function.update_of_ne (by unfold syncRwBase; omega)]; exact hMaxB
        set oldM := x.mem (syncRwBase tblBase m h + 1 + 2 * h + dest)
        have hs2oldM : s2.mem (syncRwBase tblBase m h + 1 + 2 * h + dest) = oldM := by
          rw [hs2mem, Function.update_of_ne (by omega)]
        have hFmb : Fits w (syncRwBase tblBase m h + 1 + 2 * h + dest) :=
          hFit.of_le (by unfold syncRwBase syncTotalSize; omega)
        have hFlbl : Fits w (tblBase + 8 + q) := hFit.of_le (by unfold syncTotalSize; omega)
        have hFoldM : Fits w oldM := hmax_fit dest hdest_lt
        have hld_ex : ∃ sa, ExecWithin w (ram[
              dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqS1 ← dqS1 + dqRes; dqKey ← *dqS1;
              dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
              dqS2 ← *dqS1 ]) s2 sa 9 ∧
            sa.mem = s2.mem ∧ DeqConstEnv sa ∧ sa.regs dqVal = q + 1 ∧
            sa.regs dqS1 = syncRwBase tblBase m h + 1 + 2 * h + dest ∧ sa.regs dqS2 = oldM ∧
            (∀ reg : Fin 30, 14 ≤ reg.1 → sa.regs reg = x.regs reg) := by
          have h0 : ExecWithin w (ram[
              dqS1 ← #8; dqS1 ← dqExtra0 + dqS1; dqS1 ← dqS1 + dqRes; dqKey ← *dqS1;
              dqS1 ← #7; dqS1 ← dqExtra0 + dqS1; dqS1 ← *dqS1; dqS1 ← dqS1 + dqKey;
              dqS2 ← *dqS1 ]) s2
              (((((((((s2.set dqS1 8).set dqS1 (tblBase + 8)).set dqS1 (tblBase + 8 + q)).set
                dqKey dest).set dqS1 7).set dqS1 (tblBase + 7)).set dqS1
                (syncRwBase tblBase m h + 1 + 2 * h)).set dqS1
                (syncRwBase tblBase m h + 1 + 2 * h + dest)).set dqS2 oldM) 9 := by
            wram_exec [show s2.regs dqExtra0 = tblBase from (hs2Hi _ (by decide)).trans hT,
              hs2Res, hs2lbl, hs2mb, hs2oldM]
          refine ⟨_, h0, rfl, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, hs2Val, rfl, rfl,
            fun reg hreg ↦ ?_⟩
          have hne : reg ≠ dqS1 ∧ reg ≠ dqS2 ∧ reg ≠ dqKey := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
          simp only [Data.set, Function.update_of_ne hne.2.1, Function.update_of_ne hne.1,
            Function.update_of_ne hne.2.2]
          exact hs2Hi reg hreg
        obtain ⟨sa, hsa, hsamem, hsaC, hsaVal, hsaS1, hsaS2, hsaHi⟩ := hld_ex
        have hbrM : ∃ s3, ExecWithin (B := .standard) w
              (.branch (.lt dqS2 dqVal) (ram[ *dqS1 ← dqVal ]) (ram[ dqS2 ← dqZero ])) sa s3 3 ∧
            s3.mem = Function.update s2.mem (syncRwBase tblBase m h + 1 + 2 * h + dest)
              (max oldM (q + 1)) ∧
            DeqConstEnv s3 ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → s3.regs reg = x.regs reg) := by
          by_cases hlt : oldM < q + 1
          · have hcl : (Cond.lt dqS2 dqVal).Holds sa := by
              rw [Cond.holds_lt, hsaS2, hsaVal]; exact hlt
            have hst : ExecWithin (B := .standard) w (ram[ *dqS1 ← dqVal ]) sa
                (sa.write (syncRwBase tblBase m h + 1 + 2 * h + dest) (q + 1)) 1 := by
              wram_exec [hsaS1, hsaVal]
            refine ⟨_, (ExecWithin.branch_pos hcl hst).mono (by omega), ?_,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, hsaHi⟩
            change Function.update sa.mem _ (q + 1) = _
            rw [hsamem, max_eq_right (by omega)]
          · have hcl : ¬(Cond.lt dqS2 dqVal).Holds sa := by
              rw [Cond.holds_lt, hsaS2, hsaVal]; exact hlt
            have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) sa
                (sa.set dqS2 0) 1 := by wram_exec [hsaC.hzero]
            refine ⟨_, (ExecWithin.branch_neg hcl hst).mono (by omega), ?_,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, fun reg hreg ↦ by
                have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
                change (sa.set dqS2 0).regs reg = _; simp [Data.set, hne, hsaHi reg hreg]⟩
            change sa.mem = _
            rw [hsamem, max_eq_left (by omega), ← hs2oldM]
            exact (Function.update_eq_self _ _).symm
        obtain ⟨s3, hs3, hs3mem, hs3C, hs3Hi⟩ := hbrM
        refine ⟨s3, (ExecWithin.branch_pos hcm (hsa.seq hs3)).mono (by omega),
          by rw [hs3mem, Function.update_of_ne (by omega), hs2mem, Function.update_self],
          fun r hr ↦ by
            rw [hs3mem]
            by_cases hrd : r = dest
            · subst hrd; rw [Function.update_self, ite_eq_left ⟨hqm, rfl⟩]
            · rw [Function.update_of_ne (by omega), hs2mem, Function.update_of_ne (by omega),
                ite_eq_right (fun h' ↦ hrd h'.2.symm), Nat.max_zero],
          fun a ha ↦ by
            rw [hs3mem, Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_right _ (by
                rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega))),
              hs2mem, Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_left _ (by simp [h'])))]
            ,
          hs3C, hs3Hi⟩
      · have hcm : ¬(Cond.lt dqVal dqM).Holds s2 := by
          rw [Cond.holds_lt, hs2Val, hs2Hi dqM (by decide), hM]; exact hqm
        have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) s2
            (s2.set dqS2 0) 1 := by wram_exec [hs2C.hzero]
        refine ⟨s2.set dqS2 0, (ExecWithin.branch_neg hcm hst).mono (by omega),
          by change s2.mem _ = _; rw [hs2mem, Function.update_self],
          fun r hr ↦ by
            change s2.mem _ = _
            rw [hs2mem, Function.update_of_ne (by omega),
              ite_eq_right (fun h' ↦ hqm h'.1), Nat.max_zero],
          fun a ha ↦ by
            change s2.mem a = _
            rw [hs2mem, Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_left _
              (by simp [h'])))],
          ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun reg hreg ↦ by
            have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
            simp [Data.set, hne, hs2Hi reg hreg]⟩
    obtain ⟨s3, hs3, hs3c, hs3m, hs3Mod, hs3C, hs3Hi⟩ := hbr2
    refine ⟨s3, (ExecWithin.branch_pos hc0 (hs1.seq (hs2.seq hs3))).mono (by omega),
      by rw [ite_eq_left hq0]; exact hs3c,
      fun r hr ↦ by
        rw [hs3m r hr]
        congr 1; exact if_congr (by simp [hq0]) rfl rfl,
      hs3Mod, hs3C, hs3Hi⟩
  · have hc0 : ¬(Cond.lt dqZero dqRes).Holds x := by rw [Cond.holds_lt, hC.hzero, hRes]; exact hq0
    have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) x (x.set dqS2 0) 1 := by
      wram_exec [hC.hzero]
    refine ⟨x.set dqS2 0, (ExecWithin.branch_neg hc0 hst).mono (by omega),
      by change x.mem _ = _; rw [ite_eq_right hq0, Nat.max_zero],
      fun r hr ↦ by change x.mem _ = _; rw [ite_eq_right (fun h' ↦ hq0 h'.1), Nat.max_zero],
      fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, fun reg hreg ↦ by
        have hne : reg ≠ dqS2 := fun h' ↦ by subst h'; simp at hreg
        simp [Data.set, hne]⟩

/-- Helper: advance `dqBase`, `dqExtra1`, and reload `dqS0 = h` at the end of Phase A step. -/
private theorem exec_syncPhaseAAdv {tblBase m n h r w : ℕ} {x : Data 30}
    (hr : r < h) (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = tblBase) (hR : x.regs dqExtra1 = r)
    (hB : x.regs dqBase = syncBlkBase tblBase m n h r)
    (hh : x.mem tblBase = h) (hblk : x.mem (tblBase + 1) = deq2DSize m n)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w (ram[
        dqS0 ← dqExtra0 + dqOne; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
        dqExtra1 ← dqExtra1 + dqOne; dqS0 ← *dqExtra0 ]) x y 5 ∧
      y.mem = x.mem ∧ DeqConstEnv y ∧
      y.regs dqBase = syncBlkBase tblBase m n h (r + 1) ∧
      y.regs dqExtra1 = r + 1 ∧ y.regs dqS0 = h ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 → y.regs reg = x.regs reg) := by
  have hF1 : Fits w (syncBlkBase tblBase m n h r + deq2DSize m n) :=
    hFit.of_le (by have := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hr
                   rw [syncRw_end_eq] at this; omega)
  have hF2 : Fits w (tblBase + 1) := hFit.of_le (by unfold syncTotalSize; omega)
  have hF3 : Fits w (r + 1) := hFit.of_le (by unfold syncTotalSize; omega)
  have hF4 : Fits w h := hFit.of_le (by unfold syncTotalSize; omega)
  have h0 : ExecWithin w (ram[
      dqS0 ← dqExtra0 + dqOne; dqS0 ← *dqS0; dqBase ← dqBase + dqS0;
      dqExtra1 ← dqExtra1 + dqOne; dqS0 ← *dqExtra0 ]) x
      (((((x.set dqS0 (tblBase + 1)).set dqS0 (deq2DSize m n)).set dqBase
        (syncBlkBase tblBase m n h r + deq2DSize m n)).set dqExtra1 (r + 1)).set dqS0 h) 5 := by
    wram_exec [hT, hC.hone, hblk, hB, hR, hh]
  have hnext : syncBlkBase tblBase m n h r + deq2DSize m n =
      syncBlkBase tblBase m n h (r + 1) := by
    unfold syncBlkBase; rw [Nat.succ_mul]; omega
  refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, hnext, rfl, rfl,
    fun reg hreg h1 h2 ↦ ?_⟩
  have hS0 : reg ≠ dqS0 := fun h' ↦ by subst h'; simp at hreg
  simp only [Data.set, Function.update_of_ne hS0, Function.update_of_ne h2,
    Function.update_of_ne h1]

/-- Full amortized execution certificate for `syncPhaseACode` at cell `(i, j)`. -/
public theorem exec_syncPhaseA {tblBase vBase wBase m n h i j w : ℕ}
    {v wStr : List ℕ} {rep : ℕ → GapConstraint} {lbl : ℕ → ℕ} {x : Data 30}
    (hvlen : v.length = m) (hwlen : wStr.length = n) (hi : i < m) (hj : j < n)
    (hvalid : ∀ r < h, (rep r).Valid n)
    (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j) (hT : x.regs dqExtra0 = tblBase)
    (hRO : SyncReadOnlyInv tblBase vBase wBase m n h v wStr rep lbl x.mem)
    (hMat : ∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i j x.mem)
    (hCols : ∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i j x.mem)
    (hRows : ∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
      (syncDP v wStr h rep lbl r) i j
      (x.mem (syncRwBase tblBase m h + 1 + r)) (x.mem (syncRwBase tblBase m h + 1 + h + r)) x.mem)
    (hCand0 : x.mem (syncRwBase tblBase m h) = 0)
    (hMax0 : ∀ r < h, x.mem (syncRwBase tblBase m h + 1 + 2 * h + r) = 0)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y T, ExecWithin w syncPhaseACode x y T ∧
      T + 16 * syncColPot tblBase m n h y.mem + 16 * syncRowPot tblBase m h y.mem ≤
        6 + 250 * h + 16 * syncColPot tblBase m n h x.mem + 16 * syncRowPot tblBase m h x.mem ∧
      y.mem (syncRwBase tblBase m h) =
        (Finset.range h).sup (fun r' ↦
          let q := syncWinMax v wStr h rep lbl r' i j
          if 0 < q then q + 1 else 0) ∧
      (∀ r < h, y.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
        (Finset.range h).sup (fun r' ↦
          let q := syncWinMax v wStr h rep lbl r' i j
          if 0 < q ∧ q + 1 < m ∧ lbl q = r then q + 1 else 0)) ∧
      (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i j y.mem) ∧
      (∀ r < h, Deq2DColsState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i (j + 1) y.mem) ∧
      (∀ r < h, Deq2DRowState (syncBlkBase tblBase m n h r) m n
        ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
        (syncDP v wStr h rep lbl r) i (j + 1)
        (y.mem (syncRwBase tblBase m h + 1 + r)) (y.mem (syncRwBase tblBase m h + 1 + h + r))
        y.mem) ∧
      Modifies (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 → reg ≠ dqU2 →
        reg ≠ dqBase → reg ≠ dqRHead → reg ≠ dqRTail → reg ≠ dqExtra1 →
        y.regs reg = x.regs reg) := by
  have hFdeqs : Fits w (syncDeqsBase tblBase m h) :=
    hFit.of_le (by unfold syncDeqsBase syncTotalSize; omega)
  have hF2 : Fits w (tblBase + 2) := hFit.of_le (by unfold syncTotalSize; omega)
  have hFh : Fits w h := hFit.of_le (by unfold syncTotalSize; omega)
  have hpre_ex : ∃ s0, ExecWithin w (ram[
        dqS0 ← *dqExtra0; dqExtra1 ← #0;
        dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1 ]) x s0 4 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqS0 = h ∧ s0.regs dqExtra1 = 0 ∧
      s0.regs dqBase = syncBlkBase tblBase m n h 0 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqBase → reg ≠ dqExtra1 →
        s0.regs reg = x.regs reg) := by
    have h0 : ExecWithin w (ram[
        dqS0 ← *dqExtra0; dqExtra1 ← #0;
        dqS1 ← dqExtra0 + dqTwo; dqBase ← *dqS1 ]) x
        ((((x.set dqS0 h).set dqExtra1 0).set dqS1 (tblBase + 2)).set dqBase
          (syncDeqsBase tblBase m h)) 4 := by
      wram_exec [hT, hRO.hh, hC.htwo, hRO.hdeqs]
    refine ⟨_, h0, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl,
      by simp [syncBlkBase], fun reg hreg hB hE ↦ ?_⟩
    have hne : reg ≠ dqS0 ∧ reg ≠ dqS1 :=
      ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
    simp only [Data.set, Function.update_of_ne hB, Function.update_of_ne hne.2,
      Function.update_of_ne hE, Function.update_of_ne hne.1]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0S0, hs0E, hs0B, hs0Hi⟩ := hpre_ex
  let S_all := (Block.mk (syncRwBase tblBase m h) (syncRwSize m n h)).footprint
  let Inv : Data 30 → Prop := fun s ↦
    let k := s.regs dqExtra1
    k ≤ h ∧ s.regs dqS0 = h ∧ s.regs dqBase = syncBlkBase tblBase m n h k ∧
    s.mem (syncRwBase tblBase m h) =
      (Finset.range k).sup (fun r' ↦
        let q := syncWinMax v wStr h rep lbl r' i j
        if 0 < q then q + 1 else 0) ∧
    (∀ r < h, s.mem (syncRwBase tblBase m h + 1 + 2 * h + r) =
      (Finset.range k).sup (fun r' ↦
        let q := syncWinMax v wStr h rep lbl r' i j
        if 0 < q ∧ q + 1 < m ∧ lbl q = r then q + 1 else 0)) ∧
    (∀ r < h, SyncMatPre tblBase m n h v wStr rep lbl r i j s.mem) ∧
    (∀ r < k, Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i (j + 1) s.mem) ∧
    (∀ r, k ≤ r → r < h → Deq2DColsState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) (syncDP v wStr h rep lbl r) i j s.mem) ∧
    (∀ r < k, Deq2DRowState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
      (syncDP v wStr h rep lbl r) i (j + 1)
      (s.mem (syncRwBase tblBase m h + 1 + r)) (s.mem (syncRwBase tblBase m h + 1 + h + r))
      s.mem) ∧
    (∀ r, k ≤ r → r < h → Deq2DRowState (syncBlkBase tblBase m n h r) m n
      ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
      (syncDP v wStr h rep lbl r) i j
      (s.mem (syncRwBase tblBase m h + 1 + r)) (s.mem (syncRwBase tblBase m h + 1 + h + r))
      s.mem) ∧
    Modifies S_all x.mem s.mem ∧ DeqConstEnv s ∧
    (∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 → reg ≠ dqU2 →
      reg ≠ dqBase → reg ≠ dqRHead → reg ≠ dqRTail → reg ≠ dqExtra1 →
      s.regs reg = x.regs reg)
  let Φ : Data 30 → ℕ := fun s ↦
    (h - s.regs dqExtra1) * 250 + 16 * syncColPot tblBase m n h s.mem +
      16 * syncRowPot tblBase m h s.mem
  have hInv0 : Inv s0 := by
    refine ⟨by omega, hs0S0, by rw [hs0E]; exact hs0B,
      by rw [hs0mem, hs0E]; simp [hCand0],
      fun r hr ↦ by rw [hs0mem, hs0E]; simp [hMax0 r hr],
      fun r hr ↦ by rw [hs0mem]; exact hMat r hr,
      fun _ hk ↦ by omega, fun r _ hr ↦ by rw [hs0mem]; exact hCols r hr,
      fun _ hk ↦ by omega, fun r _ hr ↦ by rw [hs0mem]; exact hRows r hr,
      by rw [hs0mem]; exact fun _ _ ↦ rfl, hs0C,
      fun reg hreg _ _ _ _ hB _ _ hE ↦ hs0Hi reg hreg hB hE⟩
  obtain ⟨s1, T_loop, hs1, hInv1, hstop, hpot1⟩ := ExecWithin.loop_potential_retain (w := w)
    (cond := .lt dqExtra1 dqS0) (body := syncPhaseAStepCode) Inv Φ
    (fun s hI hc ↦ by
      rcases hI with ⟨hkle, hsS0, hsB, hcand, hmaxA, hsMat, hCdone, hCtodo, hRdone, hRtodo,
        hsMod, hsC, hsHi⟩
      set r := s.regs dqExtra1 with hr_eq
      have hrlth : r < h := by rw [Cond.holds_lt, hsS0, ← hr_eq] at hc; exact hc
      have hsRO := hRO.of_modifies hvlen hwlen hsMod
      have hFixM : s.regs dqM = m := (hsHi _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM
      have hFixN : s.regs dqN = n := (hsHi _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
      have hFixI : s.regs dqI = i := (hsHi _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI
      have hFixJ : s.regs dqJ = j := (hsHi _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ
      have hFixT : s.regs dqExtra0 = tblBase := (hsHi _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hT
      have hval_r := hvalid r hrlth
      obtain ⟨sa, hsa, hsamem, hsaC, hsaL1, hsaL2, hsaU1, hsaU2, hsaHi⟩ := exec_syncLoadLU hrlth
        hsC hFixT hr_eq.symm hsRO.hrepLBase hsRO.hrepUBase (hsRO.hrepL r hrlth)
        (hsRO.hrepU r hrlth) hFit
      have hsaKeep : ∀ reg : Fin 30, 14 ≤ reg.1 → reg ≠ dqL1 → reg ≠ dqU1 → reg ≠ dqL2 →
          reg ≠ dqU2 → reg ≠ dqBase → reg ≠ dqRHead → reg ≠ dqRTail → reg ≠ dqExtra1 →
          sa.regs reg = x.regs reg := fun reg hreg h1 h2 h3 h4 h5 h6 h7 h8 ↦
        (hsaHi reg hreg h1 h2 h3 h4).trans (hsHi reg hreg h1 h2 h3 h4 h5 h6 h7 h8)
      have hFitBlk : Fits w (syncBlkBase tblBase m n h r + deq2DSize m n + 8) :=
        hFit.of_le (by have := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hrlth
                       rw [syncRw_end_eq] at this; omega)
      have hFitDP : ∀ i' < i, Fits w (syncDP v wStr h rep lbl r i' j) := fun i' _ ↦
        hFit.of_le (by
          by_cases hp : 0 < syncDP v wStr h rep lbl r i' j
          · have := syncDP_lt_length hp; unfold syncTotalSize; omega
          · omega)
      obtain ⟨sb, T_col, hsb, hpot_col, hC_r', hMod_col, hsbC, hsbHi⟩ := exec_deq2DColStep
        (x := sa) (base := syncBlkBase tblBase m n h r) (m := m) (n := n)
        (l₁ := (rep r).lower + 1) (u₁ := (rep r).upper + 1)
        (M := syncDP v wStr h rep lbl r) (i := i) (j := j)
        (by omega) (by have := hval_r.1; omega) hi hj hsaC
        ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsB)
        ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixM)
        ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixN)
        hsaL1 hsaU1
        ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixI)
        ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixJ)
        (fun i' hi' ↦ by
          rw [hsamem]; exact (hsMat r hrlth i' (by omega) j hj (Or.inl hi')).symm)
        (by rw [hsamem]; exact hCtodo r le_rfl hrlth)
        hFitBlk hFitDP
      have hMod_col_s : Modifies (Block.mk (syncBlkBase tblBase m n h r + m * n)
          (2 * m * n + 3 * n)).footprint s.mem sb.mem := by rw [← hsamem]; exact hMod_col
      have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
      have hsb_low : ∀ a < syncBlkBase tblBase m n h r + m * n, sb.mem a = s.mem a := fun a ha ↦
        hMod_col_s a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
      have hR_r := hRtodo r le_rfl hrlth
      obtain ⟨sc, hsc, hscmem, hscC, hscRH, hscRT, hscHi⟩ := exec_syncLoadHT hrlth hsbC
        ((hsbHi _ (by decide)).trans
          ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixT))
        ((hsbHi _ (by decide)).trans
          ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr_eq.symm))
        (by rw [hsb_low _ (by unfold syncBlkBase syncDeqsBase; omega)]; exact hsRO.hrHeadBase)
        (by rw [hsb_low _ (by unfold syncBlkBase syncDeqsBase; omega)]; exact hsRO.hrTailBase)
        (by rw [hsb_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega)])
        (by rw [hsb_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega)])
        hFit
      have hRow_sc : Deq2DRowState (syncBlkBase tblBase m n h r) m n
          ((rep r).lower + 1) ((rep r).upper + 1) ((rep r).lower + 1) ((rep r).upper + 1)
          (syncDP v wStr h rep lbl r) i j
          (s.mem (syncRwBase tblBase m h + 1 + r))
          (s.mem (syncRwBase tblBase m h + 1 + h + r)) sc.mem :=
        hR_r.of_mem_eq (by omega) (by omega) fun a ha1 _ ↦ by
          rw [hscmem]; exact hMod_col_s a fun hm ↦ by
            simp only [Block.mem_footprint, Block.Owns] at hm; omega
      have hFitWM : ∀ c < j, Fits w (windowMax1D (fun r0 ↦ syncDP v wStr h rep lbl r r0 c)
          (i - ((rep r).upper + 1)) (i + 1 - ((rep r).lower + 1))) := fun c _ ↦ by
        refine hFit.of_le ?_
        have hle_m : windowMax1D (fun r0 ↦ syncDP v wStr h rep lbl r r0 c)
            (i - ((rep r).upper + 1)) (i + 1 - ((rep r).lower + 1)) ≤ m := by
          simp only [windowMax1D_eq]
          refine Finset.sup_le fun r0 _ ↦ ?_
          by_cases hp : 0 < syncDP v wStr h rep lbl r r0 c
          · have := syncDP_lt_length hp; omega
          · omega
        unfold syncTotalSize; omega
      obtain ⟨sd, T_row, hsd, hpot_row, hsdRes, hR_r', hMod_row, hsdC, hsdHi⟩ := exec_deq2DRowStep
        (x := sc) (base := syncBlkBase tblBase m n h r) (m := m) (n := n)
        (l₁ := (rep r).lower + 1) (u₁ := (rep r).upper + 1)
        (l₂ := (rep r).lower + 1) (u₂ := (rep r).upper + 1)
        (M := syncDP v wStr h rep lbl r) (i := i) (j := j)
        (rHead := s.mem (syncRwBase tblBase m h + 1 + r))
        (rTail := s.mem (syncRwBase tblBase m h + 1 + h + r))
        (by omega) (by have := hval_r.1; omega) hi hj hscC
        ((hscHi _ (by decide) (by decide) (by decide)).trans
          ((hsbHi _ (by decide)).trans
            ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsB)))
        ((hscHi _ (by decide) (by decide) (by decide)).trans
          ((hsbHi _ (by decide)).trans
            ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixM)))
        ((hscHi _ (by decide) (by decide) (by decide)).trans
          ((hsbHi _ (by decide)).trans
            ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixN)))
        ((hscHi _ (by decide) (by decide) (by decide)).trans ((hsbHi _ (by decide)).trans hsaL2))
        ((hscHi _ (by decide) (by decide) (by decide)).trans ((hsbHi _ (by decide)).trans hsaU2))
        ((hscHi _ (by decide) (by decide) (by decide)).trans
          ((hsbHi _ (by decide)).trans
            ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixJ)))
        hscRH hscRT
        (fun c hc ↦ by rw [hscmem]; exact hC_r'.colMax_eq (by omega))
        hRow_sc hFitBlk hFitWM
      have hMod_row_sb : Modifies (Block.mk (syncBlkBase tblBase m n h r + 3 * m * n + 3 * n)
          (2 * n)).footprint sb.mem sd.mem := by rw [← hscmem]; exact hMod_row
      have hsd_low : ∀ a < syncBlkBase tblBase m n h r + m * n, sd.mem a = s.mem a := fun a ha ↦ by
        rw [hMod_row_sb a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega]
        exact hsb_low a ha
      set rH' := sd.regs dqRHead with hrH'_eq
      set rT' := sd.regs dqRTail with hrT'_eq
      set q := syncWinMax v wStr h rep lbl r i j with hq_eq
      obtain ⟨se, hse, hsemem, hseC, hseS0, hseRes, hseHi⟩ := exec_syncSaveHT hrlth hsdC
        ((hsdHi _ (by decide) (by decide) (by decide)).trans
          ((hscHi _ (by decide) (by decide) (by decide)).trans
            ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFixT))))
        ((hsdHi _ (by decide) (by decide) (by decide)).trans
          ((hscHi _ (by decide) (by decide) (by decide)).trans
            ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                hr_eq.symm))))
        hrH'_eq.symm hrT'_eq.symm hsdRes
        (by rw [hsd_low _ (by unfold syncBlkBase syncDeqsBase; omega)]; exact hsRO.hrHeadBase)
        (by rw [hsd_low _ (by unfold syncBlkBase syncDeqsBase; omega)]; exact hsRO.hrTailBase) hFit
      have hq_le_m : q ≤ m := by
        dsimp only [q, syncWinMax_eq]; simp only [rectWindowMax_eq]
        refine Finset.sup_le fun j' _ ↦ Finset.sup_le fun i' _ ↦ ?_
        by_cases hp : 0 < syncDP v wStr h rep lbl r i' j'
        · have := syncDP_lt_length hp; omega
        · omega
      have hse_cand : se.mem (syncRwBase tblBase m h) = s.mem (syncRwBase tblBase m h) := by
        rw [hsemem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hsd_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega)
      have hse_max : ∀ r0 < h, se.mem (syncRwBase tblBase m h + 1 + 2 * h + r0) =
          s.mem (syncRwBase tblBase m h + 1 + 2 * h + r0) := fun r0 hr0 ↦ by
        rw [hsemem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hsd_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega)
      have hcand_le_m : s.mem (syncRwBase tblBase m h) ≤ m + 1 := by
        rw [hcand]; refine Finset.sup_le fun r' _ ↦ ?_
        dsimp only; split_ifs with hp
        · have : syncWinMax v wStr h rep lbl r' i j ≤ m := by
            simp only [syncWinMax_eq, rectWindowMax_eq]
            refine Finset.sup_le fun j' _ ↦ Finset.sup_le fun i' _ ↦ ?_
            by_cases hp' : 0 < syncDP v wStr h rep lbl r' i' j'
            · have := syncDP_lt_length hp'; omega
            · omega
          omega
        · omega
      have hmax_le_m : ∀ r0 < h, s.mem (syncRwBase tblBase m h + 1 + 2 * h + r0) ≤ m :=
        fun r0 hr0 ↦ by
          rw [hmaxA r0 hr0]; refine Finset.sup_le fun r' _ ↦ ?_
          dsimp only; split_ifs with hp
          · omega
          · omega
      obtain ⟨sf, hsf, hsfc, hsfm, hsfMod, hsfC, hsfHi⟩ := exec_syncPhaseAUpdateMax
        (tblBase := tblBase) (m := m) (n := n) (h := h) (q := q) (lbl := lbl) hseC
        ((hseHi _ (by decide)).trans ((hsdHi _ (by decide) (by decide) (by decide)).trans
          ((hscHi _ (by decide) (by decide) (by decide)).trans
            ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide)
                (by decide)).trans hFixM)))))
        ((hseHi _ (by decide)).trans ((hsdHi _ (by decide) (by decide) (by decide)).trans
          ((hscHi _ (by decide) (by decide) (by decide)).trans
            ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide)
                (by decide)).trans hFixT)))))
        hseS0 hseRes
        (by
          rw [hsemem, Function.update_of_ne (by unfold syncRwBase; omega),
            Function.update_of_ne (by unfold syncRwBase; omega),
            hsd_low _ (by unfold syncBlkBase syncDeqsBase; omega)]
          exact hsRO.hmaxBase)
        (fun k hk ↦ by
          rw [hsemem, Function.update_of_ne (by unfold syncRwBase; omega),
            Function.update_of_ne (by unfold syncRwBase; omega),
            hsd_low _ (by unfold syncBlkBase syncDeqsBase; omega)]
          exact hsRO.hlbl k hk)
        hq_le_m (hFit.of_le (by rw [hse_cand]; unfold syncTotalSize; omega))
        (fun r0 hr0 ↦ hFit.of_le (by
          rw [hse_max r0 hr0]; have := hmax_le_m r0 hr0; unfold syncTotalSize; omega))
        hFit
      have hsf_low : ∀ a < syncRwBase tblBase m h, sf.mem a = s.mem a := fun a ha ↦ by
        rw [hsfMod a (fun hm ↦ by
              simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint,
                Block.Owns] at hm
              rcases hm with rfl | ⟨_, _⟩ <;> omega),
          hsemem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hsd_low a (by unfold syncBlkBase syncDeqsBase; unfold syncRwBase at ha; omega)
      obtain ⟨sg, hsg, hsgmem, hsgC, hsgB, hsgE, hsgS0, hsgHi⟩ := exec_syncPhaseAAdv hrlth hsfC
        ((hsfHi _ (by decide)).trans ((hseHi _ (by decide)).trans
          ((hsdHi _ (by decide) (by decide) (by decide)).trans
            ((hscHi _ (by decide) (by decide) (by decide)).trans ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                hFixT))))))
        ((hsfHi _ (by decide)).trans ((hseHi _ (by decide)).trans
          ((hsdHi _ (by decide) (by decide) (by decide)).trans
            ((hscHi _ (by decide) (by decide) (by decide)).trans ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                hr_eq.symm))))))
        ((hsfHi _ (by decide)).trans ((hseHi _ (by decide)).trans
          ((hsdHi _ (by decide) (by decide) (by decide)).trans
            ((hscHi _ (by decide) (by decide) (by decide)).trans ((hsbHi _ (by decide)).trans
              ((hsaHi _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsB))))))
        (by rw [hsf_low _ (by unfold syncRwBase; omega)]; exact hsRO.hh)
        (by rw [hsf_low _ (by unfold syncRwBase; omega)]; exact hsRO.hblk) hFit
      have hsg_blk : ∀ a, syncDeqsBase tblBase m h ≤ a → sg.mem a = sd.mem a := fun a ha ↦ by
        rw [hsgmem, hsfMod a (fun hm ↦ by
            simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint,
              Block.Owns] at hm
            unfold syncDeqsBase at ha; unfold syncRwBase at hm
            rcases hm with rfl | ⟨_, _⟩ <;> omega),
          hsemem, Function.update_of_ne (by unfold syncDeqsBase at ha; unfold syncRwBase; omega),
          Function.update_of_ne (by unfold syncDeqsBase at ha; unfold syncRwBase; omega)]
      have hsg_ht : ∀ r0 < h,
          sg.mem (syncRwBase tblBase m h + 1 + r0) =
            (if r0 = r then rH' else s.mem (syncRwBase tblBase m h + 1 + r0)) ∧
          sg.mem (syncRwBase tblBase m h + 1 + h + r0) =
            (if r0 = r then rT' else s.mem (syncRwBase tblBase m h + 1 + h + r0)) := fun r0 hr0 ↦ by
        have hm1 : sg.mem (syncRwBase tblBase m h + 1 + r0) =
            se.mem (syncRwBase tblBase m h + 1 + r0) := by
          rw [hsgmem]; exact hsfMod _ fun hm ↦ by
            simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint,
              Block.Owns] at hm
            rcases hm with h' | ⟨_, _⟩ <;> omega
        have hm2 : sg.mem (syncRwBase tblBase m h + 1 + h + r0) =
            se.mem (syncRwBase tblBase m h + 1 + h + r0) := by
          rw [hsgmem]; exact hsfMod _ fun hm ↦ by
            simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint,
              Block.Owns] at hm
            rcases hm with h' | ⟨_, _⟩ <;> omega
        rw [hm1, hm2, hsemem]
        by_cases hrr0 : r0 = r
        · subst hrr0
          rw [ite_eq_left rfl, ite_eq_left rfl, Function.update_of_ne (by omega),
            Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hrr0, ite_eq_right hrr0,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact ⟨hsd_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega),
            hsd_low _ (by unfold syncBlkBase syncDeqsBase syncRwBase; omega)⟩
      have hsg_otherBlk : ∀ r0 < h, r0 ≠ r → ∀ a, syncBlkBase tblBase m n h r0 ≤ a →
          a < syncBlkBase tblBase m n h r0 + deq2DSize m n → sg.mem a = s.mem a :=
        fun r0 _ hne a ha1 ha2 ↦ by
          rw [hsg_blk a (by unfold syncBlkBase at ha1; omega)]
          have hnot : a < syncBlkBase tblBase m n h r ∨
              syncBlkBase tblBase m n h r + deq2DSize m n ≤ a := by
            by_contra hmid; push Not at hmid
            exact syncBlk_disj hne ha1 ha2 hmid.1 hmid.2
          rw [hMod_row_sb a (fun hm ↦ by
                simp only [Block.mem_footprint, Block.Owns] at hm
                simp only [deq2DSize_eq] at hnot; omega),
            hMod_col_s a (fun hm ↦ by
              simp only [Block.mem_footprint, Block.Owns] at hm
              simp only [deq2DSize_eq] at hnot; omega)]
      have hColPot_eq : syncColPot tblBase m n h sg.mem + colDeqPot (syncBlkBase tblBase m n h r)
          m n s.mem = syncColPot tblBase m n h s.mem +
          colDeqPot (syncBlkBase tblBase m n h r) m n sb.mem := by
        unfold syncColPot
        have hmem_r : r ∈ Finset.range h := Finset.mem_range.mpr hrlth
        rw [← Finset.add_sum_erase _ _ hmem_r, ← Finset.add_sum_erase _ _ hmem_r]
        have hsum_eq : ∑ r0 ∈ (Finset.range h).erase r,
            colDeqPot (syncBlkBase tblBase m n h r0) m n sg.mem =
            ∑ r0 ∈ (Finset.range h).erase r,
              colDeqPot (syncBlkBase tblBase m n h r0) m n s.mem := by
          refine Finset.sum_congr rfl fun r0 hr0 ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hr0
          exact colDeqPot_of_mem_eq fun a ha1 ha2 ↦
            hsg_otherBlk r0 hr0.2 hr0.1 a (by omega) (by simp only [deq2DSize_eq]; omega)
        have hr_eq_sb : colDeqPot (syncBlkBase tblBase m n h r) m n sg.mem =
            colDeqPot (syncBlkBase tblBase m n h r) m n sb.mem :=
          colDeqPot_of_mem_eq fun a ha1 ha2 ↦ by
            rw [hsg_blk a (by unfold syncBlkBase at ha1; omega)]
            exact hMod_row_sb a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
        rw [hsum_eq, hr_eq_sb]; omega
      have hRowPot_eq : syncRowPot tblBase m h sg.mem +
          (s.mem (syncRwBase tblBase m h + 1 + h + r) - s.mem (syncRwBase tblBase m h + 1 + r)) =
          syncRowPot tblBase m h s.mem + (rT' - rH') := by
        unfold syncRowPot
        have hmem_r : r ∈ Finset.range h := Finset.mem_range.mpr hrlth
        rw [← Finset.add_sum_erase _ _ hmem_r, ← Finset.add_sum_erase _ _ hmem_r]
        have hsum_eq : ∑ r0 ∈ (Finset.range h).erase r,
            (sg.mem (syncRwBase tblBase m h + 1 + h + r0) -
              sg.mem (syncRwBase tblBase m h + 1 + r0)) =
            ∑ r0 ∈ (Finset.range h).erase r,
              (s.mem (syncRwBase tblBase m h + 1 + h + r0) -
                s.mem (syncRwBase tblBase m h + 1 + r0)) := by
          refine Finset.sum_congr rfl fun r0 hr0 ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hr0
          obtain ⟨h1, h2⟩ := hsg_ht r0 hr0.2
          rw [h1, h2, ite_eq_right hr0.1, ite_eq_right hr0.1]
        obtain ⟨h1, h2⟩ := hsg_ht r hrlth
        rw [hsum_eq, h1, h2, ite_eq_left rfl, ite_eq_left rfl]; omega
      have hExec : ExecWithin w syncPhaseAStepCode s sg (12 + T_col + 10 + T_row + 10 + 24 + 5) :=
        (hsa.seq (hsb.seq (hsc.seq (hsd.seq (hse.seq (hsf.seq hsg)))))).mono (by omega)
      refine ⟨sg, 12 + T_col + 10 + T_row + 10 + 24 + 5, hExec, ?_, ?_⟩
      · refine ⟨by rw [hsgE]; omega, hsgS0, by rw [hsgE]; exact hsgB,
          by
            rw [hsgmem, hsfc, hse_cand, hcand, hsgE, Finset.range_add_one, Finset.sup_insert,
              max_comm],
          fun r0 hr0 ↦ by
            rw [hsgmem, hsfm r0 hr0, hse_max r0 hr0, hmaxA r0 hr0, hsgE,
              Finset.range_add_one, Finset.sup_insert, max_comm],
          fun r0 hr0 i' hi' j' hj' hlt ↦ by
            have ha1 : syncBlkBase tblBase m n h r0 ≤ syncBlkBase tblBase m n h r0 + i' * n + j' :=
              by omega
            have hij_lt : i' * n + j' < m * n := matIdx_lt hi' hj'
            by_cases hrr0 : r0 = r
            · subst hrr0
              rw [hsg_blk _ (by unfold syncBlkBase; omega),
                hMod_row_sb _ (fun hm ↦ by
                  simp only [Block.mem_footprint, Block.Owns] at hm; omega),
                hMod_col_s _ (fun hm ↦ by
                  simp only [Block.mem_footprint, Block.Owns] at hm; omega)]
              exact hsMat r hrlth i' hi' j' hj' hlt
            · rw [hsg_otherBlk r0 hr0 hrr0 _ ha1 (by simp only [deq2DSize_eq]; omega)]
              exact hsMat r0 hr0 i' hi' j' hj' hlt,
          fun r0 hr0 ↦ by
            rw [hsgE] at hr0
            by_cases hrr0 : r0 = r
            · subst hrr0
              exact hC_r'.of_mem_eq (by omega) hi (by omega) fun a ha1 ha2 ↦ by
                rw [hsg_blk a (by unfold syncBlkBase at ha1; omega)]
                exact hMod_row_sb a fun hm ↦ by
                  simp only [Block.mem_footprint, Block.Owns] at hm; omega
            · exact (hCdone r0 (by omega)).of_mem_eq (by omega) hi (by omega) fun a ha1 ha2 ↦
                hsg_otherBlk r0 (by omega) hrr0 a (by omega) (by simp only [deq2DSize_eq]; omega),
          fun r0 hr01 hr02 ↦ by
            rw [hsgE] at hr01
            exact (hCtodo r0 (by omega) hr02).of_mem_eq (by omega) hi (by omega) fun a ha1 ha2 ↦
              hsg_otherBlk r0 hr02 (by omega) a (by omega) (by simp only [deq2DSize_eq]; omega),
          fun r0 hr0 ↦ by
            rw [hsgE] at hr0
            obtain ⟨h1, h2⟩ := hsg_ht r0 (by omega)
            rw [h1, h2]
            by_cases hrr0 : r0 = r
            · subst hrr0; rw [ite_eq_left rfl, ite_eq_left rfl]
              exact hR_r'.of_mem_eq (by omega) (by omega) fun a ha1 _ ↦
                hsg_blk a (by unfold syncBlkBase at ha1; omega)
            · rw [ite_eq_right hrr0, ite_eq_right hrr0]
              exact (hRdone r0 (by omega)).of_mem_eq (by omega) (by omega) fun a ha1 ha2 ↦
                hsg_otherBlk r0 (by omega) hrr0 a (by omega) (by simp only [deq2DSize_eq]; omega),
          fun r0 hr01 hr02 ↦ by
            rw [hsgE] at hr01
            obtain ⟨h1, h2⟩ := hsg_ht r0 hr02
            rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by omega)]
            exact (hRtodo r0 (by omega) hr02).of_mem_eq (by omega) (by omega) fun a ha1 ha2 ↦
              hsg_otherBlk r0 hr02 (by omega) a (by omega) (by simp only [deq2DSize_eq]; omega),
          fun a ha ↦ by
            have hnot_rw : a < syncRwBase tblBase m h ∨
                syncRwBase tblBase m h + syncRwSize m n h ≤ a := by
              by_contra hmid; push Not at hmid
              exact ha (by simp only [S_all, Block.mem_footprint, Block.Owns]; exact hmid)
            have hblk_end := syncBlk_end_le (tblBase := tblBase) (m := m) (n := n) hrlth
            rw [hsgmem, hsfMod a (fun hm ↦ by
                simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint,
                  Block.Owns] at hm
                unfold syncRwSize at hnot_rw
                rcases hm with rfl | ⟨_, _⟩ <;> omega),
              hsemem,
              Function.update_of_ne (by unfold syncRwSize at hnot_rw; omega),
              Function.update_of_ne (by unfold syncRwSize at hnot_rw; omega),
              hMod_row_sb a (fun hm ↦ by
                simp only [Block.mem_footprint, Block.Owns] at hm
                simp only [syncBlkBase, syncDeqsBase, deq2DSize_eq] at hm hblk_end
                unfold syncRwBase at hblk_end hnot_rw; omega),
              hMod_col_s a (fun hm ↦ by
                simp only [Block.mem_footprint, Block.Owns] at hm
                simp only [syncBlkBase, syncDeqsBase, deq2DSize_eq] at hm hblk_end
                unfold syncRwBase at hblk_end hnot_rw; omega)]
            exact hsMod a ha,
          hsgC, fun reg hreg h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
            rw [hsgHi reg hreg h5 h8, hsfHi reg hreg, hseHi reg hreg, hsdHi reg hreg h6 h7,
              hscHi reg hreg h6 h7, hsbHi reg hreg, hsaKeep reg hreg h1 h2 h3 h4 h5 h6 h7 h8]⟩
      · dsimp only [Φ]
        rw [hsgE, ← hr_eq, ← hsamem] at *
        have hsub : h - r = (h - (r + 1)) + 1 := by omega
        omega) hInv0
  rcases hInv1 with ⟨hkle1, hS0_1, _, hcand1, hmax1, hMat1, hC1, _, hR1, _, hMod1, hs1C, hs1Hi⟩
  have hkeq : s1.regs dqExtra1 = h := by rw [Cond.holds_lt, hS0_1] at hstop; omega
  rw [hkeq] at hcand1 hmax1 hC1 hR1
  refine ⟨s1, 4 + T_loop, (hs0.seq hs1).mono (by omega), ?_, hcand1, hmax1, hMat1, hC1, hR1, hMod1,
    hs1C, hs1Hi⟩
  dsimp only [Φ] at hpot1
  rw [hs0E, hs0mem, hkeq, Nat.sub_self, Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hpot1
  omega

/-! ## Subroutine 3: Phase B (Check Match, Update `dqAns`, Write `M_r[i, j]`, Clear `maxArr`) -/

end Papers.arxiv_2304_05270
