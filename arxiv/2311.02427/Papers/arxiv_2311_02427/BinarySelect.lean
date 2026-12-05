module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.BinarySelectData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clark $O(1)$-Time Binary `select1` Program in `Cslib.WordRAM`

This module defines the `Cslib.WordRAM` memory layout `BinSelectAt`, packer `packBinSelectMem`,
and fixed worst-case $O(1)$-time query program `binSelect1Code` (at most `250` Word-RAM
instructions, zero loops, zero memory writes) for Clark's two-level `BinSelectData` from
`BinarySelectData`.

## Main definitions

* `Papers.arxiv_2311_02427.BinSelectAt`, `packBinSelectMem`, `binSelectWords`:
  12-word header + bit-packed Word-RAM layout for `buildBinSelectData B`.
* `Papers.arxiv_2311_02427.binSelect1Code`: fixed `Cslib.WordRAM.Code .standard 24` program.

## Main results

* `Papers.arxiv_2311_02427.binSelect1Code_exec`: `binSelect1Code` returns `bitSelect1 B k` in
  at most `250` Word-RAM instructions without modifying memory or input registers.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### `Cslib.WordRAM` Memory Layout & $O(1)$-Time `binSelect1Code` -/

/-- Bit offsets of the 5 packed arrays inside `(buildBinSelectData B).bits`. -/
def binSelectOffSuper (B : List Bool) : ℕ := (buildBinSelectData B).rawPadded.length

/-- Bit offset of `longSuperArr` inside `(buildBinSelectData B).bits`. -/
def binSelectOffLongSuper (B : List Bool) : ℕ :=
  binSelectOffSuper B + (buildBinSelectData B).superDir.length * bitWidth B.length

/-- Bit offset of `miniDir` inside `(buildBinSelectData B).bits`. -/
def binSelectOffMiniDir (B : List Bool) : ℕ :=
  binSelectOffLongSuper B + (buildBinSelectData B).longSuperArr.length * bitWidth B.length

/-- Bit offset of `longMiniArr` inside `(buildBinSelectData B).bits`. -/
def binSelectOffLongMini (B : List Bool) : ℕ :=
  binSelectOffMiniDir B + (buildBinSelectData B).miniDir.length * bitWidth (selT1 B.length)

/-- Bit offset of `frSelect` inside `(buildBinSelectData B).bits`. -/
def binSelectOffFR (B : List Bool) : ℕ :=
  binSelectOffLongMini B + (buildBinSelectData B).longMiniArr.length * bitWidth (selT1 B.length)

/-- Number of `w`-bit words occupied by a packed `BinSelectData` (12-word header + payload). -/
@[expose] def binSelectWords (w : ℕ) (B : List Bool) : ℕ :=
  12 + wordCount w (buildBinSelectData B).bits.length

/-- Formula for `binSelectWords w B`. -/
theorem binSelectWords_eq (w : ℕ) (B : List Bool) :
    binSelectWords w B = 12 + wordCount w (buildBinSelectData B).bits.length := rfl

/-- Memory predicate stating that `buildBinSelectData B` is laid out at word address `base`:
a 12-word parameter/offset header at `base .. base + 11` followed by bit-packed `bits` at
`base + 12`. -/
def BinSelectAt (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) : Prop :=
  let N := B.length
  mem (base + 0) = selB N ∧
  mem (base + 1) = selL N ∧
  mem (base + 2) = selS1 N ∧
  mem (base + 3) = selS2 N ∧
  mem (base + 4) = bitWidth N ∧
  mem (base + 5) = bitWidth (selT1 N) ∧
  mem (base + 6) = bitWidth (selB N) ∧
  mem (base + 7) = binSelectOffSuper B ∧
  mem (base + 8) = binSelectOffLongSuper B ∧
  mem (base + 9) = binSelectOffMiniDir B ∧
  mem (base + 10) = binSelectOffLongMini B ∧
  mem (base + 11) = binSelectOffFR B ∧
  BitsAt (base + 12) w (buildBinSelectData B).bits mem

/-- Explicit memory packer placing `buildBinSelectData B` in `[base, base + binSelectWords w B)`
without modifying any word outside that interval. -/
def packBinSelectMem (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let N := B.length
  let memBits := packBitsMem (base + 12) w (buildBinSelectData B).bits mem
  fun a ↦
    if a = base + 0 then selB N
    else if a = base + 1 then selL N
    else if a = base + 2 then selS1 N
    else if a = base + 3 then selS2 N
    else if a = base + 4 then bitWidth N
    else if a = base + 5 then bitWidth (selT1 N)
    else if a = base + 6 then bitWidth (selB N)
    else if a = base + 7 then binSelectOffSuper B
    else if a = base + 8 then binSelectOffLongSuper B
    else if a = base + 9 then binSelectOffMiniDir B
    else if a = base + 10 then binSelectOffLongMini B
    else if a = base + 11 then binSelectOffFR B
    else memBits a

/-- `packBinSelectMem` satisfies `BinSelectAt`. -/
theorem binSelectAt_packBinSelectMem (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) :
    BinSelectAt base w B (packBinSelectMem base w B mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · simp [packBinSelectMem]
  · rw [bitsAt_iff]
    intro q hq
    have hneq : ∀ k < 12, base + 12 + q ≠ base + k := by intro k hk; omega
    dsimp only [packBinSelectMem]
    simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
      hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega),
      hneq 8 (by omega), hneq 9 (by omega), hneq 10 (by omega), hneq 11 (by omega), ↓reduceIte]
    exact (bitsAt_iff.mp (bitsAt_packBitsMem (base + 12) w (buildBinSelectData B).bits mem)) q hq

/-- `packBinSelectMem` leaves memory outside `[base, base + binSelectWords w B)` unchanged. -/
theorem packBinSelectMem_eq_of_outside {base w a : ℕ} (B : List Bool) (mem : ℕ → ℕ)
    (hout : a < base ∨ base + binSelectWords w B ≤ a) :
    packBinSelectMem base w B mem a = mem a := by
  dsimp only [packBinSelectMem, binSelectWords] at hout ⊢
  have hne : ∀ k < 12, a ≠ base + k := by intro k hk; omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
    hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega), ↓reduceIte]
  exact packBitsMem_eq_of_outside _ _ (by omega)

/-- `BinSelectAt` depends only on words in `[base, base + binSelectWords w B)`. -/
theorem binSelectAt_of_eq_on {base w : ℕ} {B : List Bool} {mem₁ mem₂ : ℕ → ℕ}
    (h : BinSelectAt base w B mem₁)
    (heq : ∀ a, base ≤ a → a < base + binSelectWords w B → mem₂ a = mem₁ a) :
    BinSelectAt base w B mem₂ := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, mB⟩ := h
  have hbw : binSelectWords w B = 12 + wordCount w (buildBinSelectData B).bits.length := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · rw [heq _ (by omega) (by omega)]; exact m5
  · rw [heq _ (by omega) (by omega)]; exact m6
  · rw [heq _ (by omega) (by omega)]; exact m7
  · rw [heq _ (by omega) (by omega)]; exact m8
  · rw [heq _ (by omega) (by omega)]; exact m9
  · rw [heq _ (by omega) (by omega)]; exact m10
  · rw [heq _ (by omega) (by omega)]; exact m11
  · rw [bitsAt_iff] at mB ⊢; intro q hq; rw [heq _ (by omega) (by omega)]; exact mB q hq

/- Register indices for `binSelect1Code` (`Fin 24`). -/
namespace BinSelectReg
/-- Input: base word address of `BinSelectAt`. -/
abbrev base : Fin 24 := 0
/-- Input: 0-based rank `k < B.count true`. -/
abbrev rk : Fin 24 := 1
/-- Output: `bitSelect1 B k`. -/
abbrev out : Fin 24 := 2
/-- Scratch: `g = k / S₁` or `m = r₁ / S₂`. -/
abbrev r1 : Fin 24 := 3
/-- Scratch: `r₁ = k % S₁` or `rem = r₁ % S₂`. -/
abbrev rrem : Fin 24 := 4
/-- Scratch: `startG`. -/
abbrev rStartG : Fin 24 := 5
/-- Scratch: `flagG` or `flagM`. -/
abbrev rFlag : Fin 24 := 6
/-- Scratch: `ptr1G` or `relStart`. -/
abbrev rPtr1 : Fin 24 := 7
/-- Scratch: `ptr2G`. -/
abbrev rPtr2 : Fin 24 := 8
/-- Scratch: `4 * g` or `3 * miniIdx`. -/
abbrev rIdx : Fin 24 := 9
/-- Scratch: `wN` or `wMini`. -/
abbrev rW : Fin 24 := 10
/-- Scratch: `offSuper` / `offMiniDir`. -/
abbrev rOff : Fin 24 := 11
/-- Scratch: general temp 1. -/
abbrev t1 : Fin 24 := 12
/-- Scratch: general temp 2 (also holds constant `1` for branch). -/
abbrev t2 : Fin 24 := 13
/-- Injective register map embedding `ReadBitsReg` (`Fin 10`) into registers `14..23`. -/
def subMap : Fin 10 → Fin 24 := fun k ↦ ⟨14 + k.val, by omega⟩
/-- `subMap` is injective. -/
theorem subMap_injective : Function.Injective subMap := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp only [subMap] at this
  omega
/-- Sub-register for `readBitsCode` base (`14`). -/
abbrev sBase : Fin 24 := subMap ReadBitsReg.base
/-- Sub-register for `readBitsCode` bit position (`15`). -/
abbrev sPos : Fin 24 := subMap ReadBitsReg.pos
/-- Sub-register for `readBitsCode` bit width (`16`). -/
abbrev sLen : Fin 24 := subMap ReadBitsReg.len
/-- Sub-register for `readBitsCode` output (`17`). -/
abbrev sOut : Fin 24 := subMap ReadBitsReg.out
end BinSelectReg

/-- First half of `binSelectSuperDirCode`: `init` + first 2 superblock reads (`x → x5`). -/
private def binSelectSuperDirA : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let init : Code .standard 24 := ram[
    t1 ← #12; sBase ← base + t1; t1 ← #2; t1 ← base + t1; t1 ← *t1;
    r1 ← rk / t1; rrem ← rk % t1; t1 ← #4; rIdx ← r1 * t1; t2 ← base + t1; rW ← *t2;
    t1 ← #7; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rIdx * rW; sPos ← rOff + sPos]
  let stepFlagG : Code .standard 24 := ram[rStartG ← sOut; sPos ← sPos + rW]
  let stepPtr1G : Code .standard 24 := ram[rFlag ← sOut; sPos ← sPos + rW]
  .seq init (.seq callRead (.seq stepFlagG (.seq callRead stepPtr1G)))

/-- Second half of `binSelectSuperDirCode`: last 2 superblock reads (`x5 → x9`). -/
private def binSelectSuperDirB : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let stepPtr2G : Code .standard 24 := ram[rPtr1 ← sOut; sPos ← sPos + rW]
  let savePtr2G : Code .standard 24 := ram[rPtr2 ← sOut; t2 ← #1]
  .seq callRead (.seq stepPtr2G (.seq callRead savePtr2G))

/-- Sub-program reading the 4 superblock directory entries (`x → x9`). -/
private def binSelectSuperDirCode : Code .standard 24 :=
  .seq binSelectSuperDirA binSelectSuperDirB

/-- Sub-program reading the 3 mini-block directory entries (`x9 → x16`). -/
private def binSelectMiniDirCode : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let shortSuperPrep : Code .standard 24 := ram[
    t1 ← #3; t1 ← base + t1; t1 ← *t1; r1 ← rrem / t1; rrem ← rrem % t1;
    t1 ← #1; t1 ← base + t1; t1 ← *t1; rIdx ← rPtr1 * t1; rIdx ← rIdx + r1;
    t1 ← #3; rIdx ← rIdx * t1; t1 ← #5; t1 ← base + t1; rW ← *t1;
    t1 ← #9; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rIdx * rW; sPos ← rOff + sPos]
  let stepFlagM : Code .standard 24 := ram[rPtr1 ← sOut; sPos ← sPos + rW]
  let stepLocPtr : Code .standard 24 := ram[rFlag ← sOut; sPos ← sPos + rW]
  let saveLocPtr : Code .standard 24 := ram[rIdx ← sOut; t2 ← #1]
  .seq shortSuperPrep (.seq callRead (.seq stepFlagM (.seq callRead
    (.seq stepLocPtr (.seq callRead saveLocPtr)))))

/-- Sub-program for the Four-Russians short-mini-block branch of `binSelect1Code`. -/
private def binSelectShortMiniCode : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let shortMiniWordPrep : Code .standard 24 := ram[t1 ← *base; sLen ← t1; sPos ← rStartG + rPtr1]
  let shortMiniFRPrep : Code .standard 24 := ram[
    t1 ← *base; sPos ← sOut * t1; sPos ← sPos + rrem;
    t1 ← #6; t1 ← base + t1; rW ← *t1; t1 ← #11; t1 ← base + t1; rOff ← *t1;
    sLen ← rW; sPos ← sPos * rW; sPos ← rOff + sPos]
  let shortMiniFinish : Code .standard 24 := ram[t1 ← rStartG + rPtr1; out ← t1 + sOut]
  .seq shortMiniWordPrep (.seq callRead (.seq shortMiniFRPrep (.seq callRead shortMiniFinish)))

/-- Sub-program for the short-superblock branch of `binSelect1Code`. -/
private def binSelectShortSuperCode : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let longMiniPrep : Code .standard 24 := ram[
    t1 ← #10; t1 ← base + t1; rOff ← *t1; sLen ← rW;
    sPos ← rPtr2 + rIdx; sPos ← sPos + rrem; sPos ← sPos * rW; sPos ← rOff + sPos]
  let longMiniFinish : Code .standard 24 := ram[out ← rStartG + sOut]
  let longMiniBranch : Code .standard 24 := .seq longMiniPrep (.seq callRead longMiniFinish)
  .seq binSelectMiniDirCode
    (.branch (.eq rFlag t2) longMiniBranch binSelectShortMiniCode)

/-- Fixed `Cslib.WordRAM` program computing `bitSelect1 B k` from a `BinSelectAt` layout in
at most `250` Word-RAM instructions (worst-case `O(1)` time, zero loops, zero memory writes). -/
def binSelect1Code : Code .standard 24 :=
  open BinSelectReg in
  let callRead : Code .standard 24 := readBitsCode.rename subMap
  let longSuperPrep : Code .standard 24 := ram[
    t1 ← #8; t1 ← base + t1; rOff ← *t1; sLen ← rW;
    sPos ← rPtr1 + rrem; sPos ← sPos * rW; sPos ← rOff + sPos]
  let longSuperFinish : Code .standard 24 := ram[out ← sOut]
  let longSuperBranch : Code .standard 24 := .seq longSuperPrep (.seq callRead longSuperFinish)
  .seq binSelectSuperDirCode
    (.branch (.eq rFlag t2) longSuperBranch binSelectShortSuperCode)

/-! ### Plain-`ℕ` Micro-Phase Helpers for `binSelect1Code` -/

private lemma bs_init {w addr k S1 wN oS bound : ℕ} {x : Data 24}
    (hbound : bound < 2 ^ w) (_hS1 : 1 ≤ S1) (hwN : 1 ≤ wN)
    (h1 : addr + 12 ≤ bound) (h2 : k ≤ bound) (h3 : oS + 4 * (k / S1) * wN ≤ bound)
    (hbase : x.regs BinSelectReg.base = addr) (hrk : x.regs BinSelectReg.rk = k)
    (hm2 : x.mem (addr + 2) = S1) (hm4 : x.mem (addr + 4) = wN) (hm7 : x.mem (addr + 7) = oS) :
    ∃ x1, ExecWithin w (open BinSelectReg in ram[
        t1 ← #12; sBase ← base + t1; t1 ← #2; t1 ← base + t1; t1 ← *t1;
        r1 ← rk / t1; rrem ← rk % t1; t1 ← #4; rIdx ← r1 * t1; t2 ← base + t1; rW ← *t2;
        t1 ← #7; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rIdx * rW; sPos ← rOff + sPos])
        x x1 17 ∧
      x1.regs BinSelectReg.base = addr ∧ x1.regs BinSelectReg.rk = k ∧
      x1.regs BinSelectReg.rrem = k % S1 ∧ x1.regs BinSelectReg.rW = wN ∧
      x1.regs BinSelectReg.sBase = addr + 12 ∧ x1.regs BinSelectReg.sLen = wN ∧
      x1.regs BinSelectReg.sPos = oS + 4 * (k / S1) * wN ∧ x1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have h4eq : k / S1 * 4 * wN = 4 * (k / S1) * wN := by ring
  have hle : k / S1 * 4 ≤ k / S1 * 4 * wN := Nat.le_mul_of_pos_right _ hwN
  wram_exec [hbase, hrk, hm2, hm4, hm7, hfit 12 (by omega), hfit 2 (by omega), hfit 4 (by omega),
    hfit 7 (by omega), hfit (addr + 12) h1, hfit (addr + 2) (by omega), hfit (addr + 4) (by omega),
    hfit (addr + 7) (by omega), hfit (k / S1) (le_trans (Nat.div_le_self _ _) h2),
    hfit (k % S1) (le_trans (Nat.mod_le _ _) h2), hfit (k / S1 * 4) (by omega),
    hfit (k / S1 * 4 * wN) (by omega), hfit (oS + k / S1 * 4 * wN) (by omega)]
  wram_simp [hbase, hrk]
  rw [h4eq]

private lemma bs_adv {w pos rw val bound : ℕ} {dst : Fin 24} {u : Data 24}
    (hdst : dst.val < 14) (hdst_rw : dst ≠ BinSelectReg.rW)
    (hbound : bound < 2 ^ w) (hpos : pos + rw ≤ bound)
    (hsOut : u.regs BinSelectReg.sOut = val) (hsPos : u.regs BinSelectReg.sPos = pos)
    (hrW : u.regs BinSelectReg.rW = rw) :
    ∃ v, ExecWithin w (open BinSelectReg in
        (ram[dst ← sOut; sPos ← sPos + rW] : Code .standard 24)) u v 2 ∧
      v.regs dst = val ∧ v.regs BinSelectReg.sPos = pos + rw ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = u.regs BinSelectReg.sLen ∧
      (∀ r : Fin 24, r.val < 14 → r ≠ dst → v.regs r = u.regs r) ∧ v.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf : Fits w (pos + rw) := by change pos + rw < 2 ^ w; omega
  have hne_sp : dst ≠ BinSelectReg.sPos := by
    intro h; have := congrArg Fin.val h; dsimp [BinSelectReg.sPos, BinSelectReg.subMap] at this
    omega
  have hne_sb : dst ≠ BinSelectReg.sBase := by
    intro h; have := congrArg Fin.val h; dsimp [BinSelectReg.sBase, BinSelectReg.subMap] at this
    omega
  have hne_sl : dst ≠ BinSelectReg.sLen := by
    intro h; have := congrArg Fin.val h; dsimp [BinSelectReg.sLen, BinSelectReg.subMap] at this
    omega
  wram_exec [hsOut, hsPos, hrW, hf, hne_sp.symm, hdst_rw.symm]
  refine ⟨?_, by wram_simp [hne_sp.symm, hdst_rw.symm], ?_, ?_, ?_, rfl⟩
  · rw [Data.set_regs_of_ne hne_sp, Data.set_regs_self]
  · rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hne_sb.symm]
  · rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hne_sl.symm]
  · intro r hr hne
    have hne' : r ≠ BinSelectReg.sPos := by
      intro h; have := congrArg Fin.val h; dsimp [BinSelectReg.sPos, BinSelectReg.subMap] at this
      omega
    rw [Data.set_regs_of_ne hne', Data.set_regs_of_ne hne]

private lemma bs_save1 {w val bound : ℕ} {dst : Fin 24} {u : Data 24}
    (hdst : dst ≠ BinSelectReg.t2) (hdst_lt : dst.val < 14)
    (hbound : bound < 2 ^ w) (h1 : 1 ≤ bound)
    (hsOut : u.regs BinSelectReg.sOut = val) :
    ∃ v, ExecWithin w (open BinSelectReg in (ram[dst ← sOut; t2 ← #1] : Code .standard 24)) u v 2 ∧
      v.regs dst = val ∧ v.regs BinSelectReg.t2 = 1 ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      (∀ r : Fin 24, r.val < 14 → r ≠ dst → r ≠ BinSelectReg.t2 → v.regs r = u.regs r) ∧
      v.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := by change 1 < 2 ^ w; omega
  have hne_sb : dst ≠ BinSelectReg.sBase := by
    intro h; have := congrArg Fin.val h; dsimp [BinSelectReg.sBase, BinSelectReg.subMap] at this
    omega
  wram_exec [hsOut, hf1]
  refine ⟨?_, by wram_simp, ?_, ?_, rfl⟩
  · rw [Data.set_regs_of_ne hdst, Data.set_regs_self]
  · rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hne_sb.symm]
  · intro r _ hnd hnt2
    rw [Data.set_regs_of_ne hnt2, Data.set_regs_of_ne hnd]

private lemma bs_longSuperPrep {w addr wN ptr1 rem1 oLS bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (hwN : 1 ≤ wN) (h1 : addr + 12 ≤ bound)
    (h2 : oLS + (ptr1 + rem1) * wN ≤ bound)
    (hbase : u.regs BinSelectReg.base = addr) (hrW : u.regs BinSelectReg.rW = wN)
    (hrPtr1 : u.regs BinSelectReg.rPtr1 = ptr1) (hrrem : u.regs BinSelectReg.rrem = rem1)
    (hm8 : u.mem (addr + 8) = oLS) :
    ∃ v, ExecWithin w (open BinSelectReg in ram[
        t1 ← #8; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rPtr1 + rrem;
        sPos ← sPos * rW; sPos ← rOff + sPos]) u v 7 ∧
      v.regs BinSelectReg.base = addr ∧ v.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = wN ∧
      v.regs BinSelectReg.sPos = oLS + (ptr1 + rem1) * wN ∧ v.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf8 : Fits w 8 := hfit 8 (by omega)
  have hfb8 : Fits w (addr + 8) := hfit _ (by omega)
  have hfs : Fits w (ptr1 + rem1) := hfit _ (by
    have := Nat.le_mul_of_pos_right (ptr1 + rem1) hwN; omega)
  have hfm : Fits w ((ptr1 + rem1) * wN) := hfit _ (by omega)
  have hfp : Fits w (oLS + (ptr1 + rem1) * wN) := hfit _ h2
  wram_exec [hbase, hrW, hrPtr1, hrrem, hm8, hf8, hfb8, hfs, hfm, hfp]
  wram_simp [hbase]

private lemma bs_shortSuperPrep {w addr rem1 ptr1 L S2 wM oMD bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (hwM : 1 ≤ wM) (h1 : addr + 12 ≤ bound) (h2 : rem1 ≤ bound)
    (h3 : oMD + 3 * (ptr1 * L + rem1 / S2) * wM ≤ bound)
    (hbase : u.regs BinSelectReg.base = addr) (hrrem : u.regs BinSelectReg.rrem = rem1)
    (hrPtr1 : u.regs BinSelectReg.rPtr1 = ptr1)
    (hm1 : u.mem (addr + 1) = L) (hm3 : u.mem (addr + 3) = S2)
    (hm5 : u.mem (addr + 5) = wM) (hm9 : u.mem (addr + 9) = oMD) :
    ∃ v, ExecWithin w (open BinSelectReg in ram[
        t1 ← #3; t1 ← base + t1; t1 ← *t1; r1 ← rrem / t1; rrem ← rrem % t1;
        t1 ← #1; t1 ← base + t1; t1 ← *t1; rIdx ← rPtr1 * t1; rIdx ← rIdx + r1;
        t1 ← #3; rIdx ← rIdx * t1; t1 ← #5; t1 ← base + t1; rW ← *t1;
        t1 ← #9; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rIdx * rW;
        sPos ← rOff + sPos]) u v 21 ∧
      v.regs BinSelectReg.base = addr ∧ v.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧
      v.regs BinSelectReg.rrem = rem1 % S2 ∧
      v.regs BinSelectReg.rStartG = u.regs BinSelectReg.rStartG ∧
      v.regs BinSelectReg.rPtr2 = u.regs BinSelectReg.rPtr2 ∧
      v.regs BinSelectReg.rW = wM ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = wM ∧
      v.regs BinSelectReg.sPos = oMD + 3 * (ptr1 * L + rem1 / S2) * wM ∧ v.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 := hfit 1 (by omega); have hf3 := hfit 3 (by omega)
  have hf5 := hfit 5 (by omega); have hf9 := hfit 9 (by omega)
  have hfb1 := hfit (addr + 1) (by omega); have hfb3 := hfit (addr + 3) (by omega)
  have hfb5 := hfit (addr + 5) (by omega); have hfb9 := hfit (addr + 9) (by omega)
  have hfm := hfit (rem1 / S2) (le_trans (Nat.div_le_self _ _) h2)
  have hfrem := hfit (rem1 % S2) (le_trans (Nat.mod_le _ _) h2)
  set mi := ptr1 * L + rem1 / S2
  have h3eq : mi * 3 * wM = 3 * mi * wM := by ring
  have hmi_le : mi ≤ 3 * mi * wM := by nlinarith
  have hfpL : Fits w (ptr1 * L) := hfit _ (by have : ptr1 * L ≤ mi := Nat.le_add_right _ _; omega)
  have hfmi : Fits w mi := hfit _ (by omega)
  have hf3m : Fits w (mi * 3) := hfit _ (by
    have := Nat.le_mul_of_pos_right (mi * 3) hwM; omega)
  have hf3mw : Fits w (mi * 3 * wM) := hfit _ (by omega)
  have hfpos : Fits w (oMD + mi * 3 * wM) := hfit _ (by omega)
  wram_exec [hbase, hrrem, hrPtr1, hm1, hm3, hm5, hm9,
    hf1, hf3, hf5, hf9, hfb1, hfb3, hfb5, hfb9, hfm, hfrem, hfpL, hfmi, hf3m, hf3mw, hfpos]
  wram_simp [hbase]
  rw [h3eq]

private lemma bs_longMiniPrep {w addr wM ptr2 loc rem oLM bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (hwM : 1 ≤ wM) (h1 : addr + 12 ≤ bound)
    (h2 : oLM + (ptr2 + loc + rem) * wM ≤ bound)
    (hbase : u.regs BinSelectReg.base = addr) (hrW : u.regs BinSelectReg.rW = wM)
    (hrPtr2 : u.regs BinSelectReg.rPtr2 = ptr2) (hrIdx : u.regs BinSelectReg.rIdx = loc)
    (hrrem : u.regs BinSelectReg.rrem = rem) (hm10 : u.mem (addr + 10) = oLM) :
    ∃ v, ExecWithin w (open BinSelectReg in ram[
        t1 ← #10; t1 ← base + t1; rOff ← *t1; sLen ← rW; sPos ← rPtr2 + rIdx;
        sPos ← sPos + rrem; sPos ← sPos * rW; sPos ← rOff + sPos]) u v 8 ∧
      v.regs BinSelectReg.base = addr ∧ v.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧
      v.regs BinSelectReg.rStartG = u.regs BinSelectReg.rStartG ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = wM ∧
      v.regs BinSelectReg.sPos = oLM + (ptr2 + loc + rem) * wM ∧ v.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf10 : Fits w 10 := hfit 10 (by omega)
  have hfb10 : Fits w (addr + 10) := hfit _ (by omega)
  have hf_b : Fits w (ptr2 + loc + rem) := hfit _ (by
    have := Nat.le_mul_of_pos_right (ptr2 + loc + rem) hwM; omega)
  have hf_a : Fits w (ptr2 + loc) := hfit _ (by
    have := Nat.le_mul_of_pos_right (ptr2 + loc + rem) hwM; omega)
  have hf_c : Fits w ((ptr2 + loc + rem) * wM) := hfit _ (by omega)
  have hf_d : Fits w (oLM + (ptr2 + loc + rem) * wM) := hfit _ h2
  wram_exec [hbase, hrW, hrPtr2, hrIdx, hrrem, hm10, hf10, hfb10, hf_a, hf_b, hf_c, hf_d]
  wram_simp [hbase]

private lemma bs_shortMiniWordPrep {w addr b startG rel bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (h1 : startG + rel ≤ bound)
    (hbase : u.regs BinSelectReg.base = addr)
    (hrStartG : u.regs BinSelectReg.rStartG = startG)
    (hrPtr1 : u.regs BinSelectReg.rPtr1 = rel) (hm0 : u.mem addr = b) :
    ∃ v, ExecWithin w (open BinSelectReg in ram[t1 ← *base; sLen ← t1; sPos ← rStartG + rPtr1])
        u v 3 ∧
      v.regs BinSelectReg.base = addr ∧ v.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧
      v.regs BinSelectReg.rrem = u.regs BinSelectReg.rrem ∧
      v.regs BinSelectReg.rStartG = startG ∧ v.regs BinSelectReg.rPtr1 = rel ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = b ∧ v.regs BinSelectReg.sPos = startG + rel ∧ v.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf : Fits w (startG + rel) := by change startG + rel < 2 ^ w; omega
  wram_exec [hbase, hrStartG, hrPtr1, hm0, hf]
  wram_simp [hbase, hrStartG, hrPtr1]

private lemma bs_shortMiniFRPrep {w addr b word rem wB oFR bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (hwB : 1 ≤ wB) (h1 : addr + 12 ≤ bound)
    (h2 : oFR + (word * b + rem) * wB ≤ bound)
    (hbase : u.regs BinSelectReg.base = addr) (hsOut : u.regs BinSelectReg.sOut = word)
    (hrrem : u.regs BinSelectReg.rrem = rem)
    (hm0 : u.mem addr = b) (hm6 : u.mem (addr + 6) = wB) (hm11 : u.mem (addr + 11) = oFR) :
    ∃ v, ExecWithin w (open BinSelectReg in ram[
        t1 ← *base; sPos ← sOut * t1; sPos ← sPos + rrem;
        t1 ← #6; t1 ← base + t1; rW ← *t1; t1 ← #11; t1 ← base + t1; rOff ← *t1;
        sLen ← rW; sPos ← sPos * rW; sPos ← rOff + sPos]) u v 12 ∧
      v.regs BinSelectReg.base = addr ∧ v.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧
      v.regs BinSelectReg.rStartG = u.regs BinSelectReg.rStartG ∧
      v.regs BinSelectReg.rPtr1 = u.regs BinSelectReg.rPtr1 ∧
      v.regs BinSelectReg.sBase = u.regs BinSelectReg.sBase ∧
      v.regs BinSelectReg.sLen = wB ∧
      v.regs BinSelectReg.sPos = oFR + (word * b + rem) * wB ∧ v.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf6 : Fits w 6 := hfit 6 (by omega)
  have hf11 : Fits w 11 := hfit 11 (by omega)
  have hfb6 : Fits w (addr + 6) := hfit _ (by omega)
  have hfb11 : Fits w (addr + 11) := hfit _ (by omega)
  have hfw2 : Fits w (word * b + rem) := hfit _ (by
    have := Nat.le_mul_of_pos_right (word * b + rem) hwB; omega)
  have hfw1 : Fits w (word * b) := hfit _ (by
    have := Nat.le_mul_of_pos_right (word * b + rem) hwB; omega)
  have hfw3 : Fits w ((word * b + rem) * wB) := hfit _ (by omega)
  have hfw4 : Fits w (oFR + (word * b + rem) * wB) := hfit _ h2
  wram_exec [hbase, hsOut, hrrem, hm0, hm6, hm11, hf6, hf11, hfb6, hfb11, hfw1, hfw2, hfw3, hfw4]
  wram_simp [hbase]

private lemma bs_outCopy {w val : ℕ} {u : Data 24} (hsOut : u.regs BinSelectReg.sOut = val) :
    ∃ y, ExecWithin w (open BinSelectReg in (ram[out ← sOut] : Code .standard 24)) u y 1 ∧
      y.regs BinSelectReg.out = val ∧ y.regs BinSelectReg.base = u.regs BinSelectReg.base ∧
      y.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧ y.mem = u.mem := by
  refine WP.exists_execWithin ?_; wram_exec [hsOut]; wram_simp

private lemma bs_outAdd1 {w startG off bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (h1 : startG + off ≤ bound)
    (hrStartG : u.regs BinSelectReg.rStartG = startG) (hsOut : u.regs BinSelectReg.sOut = off) :
    ∃ y, ExecWithin w (open BinSelectReg in (ram[out ← rStartG + sOut] : Code .standard 24))
        u y 1 ∧
      y.regs BinSelectReg.out = startG + off ∧
      y.regs BinSelectReg.base = u.regs BinSelectReg.base ∧
      y.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧ y.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf : Fits w (startG + off) := by change startG + off < 2 ^ w; omega
  wram_exec [hrStartG, hsOut, hf]; wram_simp

private lemma bs_outAdd2 {w startG rel off bound : ℕ} {u : Data 24}
    (hbound : bound < 2 ^ w) (h1 : startG + rel + off ≤ bound)
    (hrStartG : u.regs BinSelectReg.rStartG = startG)
    (hrPtr1 : u.regs BinSelectReg.rPtr1 = rel) (hsOut : u.regs BinSelectReg.sOut = off) :
    ∃ y, ExecWithin w (open BinSelectReg in
        (ram[t1 ← rStartG + rPtr1; out ← t1 + sOut] : Code .standard 24)) u y 2 ∧
      y.regs BinSelectReg.out = startG + rel + off ∧
      y.regs BinSelectReg.base = u.regs BinSelectReg.base ∧
      y.regs BinSelectReg.rk = u.regs BinSelectReg.rk ∧ y.mem = u.mem := by
  refine WP.exists_execWithin ?_
  have hf1 : Fits w (startG + rel) := by change startG + rel < 2 ^ w; omega
  have hf2 : Fits w (startG + rel + off) := by change startG + rel + off < 2 ^ w; omega
  wram_exec [hrStartG, hrPtr1, hsOut, hf1, hf2]; wram_simp

private lemma mul_add_le_of_lt {i n c : ℕ} (h : i < n) : i * c + c ≤ n * c := by
  have := Nat.mul_le_mul_right c h; rwa [Nat.succ_mul] at this

private lemma bs_read_arrays (B : List Bool) :
    let D := buildBinSelectData B
    let wN := bitWidth B.length
    let wM := bitWidth (selT1 B.length)
    let wB := bitWidth (selB B.length)
    D.rawPadded.length = B.length + selB B.length ∧
    D.bits.length = binSelectOffFR B + D.frSelect.length * wB ∧
    B.length + selB B.length ≤ D.bits.length ∧
    (∀ idx (hidx : idx < D.superDir.length),
      binSelectOffSuper B + idx * wN + wN ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (binSelectOffSuper B + idx * wN)).take wN) = D.superDir[idx]'hidx) ∧
    (∀ idx (hidx : idx < D.longSuperArr.length),
      binSelectOffLongSuper B + idx * wN + wN ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (binSelectOffLongSuper B + idx * wN)).take wN) =
        D.longSuperArr[idx]'hidx) ∧
    (∀ idx (hidx : idx < D.miniDir.length),
      binSelectOffMiniDir B + idx * wM + wM ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (binSelectOffMiniDir B + idx * wM)).take wM) =
        D.miniDir[idx]'hidx) ∧
    (∀ idx (hidx : idx < D.longMiniArr.length),
      binSelectOffLongMini B + idx * wM + wM ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (binSelectOffLongMini B + idx * wM)).take wM) =
        D.longMiniArr[idx]'hidx) ∧
    (∀ idx (hidx : idx < D.frSelect.length),
      binSelectOffFR B + idx * wB + wB ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (binSelectOffFR B + idx * wB)).take wB) = D.frSelect[idx]'hidx) := by
  dsimp only
  obtain ⟨hraw_eq, _, _, _, _, _, hbits_eq⟩ := buildBinSelectData_spec B
  have hraw_len : (buildBinSelectData B).rawPadded.length = B.length + selB B.length := by
    rw [hraw_eq]; simp
  have hbits_len : (buildBinSelectData B).bits.length =
      binSelectOffFR B + (buildBinSelectData B).frSelect.length * bitWidth (selB B.length) := by
    rw [hbits_eq]
    simp only [List.length_append, length_encodeArray, binSelectOffFR, binSelectOffLongMini,
      binSelectOffMiniDir, binSelectOffLongSuper, binSelectOffSuper]
  have hN_le : B.length + selB B.length ≤ (buildBinSelectData B).bits.length := by
    rw [hbits_len]; dsimp only [binSelectOffFR, binSelectOffLongMini, binSelectOffMiniDir,
      binSelectOffLongSuper, binSelectOffSuper]; rw [hraw_len]; omega
  refine ⟨hraw_len, hbits_len, hN_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    have hbd := mul_add_le_of_lt (c := bitWidth B.length) hidx
    have htot : binSelectOffSuper B + idx * bitWidth B.length + bitWidth B.length ≤
        (buildBinSelectData B).bits.length := by
      rw [hbits_len]; dsimp only [binSelectOffFR, binSelectOffLongMini, binSelectOffMiniDir,
        binSelectOffLongSuper]; omega
    refine ⟨htot, ?_⟩
    have hsp : (buildBinSelectData B).bits = (buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        (encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
          encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
          encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr ++
          encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect) := by
      rw [hbits_eq]; simp only [List.append_assoc]
    rw [hsp, show binSelectOffSuper B = (buildBinSelectData B).rawPadded.length from rfl,
      slice_append_middle _ _ _ (by rw [length_encodeArray]; exact hbd),
      bitsToNat_slice_encodeArray _ _ idx hidx]
    exact Nat.mod_eq_of_lt (superDir_entry_lt hidx)
  · intro idx hidx
    have hbd := mul_add_le_of_lt (c := bitWidth B.length) hidx
    have htot : binSelectOffLongSuper B + idx * bitWidth B.length + bitWidth B.length ≤
        (buildBinSelectData B).bits.length := by
      rw [hbits_len]; dsimp only [binSelectOffFR, binSelectOffLongMini, binSelectOffMiniDir]; omega
    refine ⟨htot, ?_⟩
    have hsp : (buildBinSelectData B).bits = ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir) ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
        (encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
          encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr ++
          encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect) := by
      rw [hbits_eq]; simp only [List.append_assoc]
    have hpre : ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir).length =
        binSelectOffLongSuper B := by
      simp only [List.length_append, length_encodeArray, binSelectOffLongSuper, binSelectOffSuper]
    rw [hsp, ← hpre, slice_append_middle _ _ _ (by rw [length_encodeArray]; exact hbd),
      bitsToNat_slice_encodeArray _ _ idx hidx]
    exact Nat.mod_eq_of_lt (longSuperArr_entry_lt hidx)
  · intro idx hidx
    have hbd := mul_add_le_of_lt (c := bitWidth (selT1 B.length)) hidx
    have htot : binSelectOffMiniDir B + idx * bitWidth (selT1 B.length) +
        bitWidth (selT1 B.length) ≤ (buildBinSelectData B).bits.length := by
      rw [hbits_len]; dsimp only [binSelectOffFR, binSelectOffLongMini]; omega
    refine ⟨htot, ?_⟩
    have hsp : (buildBinSelectData B).bits = ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr) ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
        (encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr ++
          encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect) := by
      rw [hbits_eq]; simp only [List.append_assoc]
    have hpre : ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr).length =
        binSelectOffMiniDir B := by
      simp only [List.length_append, length_encodeArray, binSelectOffMiniDir,
        binSelectOffLongSuper, binSelectOffSuper]
    rw [hsp, ← hpre, slice_append_middle _ _ _ (by rw [length_encodeArray]; exact hbd),
      bitsToNat_slice_encodeArray _ _ idx hidx]
    exact Nat.mod_eq_of_lt (miniDir_entry_lt hidx)
  · intro idx hidx
    have hbd := mul_add_le_of_lt (c := bitWidth (selT1 B.length)) hidx
    have htot : binSelectOffLongMini B + idx * bitWidth (selT1 B.length) +
        bitWidth (selT1 B.length) ≤ (buildBinSelectData B).bits.length := by
      rw [hbits_len]; dsimp only [binSelectOffFR]; omega
    refine ⟨htot, ?_⟩
    have hsp : (buildBinSelectData B).bits = ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir) ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr ++
        encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect := by
      rw [hbits_eq]
    have hpre : ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir).length =
        binSelectOffLongMini B := by
      simp only [List.length_append, length_encodeArray, binSelectOffLongMini,
        binSelectOffMiniDir, binSelectOffLongSuper, binSelectOffSuper]
    rw [hsp, ← hpre, slice_append_middle _ _ _ (by rw [length_encodeArray]; exact hbd),
      bitsToNat_slice_encodeArray _ _ idx hidx]
    exact Nat.mod_eq_of_lt (longMiniArr_entry_lt hidx)
  · intro idx hidx
    have hbd := mul_add_le_of_lt (c := bitWidth (selB B.length)) hidx
    have htot : binSelectOffFR B + idx * bitWidth (selB B.length) + bitWidth (selB B.length) ≤
        (buildBinSelectData B).bits.length := by rw [hbits_len]; omega
    refine ⟨htot, ?_⟩
    have hsp : (buildBinSelectData B).bits = ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr) ++
        encodeArray (bitWidth (selB B.length)) (buildBinSelectData B).frSelect ++ [] := by
      rw [hbits_eq]; simp only [List.append_assoc, List.append_nil]
    have hpre : ((buildBinSelectData B).rawPadded ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).superDir ++
        encodeArray (bitWidth B.length) (buildBinSelectData B).longSuperArr ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).miniDir ++
        encodeArray (bitWidth (selT1 B.length)) (buildBinSelectData B).longMiniArr).length =
        binSelectOffFR B := by
      simp only [List.length_append, length_encodeArray, binSelectOffFR, binSelectOffLongMini,
        binSelectOffMiniDir, binSelectOffLongSuper, binSelectOffSuper]
    rw [hsp, ← hpre, slice_append_middle _ _ _ (by rw [length_encodeArray]; exact hbd),
      bitsToNat_slice_encodeArray _ _ idx hidx]
    exact Nat.mod_eq_of_lt (frSelect_entry_lt hidx)

private lemma getElem_flatMap_range_of_eq {α : Type*} (f : ℕ → List α) {n i r off : ℕ}
    (hi : i < n) (hr : r < (f i).length)
    (hoff : ((List.range i).map fun j ↦ (f j).length).sum = off) :
    ∃ h : off + r < ((List.range n).flatMap f).length,
      ((List.range n).flatMap f)[off + r]'h = (f i)[r]'hr := by
  subst hoff
  have h := getElem_flatMap_range f hi hr
  exact ⟨h.1, h.2⟩

private lemma bs_callRead_exec {w addr : ℕ} {B : List Bool} {mem0 : ℕ → ℕ}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hbitsAt : BitsAt (addr + 12) w (buildBinSelectData B).bits mem0)
    (u : Data 24) (pos len : ℕ)
    (hlp : 1 ≤ len) (hlt : len < w) (hbd : pos + len ≤ (buildBinSelectData B).bits.length)
    (hmem : u.mem = mem0) (hsb : u.regs BinSelectReg.sBase = addr + 12)
    (hsp : u.regs BinSelectReg.sPos = pos) (hsl : u.regs BinSelectReg.sLen = len) :
    ∃ v, ExecWithin w (readBitsCode.rename BinSelectReg.subMap) u v 18 ∧
      v.regs BinSelectReg.sOut = bitsToNat (((buildBinSelectData B).bits.drop pos).take len) ∧
      v.regs BinSelectReg.sBase = addr + 12 ∧ v.regs BinSelectReg.sPos = pos ∧
      v.regs BinSelectReg.sLen = len ∧
      (∀ r : Fin 24, r.val < 14 → v.regs r = u.regs r) ∧ v.mem = mem0 := by
  have hbound : addr + (buildBinSelectData B).bits.length + 32 < 2 ^ w := hbits_fit
  have hfit_addr : Fits w (addr + 12 + wordCount w (buildBinSelectData B).bits.length) := by
    have hwc := wordCount_le (nBits := (buildBinSelectData B).bits.length) (by omega : 1 ≤ w)
    change _ < 2 ^ w; omega
  have hfit_pos : Fits w (pos + len) := by change pos + len < 2 ^ w; omega
  rcases readBitsCode_exec (w := w) (base := addr + 12) (pos := pos) (len := len)
      (bits := (buildBinSelectData B).bits) (x := u.comap BinSelectReg.subMap) (by omega) hlp hlt
      hbd (hmem ▸ hbitsAt) hfit_addr hfit_pos hsb hsp hsl with
    ⟨z, hz, hz_out, hz_b, hz_p, hz_l, hz_m⟩
  refine ⟨z.extend BinSelectReg.subMap u, hz.rename BinSelectReg.subMap_injective, ?_, ?_, ?_,
    ?_, ?_, hz_m.trans hmem⟩
  · dsimp only [Data.extend, BinSelectReg.sOut]
    rw [BinSelectReg.subMap_injective.extend_apply, hz_out]
  · dsimp only [Data.extend, BinSelectReg.sBase]
    rw [BinSelectReg.subMap_injective.extend_apply, hz_b]
  · dsimp only [Data.extend, BinSelectReg.sPos]
    rw [BinSelectReg.subMap_injective.extend_apply, hz_p]
  · dsimp only [Data.extend, BinSelectReg.sLen]
    rw [BinSelectReg.subMap_injective.extend_apply, hz_l]
  · intro r hr; dsimp only [Data.extend]; apply Function.extend_apply'
    rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp only [BinSelectReg.subMap] at this; omega

private lemma bs_shortMini_exec {w addr k vStartG vRel : ℕ} {B : List Bool} {x16 : Data 24}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwB_lt : bitWidth (selB B.length) < w) (hb_lt : selB B.length < w)
    (hk : k < B.count true) (hlayout : BinSelectAt addr w B x16.mem)
    (h16_base : x16.regs BinSelectReg.base = addr)
    (h16_rk : x16.regs BinSelectReg.rk = k)
    (h16_rrem : x16.regs BinSelectReg.rrem = k % selS1 B.length % selS2 B.length)
    (h16_rStartG : x16.regs BinSelectReg.rStartG = vStartG)
    (h16_rPtr1 : x16.regs BinSelectReg.rPtr1 = vRel)
    (h16_sBase : x16.regs BinSelectReg.sBase = addr + 12)
    (hlongM_f : isLongMini B (k / selS1 B.length) (k % selS1 B.length / selS2 B.length) = false)
    (hstartM_eq : vStartG + vRel =
      bitSelect1 B (k / selS1 B.length * selS1 B.length +
        k % selS1 B.length / selS2 B.length * selS2 B.length))
    (hlookup_short : vStartG + vRel + (buildBinSelectData B).frSelect.getD
        (bitsToNat (((buildBinSelectData B).rawPadded.drop (vStartG + vRel)).take
          (selB B.length)) * selB B.length + k % selS1 B.length % selS2 B.length) 0 =
        bitSelect1 B k) :
    ∃ y, ExecWithin w binSelectShortMiniCode x16 y 60 ∧
      y.regs BinSelectReg.out = bitSelect1 B k ∧
      y.regs BinSelectReg.base = addr ∧ y.regs BinSelectReg.rk = k ∧ y.mem = x16.mem := by
  set D := buildBinSelectData B
  set N := B.length
  set M := B.count true
  set b := selB N
  set S1 := selS1 N
  set S2 := selS2 N
  set wN := bitWidth N
  set wM := bitWidth (selT1 N)
  set wB := bitWidth b
  set oFR := binSelectOffFR B
  set g := k / S1
  set rem1 := k % S1
  set m := rem1 / S2
  set rem := rem1 % S2
  obtain ⟨hm0, _, _, _, _, _, hm6, _, _, _, _, hm11, hbitsAt⟩ := hlayout
  have ⟨_, _, hb_pos, hS2_pos, hS1_pos, _⟩ := selParams_pos N
  have hwB_pos : 1 ≤ wB := one_le_bitWidth b
  set bound := addr + D.bits.length + 32
  have hbound : bound < 2 ^ w := hbits_fit
  obtain ⟨_, _, _, _, _, hfr_len_eq, hbits_eq⟩ := buildBinSelectData_spec B
  obtain ⟨hraw_len, _, hN_le_bits, _, _, _, _, hread_fr⟩ := bs_read_arrays B
  have hN_le_D : N + b ≤ D.bits.length := hN_le_bits
  have hraw_len_D : D.rawPadded.length = N + b := hraw_len
  have hkg : g * S1 + rem1 = k := by
    dsimp only [g, rem1]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hmr : m * S2 + rem = rem1 := by
    dsimp only [m, rem]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hk0_lt : g * S1 + m * S2 < M := by omega
  have hstartM_lt : vStartG + vRel < N := by rw [hstartM_eq]; exact (bitSelect1_spec hk0_lt).1
  have hraw_pos : vStartG + vRel + b ≤ D.bits.length := by omega
  set word := bitsToNat ((D.rawPadded.drop (vStartG + vRel)).take b)
  have hraw_val : bitsToNat ((D.bits.drop (vStartG + vRel)).take b) = word := by
    have hsp : D.bits = [] ++ D.rawPadded ++
        (encodeArray wN D.superDir ++ encodeArray wN D.longSuperArr ++
          encodeArray wM D.miniDir ++ encodeArray wM D.longMiniArr ++
          encodeArray wB D.frSelect) := by rw [hbits_eq]; simp only [List.append_assoc]; rfl
    have hsl := slice_append_middle [] D.rawPadded
      (encodeArray wN D.superDir ++ encodeArray wN D.longSuperArr ++
        encodeArray wM D.miniDir ++ encodeArray wM D.longMiniArr ++
        encodeArray wB D.frSelect)
      (by omega : vStartG + vRel + b ≤ D.rawPadded.length)
    simp only [List.length_nil, Nat.zero_add] at hsl; rw [hsp, hsl]
  have hrem_lt_b : rem < b := by
    have hspan_lt : miniSpan B g m < b := miniSpan_lt_of_isLongMini_false hk0_lt hlongM_f
    have h3 : rem < S2 := Nat.mod_lt rem1 (by omega)
    have hpos_le : bitSelect1 B k ≤ bitSelect1 B (min (M - 1) (g * S1 + m * S2 + S2 - 1)) :=
      bitSelect1_mono (by omega) (by omega)
    have hsk : bitSelect1 B (g * S1 + m * S2 + rem) - bitSelect1 B (g * S1 + m * S2) < b := by
      change bitSelect1 B (min (M - 1) (g * S1 + m * S2 + S2 - 1)) -
        bitSelect1 B (g * S1 + m * S2) < b at hspan_lt
      rw [show g * S1 + m * S2 + rem = k by omega]; omega
    exact (bitSelect1_window_eq (B := B) (k0 := g * S1 + m * S2) (rem := rem) (b := b)
      rfl (by omega) hsk).1
  have hword_lt : word < 2 ^ b :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  have hfr_lt : word * b + rem < D.frSelect.length := by
    rw [show D.frSelect.length = 2 ^ b * b from hfr_len_eq]
    have h1 : (word + 1) * b ≤ 2 ^ b * b := Nat.mul_le_mul_right b hword_lt
    have h2 : (word + 1) * b = word * b + b := by ring
    omega
  have hfr_r := hread_fr (word * b + rem) hfr_lt
  have hfr_le : oFR + (word * b + rem) * wB + wB ≤ D.bits.length := hfr_r.1
  have hm0' : x16.mem addr = b := by simpa using hm0
  unfold binSelectShortMiniCode
  rcases bs_shortMiniWordPrep hbound (by omega) h16_base h16_rStartG h16_rPtr1 hm0' with
    ⟨x17, hx17, h17_base, h17_rk, h17_rrem, h17_rStartG, h17_rPtr1, h17_sBase,
      h17_sLen, h17_sPos, h17_mem⟩
  rw [h16_rk] at h17_rk; rw [h16_rrem] at h17_rrem; rw [h16_sBase] at h17_sBase
  rcases bs_callRead_exec hw hbits_fit hbitsAt x17 (vStartG + vRel) b hb_pos hb_lt hraw_pos
      h17_mem h17_sBase h17_sPos h17_sLen with
    ⟨x18, hx18, h18_out, h18_sBase, _, _, h18_keep, h18_mem⟩
  rw [hraw_val] at h18_out
  have h18_base := (h18_keep _ (by decide)).trans h17_base
  have h18_rk := (h18_keep _ (by decide)).trans h17_rk
  have h18_rrem := (h18_keep _ (by decide)).trans h17_rrem
  have h18_rStartG := (h18_keep _ (by decide)).trans h17_rStartG
  have h18_rPtr1 := (h18_keep _ (by decide)).trans h17_rPtr1
  have hm0_18 : x18.mem addr = b := by simpa [h18_mem] using hm0
  rcases bs_shortMiniFRPrep hbound hwB_pos (by omega) (by omega) h18_base h18_out h18_rrem
      hm0_18 (h18_mem ▸ hm6) (h18_mem ▸ hm11) with
    ⟨x19, hx19, h19_base, h19_rk, h19_rStartG, h19_rPtr1, h19_sBase,
      h19_sLen, h19_sPos, h19_mem⟩
  rw [h18_rk] at h19_rk; rw [h18_rStartG] at h19_rStartG; rw [h18_rPtr1] at h19_rPtr1
  rw [h18_sBase] at h19_sBase; rw [h18_mem] at h19_mem
  rcases bs_callRead_exec hw hbits_fit hbitsAt x19 (oFR + (word * b + rem) * wB) wB hwB_pos hwB_lt
      hfr_r.1 h19_mem h19_sBase h19_sPos h19_sLen with
    ⟨x20, hx20, h20_out, _, _, _, h20_keep, h20_mem⟩
  rw [hfr_r.2] at h20_out
  have hres_eq : vStartG + vRel + D.frSelect[word * b + rem]'hfr_lt = bitSelect1 B k := by
    rw [← hlookup_short, List.getD_eq_getElem?_getD]; simp [hfr_lt]
  have hres_le : vStartG + vRel + D.frSelect[word * b + rem]'hfr_lt ≤ bound := by
    rw [hres_eq]; have := (bitSelect1_spec hk).1; omega
  rcases bs_outAdd2 hbound hres_le ((h20_keep _ (by decide)).trans h19_rStartG)
      ((h20_keep _ (by decide)).trans h19_rPtr1) h20_out with
    ⟨y, hy, hy_out, hy_base, hy_rk, hy_mem⟩
  exact ⟨y, (hx17.seq (hx18.seq (hx19.seq (hx20.seq hy)))).mono (by decide),
    hy_out.trans hres_eq, hy_base.trans ((h20_keep _ (by decide)).trans h19_base),
    hy_rk.trans ((h20_keep _ (by decide)).trans h19_rk), hy_mem.trans h20_mem⟩

private lemma bs_miniDir_exec {w addr k vStartG vPtr1G vPtr2G : ℕ} {B : List Bool}
    {x9 : Data 24} (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwM_lt : bitWidth (selT1 B.length) < w)
    (hk : k < B.count true)
    (hlayout : BinSelectAt addr w B x9.mem)
    (h9_base : x9.regs BinSelectReg.base = addr)
    (h9_rk : x9.regs BinSelectReg.rk = k)
    (h9_rrem : x9.regs BinSelectReg.rrem = k % selS1 B.length)
    (h9_rStartG : x9.regs BinSelectReg.rStartG = vStartG)
    (h9_rPtr1 : x9.regs BinSelectReg.rPtr1 = vPtr1G)
    (h9_rPtr2 : x9.regs BinSelectReg.rPtr2 = vPtr2G)
    (h9_sBase : x9.regs BinSelectReg.sBase = addr + 12)
    (hmd0 : 3 * (vPtr1G * selL B.length + k % selS1 B.length / selS2 B.length) <
      (buildBinSelectData B).miniDir.length)
    (hmd1 : 3 * (vPtr1G * selL B.length + k % selS1 B.length / selS2 B.length) + 1 <
      (buildBinSelectData B).miniDir.length)
    (hmd2 : 3 * (vPtr1G * selL B.length + k % selS1 B.length / selS2 B.length) + 2 <
      (buildBinSelectData B).miniDir.length) :
    let D := buildBinSelectData B
    let miniIdx := vPtr1G * selL B.length + k % selS1 B.length / selS2 B.length
    ∃ x16, ExecWithin w binSelectMiniDirCode x9 x16 82 ∧
      x16.regs BinSelectReg.base = addr ∧
      x16.regs BinSelectReg.rk = k ∧
      x16.regs BinSelectReg.rrem = k % selS1 B.length % selS2 B.length ∧
      x16.regs BinSelectReg.rStartG = vStartG ∧
      x16.regs BinSelectReg.rPtr1 = D.miniDir[3 * miniIdx]'hmd0 ∧
      x16.regs BinSelectReg.rFlag = D.miniDir[3 * miniIdx + 1]'hmd1 ∧
      x16.regs BinSelectReg.rIdx = D.miniDir[3 * miniIdx + 2]'hmd2 ∧
      x16.regs BinSelectReg.rPtr2 = vPtr2G ∧
      x16.regs BinSelectReg.rW = bitWidth (selT1 B.length) ∧
      x16.regs BinSelectReg.t2 = 1 ∧
      x16.regs BinSelectReg.sBase = addr + 12 ∧
      x16.mem = x9.mem := by
  dsimp only
  set D := buildBinSelectData B
  set N := B.length
  set b := selB N
  set L := selL N
  set S1 := selS1 N
  set S2 := selS2 N
  set wM := bitWidth (selT1 N)
  set oMD := binSelectOffMiniDir B
  set rem1 := k % S1
  set miniIdx := vPtr1G * L + rem1 / S2
  have ⟨_, hm1, _, hm3, _, hm5, _, _, _, hm9, _, _, hbitsAt⟩ := hlayout
  have hwM_pos : 1 ≤ wM := one_le_bitWidth (selT1 N)
  set bound := addr + D.bits.length + 32
  have hbound : bound < 2 ^ w := hbits_fit
  obtain ⟨_, _, hN_le_bits, _, _, hread_miniDir, _, _⟩ := bs_read_arrays B
  have hN_le_D : N + b ≤ D.bits.length := hN_le_bits
  have hM_le_N : B.count true ≤ N := List.count_le_length
  have hmd_r0 := hread_miniDir (3 * miniIdx) hmd0
  have hmd_r1 := hread_miniDir (3 * miniIdx + 1) hmd1
  have hmd_r2 := hread_miniDir (3 * miniIdx + 2) hmd2
  have hmd0_le : oMD + 3 * miniIdx * wM + wM ≤ D.bits.length := hmd_r0.1
  have hmd1_le : oMD + (3 * miniIdx + 1) * wM + wM ≤ D.bits.length := hmd_r1.1
  have hmd2_le : oMD + (3 * miniIdx + 2) * wM + wM ≤ D.bits.length := hmd_r2.1
  have hpos_md1 : oMD + 3 * miniIdx * wM + wM = oMD + (3 * miniIdx + 1) * wM := by ring
  have hpos_md2 : oMD + (3 * miniIdx + 1) * wM + wM = oMD + (3 * miniIdx + 2) * wM := by ring
  have hrem1_le_b : rem1 ≤ bound := by have := Nat.mod_le k S1; omega
  unfold binSelectMiniDirCode
  rcases bs_shortSuperPrep hbound hwM_pos (by omega) hrem1_le_b
      (by change oMD + 3 * miniIdx * wM ≤ bound; omega)
      h9_base h9_rrem h9_rPtr1 hm1 hm3 hm5 hm9 with
    ⟨x10, hx10, h10_base, h10_rk, h10_rrem, h10_rStartG, h10_rPtr2, h10_rW,
      h10_sBase, h10_sLen, h10_sPos, h10_mem⟩
  rw [h9_rk] at h10_rk; rw [h9_rStartG] at h10_rStartG; rw [h9_rPtr2] at h10_rPtr2
  rw [h9_sBase] at h10_sBase
  rcases bs_callRead_exec hw hbits_fit hbitsAt x10 (oMD + 3 * miniIdx * wM) wM hwM_pos hwM_lt
      hmd_r0.1 h10_mem h10_sBase h10_sPos h10_sLen with
    ⟨x11, hx11, h11_out, h11_sBase, h11_sPos, h11_sLen, h11_keep, h11_mem⟩
  rw [hmd_r0.2] at h11_out
  rcases bs_adv (dst := BinSelectReg.rPtr1) (by decide) (by decide) hbound (by omega) h11_out
      h11_sPos ((h11_keep _ (by decide)).trans h10_rW) with
    ⟨x12, hx12, h12_rPtr1, h12_sPos, h12_sBase, h12_sLen, h12_keep, h12_mem⟩
  rw [h11_sBase] at h12_sBase; rw [h11_sLen] at h12_sLen; rw [hpos_md1] at h12_sPos
  rw [h11_mem] at h12_mem
  have h12k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rPtr1 → x12.regs r = x10.regs r :=
    fun r hr hn ↦ (h12_keep r hr hn).trans (h11_keep r hr)
  rcases bs_callRead_exec hw hbits_fit hbitsAt x12 (oMD + (3 * miniIdx + 1) * wM) wM hwM_pos hwM_lt
      hmd_r1.1 h12_mem h12_sBase h12_sPos h12_sLen with
    ⟨x13, hx13, h13_out, h13_sBase, h13_sPos, h13_sLen, h13_keep, h13_mem⟩
  rw [hmd_r1.2] at h13_out
  rcases bs_adv (dst := BinSelectReg.rFlag) (by decide) (by decide) hbound (by omega) h13_out
      h13_sPos ((h13_keep _ (by decide)).trans ((h12k _ (by decide) (by decide)).trans h10_rW)) with
    ⟨x14, hx14, h14_rFlag, h14_sPos, h14_sBase, h14_sLen, h14_keep, h14_mem⟩
  rw [h13_sBase] at h14_sBase; rw [h13_sLen] at h14_sLen; rw [hpos_md2] at h14_sPos
  rw [h13_mem] at h14_mem
  have h14k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rFlag → x14.regs r = x12.regs r :=
    fun r hr hn ↦ (h14_keep r hr hn).trans (h13_keep r hr)
  rcases bs_callRead_exec hw hbits_fit hbitsAt x14 (oMD + (3 * miniIdx + 2) * wM) wM hwM_pos hwM_lt
      hmd_r2.1 h14_mem h14_sBase h14_sPos h14_sLen with
    ⟨x15, hx15, h15_out, h15_sBase, _, _, h15_keep, h15_mem⟩
  rw [hmd_r2.2] at h15_out
  rcases bs_save1 (dst := BinSelectReg.rIdx) (by decide) (by decide) hbound (by omega) h15_out with
    ⟨x16, hx16, h16_rIdx, h16_t2, h16_sBase, h16_keep, h16_mem⟩
  rw [h15_sBase] at h16_sBase; rw [h15_mem] at h16_mem
  have h16k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rIdx → r ≠ BinSelectReg.t2 →
      x16.regs r = x14.regs r := fun r hr h1 h2 ↦ (h16_keep r hr h1 h2).trans (h15_keep r hr)
  have h16_to10 : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rIdx → r ≠ BinSelectReg.t2 →
      r ≠ BinSelectReg.rFlag → r ≠ BinSelectReg.rPtr1 → x16.regs r = x10.regs r :=
    fun r hr h1 h2 h3 h4 ↦ (h16k r hr h1 h2).trans ((h14k r hr h3).trans (h12k r hr h4))
  exact ⟨x16, (hx10.seq (hx11.seq (hx12.seq (hx13.seq (hx14.seq (hx15.seq hx16)))))).mono
      (by decide),
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_base,
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_rk,
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_rrem,
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_rStartG,
    (h16k _ (by decide) (by decide) (by decide)).trans ((h14k _ (by decide) (by decide)).trans
      h12_rPtr1),
    (h16k _ (by decide) (by decide) (by decide)).trans h14_rFlag, h16_rIdx,
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_rPtr2,
    (h16_to10 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_rW,
    h16_t2, h16_sBase, h16_mem⟩

private lemma bs_shortSuper_exec {w addr k vStartG vPtr1G vPtr2G : ℕ} {B : List Bool}
    {x9 : Data 24} (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwM_lt : bitWidth (selT1 B.length) < w)
    (hwB_lt : bitWidth (selB B.length) < w)
    (hb_lt : selB B.length < w)
    (hk : k < B.count true)
    (hlayout : BinSelectAt addr w B x9.mem)
    (h9_base : x9.regs BinSelectReg.base = addr)
    (h9_rk : x9.regs BinSelectReg.rk = k)
    (h9_rrem : x9.regs BinSelectReg.rrem = k % selS1 B.length)
    (h9_rStartG : x9.regs BinSelectReg.rStartG = vStartG)
    (h9_rPtr1 : x9.regs BinSelectReg.rPtr1 = vPtr1G)
    (h9_rPtr2 : x9.regs BinSelectReg.rPtr2 = vPtr2G)
    (h9_sBase : x9.regs BinSelectReg.sBase = addr + 12)
    (hg_lt : k / selS1 B.length < numSelectSuper B)
    (hlongG_f : isLongSuper B (k / selS1 B.length) = false)
    (hvStart : vStartG = bitSelect1 B (k / selS1 B.length * selS1 B.length))
    (hvPtr1 : vPtr1G = prefixShortCount B (k / selS1 B.length))
    (hvPtr2 : vPtr2G = prefixLongMini B (k / selS1 B.length))
    (hlookup_short :
      let D := buildBinSelectData B
      let miniIdx := vPtr1G * selL B.length + k % selS1 B.length / selS2 B.length
      (if D.miniDir.getD (3 * miniIdx + 1) 0 = 1 then
        vStartG + D.longMiniArr.getD
          (vPtr2G + D.miniDir.getD (3 * miniIdx + 2) 0 + k % selS1 B.length % selS2 B.length) 0
      else
        vStartG + D.miniDir.getD (3 * miniIdx) 0 + D.frSelect.getD
          (bitsToNat ((D.rawPadded.drop (vStartG + D.miniDir.getD (3 * miniIdx) 0)).take
            (selB B.length)) * selB B.length + k % selS1 B.length % selS2 B.length) 0) =
        bitSelect1 B k) :
    ∃ y, ExecWithin w binSelectShortSuperCode x9 y 150 ∧
      y.regs BinSelectReg.out = bitSelect1 B k ∧
      y.regs BinSelectReg.base = addr ∧ y.regs BinSelectReg.rk = k ∧ y.mem = x9.mem := by
  set D := buildBinSelectData B
  set N := B.length
  set M := B.count true
  set b := selB N
  set L := selL N
  set S1 := selS1 N
  set S2 := selS2 N
  set wM := bitWidth (selT1 N)
  set oLM := binSelectOffLongMini B
  set g := k / S1
  set rem1 := k % S1
  set m := rem1 / S2
  set rem := rem1 % S2
  have ⟨_, _, _, _, _, _, _, _, _, _, hm10, _, hbitsAt⟩ := hlayout
  have ⟨_, _, _, hS2_pos, hS1_pos, _⟩ := selParams_pos N
  have hwM_pos : 1 ≤ wM := one_le_bitWidth (selT1 N)
  set bound := addr + D.bits.length + 32
  have hbound : bound < 2 ^ w := hbits_fit
  obtain ⟨_, _, _, hminiDir_eq, hlongMini_eq, _, _⟩ := buildBinSelectData_spec B
  obtain ⟨_, _, hN_le_bits, _, _, _, hread_longMini, _⟩ := bs_read_arrays B
  have hN_le_D : N + b ≤ D.bits.length := hN_le_bits
  have hkg : g * S1 + rem1 = k := by
    dsimp only [g, rem1]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hmr : m * S2 + rem = rem1 := by
    dsimp only [m, rem]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hm_lt : m < L := by
    have hr1_lt : rem1 < S1 := Nat.mod_lt k (by omega)
    have hS1_eq : S1 = L * S2 := rfl
    rw [hS1_eq] at hr1_lt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < S2)).mpr hr1_lt
  set miniIdx := vPtr1G * L + m
  have hmd_len_fn : ∀ j, (superMiniDirChunk B j).length =
      if isLongSuper B j then 0 else 3 * L := fun j ↦ superMiniDirChunk_length B j
  have hmd_off : ((List.range g).map fun j ↦ (superMiniDirChunk B j).length).sum =
      3 * (prefixShortCount B g * L) := by
    rw [prefixShortCount_eq]
    have hgen : ∀ l : List ℕ, (l.map fun j ↦ if isLongSuper B j then 0 else 3 * L).sum =
        3 * (l.countP (fun j ↦ !isLongSuper B j) * L) := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases isLongSuper B a <;> simp; ring
    simpa only [hmd_len_fn] using hgen (List.range g)
  have hmd_lt : ∀ j < 3, 3 * miniIdx + j < D.miniDir.length := by
    intro j hj
    rw [show D.miniDir = (List.range (numSelectSuper B)).flatMap (superMiniDirChunk B)
      from hminiDir_eq]
    obtain ⟨hlt1, _⟩ := getElem_flatMap_range_of_eq (superMiniDirChunk B) hg_lt
      (by rw [hmd_len_fn, hlongG_f]; simp; omega : 3 * m + j < (superMiniDirChunk B g).length)
      hmd_off
    have hidx_eq : 3 * miniIdx + j = 3 * (prefixShortCount B g * L) + (3 * m + j) := by
      dsimp only [miniIdx]; rw [hvPtr1]; ring
    rw [hidx_eq]; exact hlt1
  have hmd0 := hmd_lt 0 (by omega)
  have hmd1 := hmd_lt 1 (by omega)
  have hmd2 := hmd_lt 2 (by omega)
  set vRel := D.miniDir[3 * miniIdx]'hmd0
  set vFlagM := D.miniDir[3 * miniIdx + 1]'hmd1
  set vLoc := D.miniDir[3 * miniIdx + 2]'hmd2
  unfold binSelectShortSuperCode
  rcases bs_miniDir_exec hw hbits_fit hwM_lt hk hlayout h9_base h9_rk h9_rrem h9_rStartG h9_rPtr1
      h9_rPtr2 h9_sBase hmd0 hmd1 hmd2 with
    ⟨x16, hx16, h16_base, h16_rk, h16_rrem, h16_rStartG, h16_rPtr1, h16_rFlag, h16_rIdx,
      h16_rPtr2, h16_rW, h16_t2, h16_sBase, h16_mem⟩
  have hmd_exact : ∀ j (hj : j < 3) (h : 3 * miniIdx + j < D.miniDir.length),
      D.miniDir[3 * miniIdx + j]'h =
        [bitSelect1 B (g * S1 + m * S2) - bitSelect1 B (g * S1),
          if isLongMini B g m then 1 else 0,
          ((List.range m).map (longMiniLen B g)).sum][j]'(by omega) := by
    intro j hj h
    have hsub_lt : 3 * m + j < (superMiniDirChunk B g).length := by
      rw [hmd_len_fn, hlongG_f]; simp; omega
    obtain ⟨_, hget1_raw⟩ := getElem_flatMap_range_of_eq (superMiniDirChunk B) hg_lt hsub_lt hmd_off
    have hidx_eq : 3 * miniIdx + j = 3 * (prefixShortCount B g * L) + (3 * m + j) := by
      dsimp only [miniIdx]; rw [hvPtr1]; ring
    have hget1 : D.miniDir[3 * miniIdx + j]'h = (superMiniDirChunk B g)[3 * m + j]'hsub_lt := by
      dsimp only [D]; simp only [hminiDir_eq, hidx_eq]; exact hget1_raw
    rw [hget1]
    simp only [superMiniDirChunk_of_short hlongG_f]
    let mf : ℕ → List ℕ := fun m' ↦
      let k0 := g * S1 + m' * S2
      [if k0 < M then bitSelect1 B k0 - bitSelect1 B (g * S1) else 0,
        if isLongMini B g m' then 1 else 0,
        ((List.range m').map (longMiniLen B g)).sum]
    have hmf_len : ∀ m', (mf m').length = 3 := fun _ ↦ rfl
    have hmf_off : ((List.range m).map fun j' ↦ (mf j').length).sum = 3 * m := by
      simp only [hmf_len, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
    obtain ⟨_, hget2⟩ := getElem_flatMap_range_of_eq mf hm_lt
      (by rw [hmf_len]; exact hj : j < (mf m).length) hmf_off
    change ((List.range L).flatMap mf)[3 * m + j]'_ = _
    rw [hget2]
    have hk0_lt : g * S1 + m * S2 < M := by omega
    dsimp only [mf]; simp only [hk0_lt, ↓reduceIte]
  have hgetD_md : ∀ idx (h : idx < D.miniDir.length), D.miniDir.getD idx 0 = D.miniDir[idx]'h := by
    intro idx h; simp [List.getD_eq_getElem?_getD, h]
  dsimp only at hlookup_short
  rw [hgetD_md (3 * miniIdx) hmd0, hgetD_md (3 * miniIdx + 1) hmd1,
    hgetD_md (3 * miniIdx + 2) hmd2] at hlookup_short
  by_cases hfm1 : vFlagM = 1
  · have hlongM : isLongMini B g m = true := by
      have h1 := hmd_exact 1 (by omega) hmd1
      dsimp only [vFlagM] at hfm1; rw [h1] at hfm1
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfm1
      cases h : isLongMini B g m <;> simp [h] at hfm1 ⊢
    have hvLoc_eq : vLoc = ((List.range m).map (longMiniLen B g)).sum := by
      have h2 := hmd_exact 2 (by omega) hmd2; dsimp only [vLoc]; rw [h2]; rfl
    have hlm_lt : vPtr2G + vLoc + rem < D.longMiniArr.length := by
      rw [hvPtr2, hvLoc_eq,
        show D.longMiniArr = (List.range (numSelectSuper B)).flatMap (superLongMiniChunk B)
          from hlongMini_eq]
      have hrem_len : rem < (longMiniChunk B g m).length := by
        rw [longMiniChunk_length, longMiniLen_of_long hlongM]
        have h3 : rem < S2 := Nat.mod_lt rem1 (by omega)
        change rem < min (M - (g * S1 + m * S2)) S2; omega
      have hlm_len : ∀ m', (longMiniChunk B g m').length = longMiniLen B g m' :=
        longMiniChunk_length B g
      have hinner := getElem_flatMap_range (longMiniChunk B g) hm_lt hrem_len
      simp only [hlm_len] at hinner
      have hsuper_lt : ((List.range m).map (longMiniLen B g)).sum + rem <
          (superLongMiniChunk B g).length := by
        rw [superLongMiniChunk_of_short hlongG_f]; exact hinner.1
      have houter := getElem_flatMap_range (superLongMiniChunk B) hg_lt hsuper_lt
      rw [Nat.add_assoc]; exact houter.1
    have hlm_r := hread_longMini (vPtr2G + vLoc + rem) hlm_lt
    have hlm_le : oLM + (vPtr2G + vLoc + rem) * wM + wM ≤ D.bits.length := hlm_r.1
    rcases bs_longMiniPrep hbound hwM_pos (by omega)
        (by change oLM + (vPtr2G + vLoc + rem) * wM ≤ bound; omega) h16_base h16_rW h16_rPtr2
        h16_rIdx h16_rrem (h16_mem ▸ hm10) with
      ⟨x17, hx17, h17_base, h17_rk, h17_rStartG, h17_sBase, h17_sLen, h17_sPos, h17_mem⟩
    rw [h16_rk] at h17_rk; rw [h16_rStartG] at h17_rStartG; rw [h16_sBase] at h17_sBase
    rw [h16_mem] at h17_mem
    rcases bs_callRead_exec hw hbits_fit hbitsAt x17 (oLM + (vPtr2G + vLoc + rem) * wM) wM
        hwM_pos hwM_lt hlm_r.1 h17_mem h17_sBase h17_sPos h17_sLen with
      ⟨x18, hx18, h18_out, _, _, _, h18_keep, h18_mem⟩
    rw [hlm_r.2] at h18_out
    have hres_eq : vStartG + D.longMiniArr[vPtr2G + vLoc + rem]'hlm_lt = bitSelect1 B k := by
      have hfm1' : D.miniDir[3 * miniIdx + 1]'hmd1 = 1 := hfm1
      simp only [hfm1', ↓reduceIte] at hlookup_short
      rw [← hlookup_short, List.getD_eq_getElem?_getD]
      have hlm_lt' : vPtr2G + D.miniDir[3 * miniIdx + 2]'hmd2 + rem < D.longMiniArr.length := hlm_lt
      simp only [hlm_lt', List.getElem?_eq_getElem, Option.getD_some]; rfl
    have hres_le : vStartG + D.longMiniArr[vPtr2G + vLoc + rem]'hlm_lt ≤ bound := by
      rw [hres_eq]
      have hsel_lt : bitSelect1 B k < N := (bitSelect1_spec hk).1
      omega
    rcases bs_outAdd1 hbound hres_le ((h18_keep _ (by decide)).trans h17_rStartG) h18_out with
      ⟨y, hy, hy_out, hy_base, hy_rk, hy_mem⟩
    exact ⟨y, (hx16.seq ((hx17.seq (hx18.seq hy)).branch_pos
        (cond := .eq BinSelectReg.rFlag BinSelectReg.t2)
        (by change x16.regs BinSelectReg.rFlag = x16.regs BinSelectReg.t2
            rw [h16_rFlag, h16_t2]; exact hfm1))).mono (by decide),
      hy_out.trans hres_eq, hy_base.trans ((h18_keep _ (by decide)).trans h17_base),
      hy_rk.trans ((h18_keep _ (by decide)).trans h17_rk), hy_mem.trans h18_mem⟩
  · have hlongM_f : isLongMini B g m = false := by
      have h1 := hmd_exact 1 (by omega) hmd1
      dsimp only [vFlagM] at hfm1; rw [h1] at hfm1
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfm1
      cases h : isLongMini B g m <;> simp [h] at hfm1 ⊢
    have hvRel_eq : vRel = bitSelect1 B (g * S1 + m * S2) - bitSelect1 B (g * S1) := by
      have h0 : D.miniDir[3 * miniIdx]'hmd0 =
          [bitSelect1 B (g * S1 + m * S2) - bitSelect1 B (g * S1),
            if isLongMini B g m then 1 else 0,
            ((List.range m).map (longMiniLen B g)).sum][0]'(by simp) :=
        hmd_exact 0 (by omega) hmd0
      dsimp only [vRel]; rw [h0]; rfl
    have hk0_lt : g * S1 + m * S2 < M := by omega
    have hstartM_eq : vStartG + vRel = bitSelect1 B (g * S1 + m * S2) := by
      rw [hvStart, hvRel_eq]; exact Nat.add_sub_cancel' (bitSelect1_mono (by omega) hk0_lt)
    have hfm1' : D.miniDir[3 * miniIdx + 1]'hmd1 ≠ 1 := hfm1
    simp only [hfm1', ↓reduceIte] at hlookup_short
    rcases bs_shortMini_exec hw hbits_fit hwB_lt hb_lt hk (h16_mem ▸ hlayout)
        h16_base h16_rk h16_rrem h16_rStartG h16_rPtr1 h16_sBase hlongM_f hstartM_eq
        hlookup_short with ⟨y, hy, hy_out, hy_base, hy_rk, hy_mem⟩
    exact ⟨y, (hx16.seq (hy.branch_neg (cond := .eq BinSelectReg.rFlag BinSelectReg.t2)
        (by change x16.regs BinSelectReg.rFlag ≠ x16.regs BinSelectReg.t2
            rw [h16_rFlag, h16_t2]; exact hfm1))).mono (by decide),
      hy_out, hy_base, hy_rk, hy_mem.trans h16_mem⟩

private lemma bs_superDirA_exec {w addr k : ℕ} {B : List Bool} {x : Data 24}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwN_lt : bitWidth B.length < w) (hk : k < B.count true)
    (hlayout : BinSelectAt addr w B x.mem)
    (hbase : x.regs BinSelectReg.base = addr) (hrk : x.regs BinSelectReg.rk = k)
    (hsd0 : 4 * (k / selS1 B.length) < (buildBinSelectData B).superDir.length)
    (hsd1 : 4 * (k / selS1 B.length) + 1 < (buildBinSelectData B).superDir.length) :
    let D := buildBinSelectData B; let g := k / selS1 B.length
    ∃ x5, ExecWithin w binSelectSuperDirA x x5 58 ∧
      x5.regs BinSelectReg.base = addr ∧ x5.regs BinSelectReg.rk = k ∧
      x5.regs BinSelectReg.rrem = k % selS1 B.length ∧
      x5.regs BinSelectReg.rStartG = D.superDir[4 * g]'hsd0 ∧
      x5.regs BinSelectReg.rFlag = D.superDir[4 * g + 1]'hsd1 ∧
      x5.regs BinSelectReg.rW = bitWidth B.length ∧
      x5.regs BinSelectReg.sBase = addr + 12 ∧ x5.regs BinSelectReg.sLen = bitWidth B.length ∧
      x5.regs BinSelectReg.sPos = binSelectOffSuper B + (4 * g + 2) * bitWidth B.length ∧
      x5.mem = x.mem := by
  dsimp only; set D := buildBinSelectData B; set N := B.length; set b := selB N
  set S1 := selS1 N; set wN := bitWidth N; set oS := binSelectOffSuper B; set g := k / S1
  have ⟨_, _, hm2, _, hm4, _, _, hm7, _, _, _, _, hbitsAt⟩ := hlayout
  have ⟨_, _, _, _, hS1_pos, _⟩ := selParams_pos N; have hwN_pos : 1 ≤ wN := one_le_bitWidth N
  set bound := addr + D.bits.length + 32; have hbound : bound < 2 ^ w := hbits_fit
  have hM_le_N : B.count true ≤ N := List.count_le_length
  obtain ⟨_, _, hN_le_bits, hread_super, _, _, _, _⟩ := bs_read_arrays B
  have hN_le_D : N + b ≤ D.bits.length := hN_le_bits
  have hsd_r0 := hread_super (4 * g) hsd0; have hsd_r1 := hread_super (4 * g + 1) hsd1
  have hsd0_le : oS + 4 * g * wN + wN ≤ D.bits.length := hsd_r0.1
  have hsd1_le : oS + (4 * g + 1) * wN + wN ≤ D.bits.length := hsd_r1.1
  have hpos_sd1 : oS + 4 * g * wN + wN = oS + (4 * g + 1) * wN := by ring
  have hpos_sd2 : oS + (4 * g + 1) * wN + wN = oS + (4 * g + 2) * wN := by ring
  unfold binSelectSuperDirA
  rcases bs_init hbound hS1_pos hwN_pos (by omega) (by omega)
      (by change oS + 4 * g * wN ≤ bound; omega) hbase hrk hm2 hm4 hm7 with
    ⟨x1, hx1, h1_base, h1_rk, h1_rrem, h1_rW, h1_sBase, h1_sLen, h1_sPos, h1_mem⟩
  rcases bs_callRead_exec hw hbits_fit hbitsAt x1 (oS + 4 * g * wN) wN hwN_pos hwN_lt hsd_r0.1
      h1_mem h1_sBase h1_sPos h1_sLen with
    ⟨x2, hx2, h2_out, h2_sBase, h2_sPos, h2_sLen, h2_keep, h2_mem⟩
  rw [hsd_r0.2] at h2_out
  rcases bs_adv (dst := BinSelectReg.rStartG) (by decide) (by decide) hbound (by omega) h2_out
      h2_sPos ((h2_keep _ (by decide)).trans h1_rW) with
    ⟨x3, hx3, h3_rStartG, h3_sPos, h3_sBase, h3_sLen, h3_keep, h3_mem⟩
  rw [h2_sBase] at h3_sBase; rw [h2_sLen] at h3_sLen
  rw [hpos_sd1] at h3_sPos; rw [h2_mem] at h3_mem
  have h3k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rStartG → x3.regs r = x1.regs r :=
    fun r hr hn ↦ (h3_keep r hr hn).trans (h2_keep r hr)
  rcases bs_callRead_exec hw hbits_fit hbitsAt x3 (oS + (4 * g + 1) * wN) wN hwN_pos hwN_lt
      hsd_r1.1 h3_mem h3_sBase h3_sPos h3_sLen with
    ⟨x4, hx4, h4_out, h4_sBase, h4_sPos, h4_sLen, h4_keep, h4_mem⟩
  rw [hsd_r1.2] at h4_out
  rcases bs_adv (dst := BinSelectReg.rFlag) (by decide) (by decide) hbound (by omega) h4_out
      h4_sPos ((h4_keep _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h1_rW)) with
    ⟨x5, hx5, h5_rFlag, h5_sPos, h5_sBase, h5_sLen, h5_keep, h5_mem⟩
  rw [h4_sBase] at h5_sBase; rw [h4_sLen] at h5_sLen
  rw [hpos_sd2] at h5_sPos; rw [h4_mem] at h5_mem
  have h5k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rFlag → x5.regs r = x3.regs r :=
    fun r hr hn ↦ (h5_keep r hr hn).trans (h4_keep r hr)
  exact ⟨x5, (hx1.seq (hx2.seq (hx3.seq (hx4.seq hx5)))).mono (by decide),
    (h5k _ (by decide) (by decide)).trans ((h3k _ (by decide) (by decide)).trans h1_base),
    (h5k _ (by decide) (by decide)).trans ((h3k _ (by decide) (by decide)).trans h1_rk),
    (h5k _ (by decide) (by decide)).trans ((h3k _ (by decide) (by decide)).trans h1_rrem),
    (h5k _ (by decide) (by decide)).trans h3_rStartG, h5_rFlag,
    (h5k _ (by decide) (by decide)).trans ((h3k _ (by decide) (by decide)).trans h1_rW),
    h5_sBase, h5_sLen, h5_sPos, h5_mem⟩

private lemma bs_superDirB_exec {w addr g : ℕ} {B : List Bool} {x5 : Data 24}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwN_lt : bitWidth B.length < w)
    (hbitsAt : BitsAt (addr + 12) w (buildBinSelectData B).bits x5.mem)
    (h5_rW : x5.regs BinSelectReg.rW = bitWidth B.length)
    (h5_sBase : x5.regs BinSelectReg.sBase = addr + 12)
    (h5_sLen : x5.regs BinSelectReg.sLen = bitWidth B.length)
    (h5_sPos : x5.regs BinSelectReg.sPos = binSelectOffSuper B + (4 * g + 2) * bitWidth B.length)
    (hsd2 : 4 * g + 2 < (buildBinSelectData B).superDir.length)
    (hsd3 : 4 * g + 3 < (buildBinSelectData B).superDir.length) :
    ∃ x9, ExecWithin w binSelectSuperDirB x5 x9 42 ∧
      x9.regs BinSelectReg.rPtr1 = (buildBinSelectData B).superDir[4 * g + 2]'hsd2 ∧
      x9.regs BinSelectReg.rPtr2 = (buildBinSelectData B).superDir[4 * g + 3]'hsd3 ∧
      x9.regs BinSelectReg.t2 = 1 ∧ x9.regs BinSelectReg.sBase = addr + 12 ∧
      (∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rPtr1 → r ≠ BinSelectReg.rPtr2 →
        r ≠ BinSelectReg.t2 → x9.regs r = x5.regs r) ∧ x9.mem = x5.mem := by
  set D := buildBinSelectData B; set wN := bitWidth B.length; set oS := binSelectOffSuper B
  have hwN_pos : 1 ≤ wN := one_le_bitWidth B.length
  set bound := addr + D.bits.length + 32; have hbound : bound < 2 ^ w := hbits_fit
  obtain ⟨_, _, _, hread_super, _, _, _, _⟩ := bs_read_arrays B
  have hsd_r2 := hread_super (4 * g + 2) hsd2; have hsd_r3 := hread_super (4 * g + 3) hsd3
  have hsd2_le : oS + (4 * g + 2) * wN + wN ≤ D.bits.length := hsd_r2.1
  have hpos_sd3 : oS + (4 * g + 2) * wN + wN = oS + (4 * g + 3) * wN := by ring
  unfold binSelectSuperDirB
  rcases bs_callRead_exec hw hbits_fit hbitsAt x5 (oS + (4 * g + 2) * wN) wN hwN_pos hwN_lt
      hsd_r2.1 rfl h5_sBase h5_sPos h5_sLen with
    ⟨x6, hx6, h6_out, h6_sBase, h6_sPos, h6_sLen, h6_keep, h6_mem⟩
  rw [hsd_r2.2] at h6_out
  rcases bs_adv (dst := BinSelectReg.rPtr1) (by decide) (by decide) hbound (by omega) h6_out
      h6_sPos ((h6_keep _ (by decide)).trans h5_rW) with
    ⟨x7, hx7, h7_rPtr1, h7_sPos, h7_sBase, h7_sLen, h7_keep, h7_mem⟩
  rw [h6_sBase] at h7_sBase; rw [h6_sLen] at h7_sLen
  rw [hpos_sd3] at h7_sPos; rw [h6_mem] at h7_mem
  rcases bs_callRead_exec hw hbits_fit hbitsAt x7 (oS + (4 * g + 3) * wN) wN hwN_pos hwN_lt
      hsd_r3.1 h7_mem h7_sBase h7_sPos h7_sLen with
    ⟨x8, hx8, h8_out, h8_sBase, _, _, h8_keep, h8_mem⟩
  rw [hsd_r3.2] at h8_out
  rcases bs_save1 (dst := BinSelectReg.rPtr2) (by decide) (by decide) hbound (by omega) h8_out with
    ⟨x9, hx9, h9_rPtr2, h9_t2, h9_sBase, h9_keep, h9_mem⟩
  rw [h8_sBase] at h9_sBase; rw [h8_mem] at h9_mem
  have h9k : ∀ r : Fin 24, r.val < 14 → r ≠ BinSelectReg.rPtr2 → r ≠ BinSelectReg.t2 →
      x9.regs r = x7.regs r := fun r hr h1 h2 ↦ (h9_keep r hr h1 h2).trans (h8_keep r hr)
  exact ⟨x9, (hx6.seq (hx7.seq (hx8.seq hx9))).mono (by decide),
    (h9k _ (by decide) (by decide) (by decide)).trans h7_rPtr1, h9_rPtr2, h9_t2, h9_sBase,
    fun r hr h1 h2 h3 ↦ (h9k r hr h2 h3).trans ((h7_keep r hr h1).trans (h6_keep r hr)), h9_mem⟩

private lemma bs_superDir_exec {w addr k : ℕ} {B : List Bool} {x : Data 24}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwN_lt : bitWidth B.length < w) (hk : k < B.count true)
    (hlayout : BinSelectAt addr w B x.mem)
    (hbase : x.regs BinSelectReg.base = addr) (hrk : x.regs BinSelectReg.rk = k)
    (hsd0 : 4 * (k / selS1 B.length) < (buildBinSelectData B).superDir.length)
    (hsd1 : 4 * (k / selS1 B.length) + 1 < (buildBinSelectData B).superDir.length)
    (hsd2 : 4 * (k / selS1 B.length) + 2 < (buildBinSelectData B).superDir.length)
    (hsd3 : 4 * (k / selS1 B.length) + 3 < (buildBinSelectData B).superDir.length) :
    let D := buildBinSelectData B; let g := k / selS1 B.length
    ∃ x9, ExecWithin w binSelectSuperDirCode x x9 100 ∧
      x9.regs BinSelectReg.base = addr ∧ x9.regs BinSelectReg.rk = k ∧
      x9.regs BinSelectReg.rrem = k % selS1 B.length ∧
      x9.regs BinSelectReg.rStartG = D.superDir[4 * g]'hsd0 ∧
      x9.regs BinSelectReg.rFlag = D.superDir[4 * g + 1]'hsd1 ∧
      x9.regs BinSelectReg.rPtr1 = D.superDir[4 * g + 2]'hsd2 ∧
      x9.regs BinSelectReg.rPtr2 = D.superDir[4 * g + 3]'hsd3 ∧
      x9.regs BinSelectReg.rW = bitWidth B.length ∧ x9.regs BinSelectReg.t2 = 1 ∧
      x9.regs BinSelectReg.sBase = addr + 12 ∧ x9.mem = x.mem := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbitsAt⟩ := hlayout
  rcases bs_superDirA_exec hw hbits_fit hwN_lt hk hlayout hbase hrk hsd0 hsd1 with
    ⟨x5, hx5, h5b, h5k, h5rem, h5s, h5f, h5w, h5sb, h5sl, h5sp, h5m⟩
  rcases bs_superDirB_exec hw hbits_fit hwN_lt (h5m ▸ hbitsAt) h5w h5sb h5sl h5sp hsd2 hsd3 with
    ⟨x9, hx9, h9p1, h9p2, h9t2, h9sb, h9k, h9m⟩
  exact ⟨x9, (hx5.seq hx9).mono (by decide),
    (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5b,
    (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5k,
    (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5rem,
    (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5s,
    (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5f,
    h9p1, h9p2, (h9k _ (by decide) (by decide) (by decide) (by decide)).trans h5w,
    h9t2, h9sb, h9m.trans h5m⟩

/-- `binSelect1Code` computes `bitSelect1 B k` in at most `260` Word-RAM instructions without
modifying memory or input registers `base`, `rk`. -/
theorem binSelect1Code_exec {w addr k : ℕ} {B : List Bool} {x : Data 24}
    (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildBinSelectData B).bits.length + 32))
    (hwN_lt : bitWidth B.length < w)
    (hwM_lt : bitWidth (selT1 B.length) < w)
    (hwB_lt : bitWidth (selB B.length) < w)
    (hb_lt : selB B.length < w)
    (hk : k < B.count true)
    (hlayout : BinSelectAt addr w B x.mem)
    (hbase : x.regs BinSelectReg.base = addr)
    (hrk : x.regs BinSelectReg.rk = k) :
    ∃ y, ExecWithin w binSelect1Code x y 260 ∧
      y.regs BinSelectReg.out = bitSelect1 B k ∧
      y.regs BinSelectReg.base = addr ∧
      y.regs BinSelectReg.rk = k ∧
      y.mem = x.mem := by
  set D := buildBinSelectData B
  set N := B.length
  set M := B.count true
  set S1 := selS1 N
  set wN := bitWidth N
  set oLS := binSelectOffLongSuper B
  have ⟨_, _, _, _, _, _, _, _, hm8, _, _, _, hbitsAt⟩ := hlayout
  have ⟨_, _, _, _, hS1_pos, _⟩ := selParams_pos N
  have hwN_pos : 1 ≤ wN := one_le_bitWidth N
  set bound := addr + D.bits.length + 32
  have hbound : bound < 2 ^ w := hbits_fit
  obtain ⟨_, hsuperDir_eq, hlongSuper_eq, _, _, _, _⟩ := buildBinSelectData_spec B
  obtain ⟨_, _, _, _, hread_longSuper, _, _, _⟩ := bs_read_arrays B
  set g := k / S1
  set rem1 := k % S1
  have hg_lt : g < numSelectSuper B := by
    rw [show numSelectSuper B = if M = 0 then 0 else (M - 1) / S1 + 1 from rfl]
    have hM0 : M ≠ 0 := by omega
    simp only [hM0, ↓reduceIte]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ M - 1))
  let sf : ℕ → List ℕ := fun g' ↦
    if isLongSuper B g' then [bitSelect1 B (g' * S1), 1, prefixLongSuper B g', 0]
    else [bitSelect1 B (g' * S1), 0, prefixShortCount B g', prefixLongMini B g']
  have hsf_len : ∀ g', (sf g').length = 4 := by intro g'; dsimp only [sf]; split_ifs <;> rfl
  have hsuperDir_len : D.superDir.length = 4 * numSelectSuper B := by
    change (buildBinSelectData B).superDir.length = 4 * numSelectSuper B
    rw [hsuperDir_eq, List.length_flatMap]
    have hlen4 : ∀ g', (if isLongSuper B g' = true then [bitSelect1 B (g' * selS1 B.length), 1,
        prefixLongSuper B g', 0] else [bitSelect1 B (g' * selS1 B.length), 0,
        prefixShortCount B g', prefixLongMini B g']).length = 4 := by intro g'; split_ifs <;> rfl
    simp only [hlen4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsd0 : 4 * g < D.superDir.length := by omega
  have hsd1 : 4 * g + 1 < D.superDir.length := by omega
  have hsd2 : 4 * g + 2 < D.superDir.length := by omega
  have hsd3 : 4 * g + 3 < D.superDir.length := by omega
  set vStartG := D.superDir[4 * g]'hsd0
  set vFlagG := D.superDir[4 * g + 1]'hsd1
  set vPtr1G := D.superDir[4 * g + 2]'hsd2
  set vPtr2G := D.superDir[4 * g + 3]'hsd3
  have hlookup := binSelect1_lookup_eq (B := B) (k := k) hk
  have hgetD_sd : ∀ idx (h : idx < D.superDir.length),
      D.superDir.getD idx 0 = D.superDir[idx]'h := by
    intro idx h; simp [List.getD_eq_getElem?_getD, h]
  unfold binSelect1Code
  rcases bs_superDir_exec hw hbits_fit hwN_lt hk hlayout hbase hrk hsd0 hsd1 hsd2 hsd3 with
    ⟨x9, hx9, h9_base, h9_rk, h9_rrem, h9_rStartG, h9_rFlag, h9_rPtr1, h9_rPtr2, h9_rW, h9_t2,
      h9_sBase, h9_mem⟩
  dsimp only at hlookup
  rw [hgetD_sd (4 * g) hsd0, hgetD_sd (4 * g + 1) hsd1, hgetD_sd (4 * g + 2) hsd2,
    hgetD_sd (4 * g + 3) hsd3] at hlookup
  have hsf_off : ((List.range g).map fun j ↦ (sf j).length).sum = 4 * g := by
    simp only [hsf_len, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsf_val : ∀ j (hj : j < 4) (h : 4 * g + j < D.superDir.length),
      D.superDir[4 * g + j]'h = (sf g)[j]'(by rw [hsf_len]; exact hj) := by
    intro j hj _
    obtain ⟨_, hget⟩ := getElem_flatMap_range_of_eq sf hg_lt
      (by rw [hsf_len]; exact hj : j < (sf g).length) hsf_off
    dsimp only [D]; simp only [hsuperDir_eq]; exact hget
  by_cases hfg1 : vFlagG = 1
  · have hlongG : isLongSuper B g = true := by
      have hv1 := hsf_val 1 (by omega) hsd1
      dsimp only [vFlagG] at hfg1; rw [hv1] at hfg1; dsimp only [sf] at hfg1
      cases h : isLongSuper B g <;> simp [h] at hfg1 ⊢
    have hvPtr1 : vPtr1G = prefixLongSuper B g := by
      have hv2 := hsf_val 2 (by omega) hsd2
      dsimp only [vPtr1G]; rw [hv2]; dsimp only [sf]; simp [hlongG]
    have hls_lt : vPtr1G + rem1 < D.longSuperArr.length := by
      rw [hvPtr1, show D.longSuperArr = (List.range (numSelectSuper B)).flatMap (longSuperChunk B)
        from hlongSuper_eq]
      have hr1_len : rem1 < (longSuperChunk B g).length := by
        rw [longSuperChunk_length, longSuperLen_of_long hlongG]
        have hr1_lt : rem1 < S1 := Nat.mod_lt k (by omega)
        have hkg : g * S1 + rem1 = k := by
          dsimp only [g, rem1]; rw [Nat.mul_comm, Nat.div_add_mod]
        change rem1 < min (M - g * S1) S1; omega
      have h1 := getElem_flatMap_range (longSuperChunk B) hg_lt hr1_len
      have hcl : ∀ j, (longSuperChunk B j).length = longSuperLen B j := longSuperChunk_length B
      simpa only [hcl, ← prefixLongSuper_eq] using h1.1
    have hls_r := hread_longSuper (vPtr1G + rem1) hls_lt
    have hls_le : oLS + (vPtr1G + rem1) * wN + wN ≤ D.bits.length := hls_r.1
    rcases bs_longSuperPrep hbound hwN_pos (by omega)
        (by change oLS + (vPtr1G + rem1) * wN ≤ bound; omega) h9_base h9_rW h9_rPtr1 h9_rrem
        (h9_mem ▸ hm8) with ⟨x10, hx10, h10_base, h10_rk, h10_sBase, h10_sLen, h10_sPos, h10_mem⟩
    rw [h9_rk] at h10_rk; rw [h9_sBase] at h10_sBase; rw [h9_mem] at h10_mem
    rcases bs_callRead_exec hw hbits_fit hbitsAt x10 (oLS + (vPtr1G + rem1) * wN) wN hwN_pos hwN_lt
        hls_r.1 h10_mem h10_sBase h10_sPos h10_sLen with
      ⟨x11, hx11, h11_out, _, _, _, h11_keep, h11_mem⟩
    rw [hls_r.2] at h11_out
    rcases bs_outCopy h11_out with ⟨y, hy, hy_out, hy_base, hy_rk, hy_mem⟩
    have hy_val : y.regs BinSelectReg.out = bitSelect1 B k := by
      rw [hy_out]
      have hfg1' : D.superDir[4 * g + 1]'hsd1 = 1 := hfg1
      simp only [hfg1', ↓reduceIte] at hlookup
      rw [← hlookup, List.getD_eq_getElem?_getD]
      have hls_lt' : D.superDir[4 * g + 2]'hsd2 + k % selS1 B.length <
          (buildBinSelectData B).longSuperArr.length := hls_lt
      simp only [hls_lt', List.getElem?_eq_getElem, Option.getD_some]; rfl
    exact ⟨y, (hx9.seq ((hx10.seq (hx11.seq hy)).branch_pos
        (cond := .eq BinSelectReg.rFlag BinSelectReg.t2)
        (by change x9.regs BinSelectReg.rFlag = x9.regs BinSelectReg.t2
            rw [h9_rFlag, h9_t2]; exact hfg1))).mono (by decide),
      hy_val, hy_base.trans ((h11_keep _ (by decide)).trans h10_base),
      hy_rk.trans ((h11_keep _ (by decide)).trans h10_rk), hy_mem.trans h11_mem⟩
  · have hlongG_f : isLongSuper B g = false := by
      have hv1 := hsf_val 1 (by omega) hsd1
      dsimp only [vFlagG] at hfg1; rw [hv1] at hfg1; dsimp only [sf] at hfg1
      cases h : isLongSuper B g <;> simp [h] at hfg1 ⊢
    have hvStart : vStartG = bitSelect1 B (g * S1) := by
      have hv0 : D.superDir[4 * g]'hsd0 = (sf g)[0]'(by rw [hsf_len]; omega) :=
        hsf_val 0 (by omega) hsd0
      dsimp only [vStartG]; rw [hv0]; dsimp only [sf]; simp [hlongG_f]
    have hvPtr1 : vPtr1G = prefixShortCount B g := by
      have hv2 := hsf_val 2 (by omega) hsd2
      dsimp only [vPtr1G]; rw [hv2]; dsimp only [sf]; simp [hlongG_f]
    have hvPtr2 : vPtr2G = prefixLongMini B g := by
      have hv3 := hsf_val 3 (by omega) hsd3
      dsimp only [vPtr2G]; rw [hv3]; dsimp only [sf]; simp [hlongG_f]
    have hfg1' : D.superDir[4 * g + 1]'hsd1 ≠ 1 := hfg1
    simp only [hfg1', ↓reduceIte] at hlookup
    rcases bs_shortSuper_exec hw hbits_fit hwM_lt hwB_lt hb_lt hk (h9_mem ▸ hlayout)
        h9_base h9_rk h9_rrem h9_rStartG h9_rPtr1 h9_rPtr2 h9_sBase hg_lt hlongG_f hvStart
        hvPtr1 hvPtr2 hlookup with ⟨y, hy, hy_out, hy_base, hy_rk, hy_mem⟩
    exact ⟨y, (hx9.seq (hy.branch_neg (cond := .eq BinSelectReg.rFlag BinSelectReg.t2)
        (by change x9.regs BinSelectReg.rFlag ≠ x9.regs BinSelectReg.t2
            rw [h9_rFlag, h9_t2]; exact hfg1))).mono (by decide),
      hy_out, hy_base, hy_rk, hy_mem.trans h9_mem⟩

end Papers.arxiv_2311_02427
