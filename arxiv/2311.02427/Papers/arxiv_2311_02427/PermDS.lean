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

public import Papers.arxiv_2311_02427.PermOrbits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Cslib.WordRAM` Permutation Data Structure (Lemma 9 / MRRR'12)

This module defines the `Cslib.WordRAM` memory layout `PermAt` / `packPermMem` and the fixed
`Cslib.WordRAM.Code .standard` programs `permFwdCode` (`O(1)` time, `≤ 30` instructions) and
`permInvCode` (`O(t)` time, `≤ 260 + 140 * t` instructions, at most one `binRank1Code` call)
completing Lemma 9 (`lem:perm`, `main.tex:348-355`, Munro–Raman–Raman–Rao 2012).

## Main definitions

* `Papers.arxiv_2311_02427.PermAt`, `packPermMem`, `permRankOffset`, `permWords`: bit-packed
  MRRR'12 permutation memory layout.
* `Papers.arxiv_2311_02427.permFwdCode`, `permInvCode`: fixed Word-RAM programs for `π(i)` and
  `π⁻¹(j)`.

## Main results

* `Papers.arxiv_2311_02427.permFwdCode_exec`: `O(1)` Word-RAM forward query.
* `Papers.arxiv_2311_02427.permInvCode_exec`: `O(t)` Word-RAM inverse query.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Memory Layout and Disjoint Packing -/

/-- Word offset of the embedded `BinRankAt` block inside a `PermAt` layout. -/
@[expose] noncomputable def permRankOffset {n : ℕ} (w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) : ℕ :=
  4 + wordCount w (buildPermData π t).arrBits.length

/-- Formula for `permRankOffset`. -/
theorem permRankOffset_eq {n : ℕ} (w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    permRankOffset w π t = 4 + wordCount w (buildPermData π t).arrBits.length := rfl

/-- Total number of `w`-bit words occupied by a packed `PermData π t`. -/
@[expose] noncomputable def permWords {n : ℕ} (w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) : ℕ :=
  permRankOffset w π t + binRankWords w n

/-- Formula for `permWords`. -/
theorem permWords_eq {n : ℕ} (w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    permWords w π t = permRankOffset w π t + binRankWords w n := rfl

/-- Memory predicate stating that `buildPermData π t` is laid out at word address `addr`:
a 4-word header at `addr .. addr + 3` (`n`, `bitWidth n`, `offBack`, `addrRank`), bit-packed
`arrBits` at `addr + 4`, and `BinRankAt addrRank w B` immediately after. -/
def PermAt {n : ℕ} (addr w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) (mem : ℕ → ℕ) : Prop :=
  let addrRank := addr + permRankOffset w π t
  mem (addr + 0) = n ∧
  mem (addr + 1) = bitWidth n ∧
  mem (addr + 2) = permOffBack n ∧
  mem (addr + 3) = addrRank ∧
  BitsAt (addr + 4) w (buildPermData π t).arrBits mem ∧
  BinRankAt addrRank w (permShortcutBits π t) mem

/-- Explicit memory packer placing `buildPermData π t` in `[addr, addr + permWords w π t)`
without modifying any word outside that interval. -/
noncomputable def packPermMem {n : ℕ} (addr w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let addrRank := addr + permRankOffset w π t
  let mem1 := packBinRankMem addrRank w (permShortcutBits π t) mem
  let mem2 := packBitsMem (addr + 4) w (buildPermData π t).arrBits mem1
  fun a ↦
    if a = addr + 0 then n
    else if a = addr + 1 then bitWidth n
    else if a = addr + 2 then permOffBack n
    else if a = addr + 3 then addrRank
    else mem2 a

/-- `packPermMem` satisfies `PermAt`. -/
theorem permAt_packPermMem {n : ℕ} (addr w : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ)
    (mem : ℕ → ℕ) : PermAt addr w π t (packPermMem addr w π t mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [packPermMem]
  · simp [packPermMem]
  · simp [packPermMem]
  · simp [packPermMem]
  · rw [bitsAt_iff]
    intro q hq
    have hneq : ∀ k < 4, addr + 4 + q ≠ addr + k := by intro k hk; omega
    dsimp only [packPermMem]
    simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
      ↓reduceIte]
    exact (bitsAt_iff.mp (bitsAt_packBitsMem (addr + 4) w (buildPermData π t).arrBits _)) q hq
  · have hrank :=
      binRankAt_packBinRankMem (addr + permRankOffset w π t) w (permShortcutBits π t) mem
    refine binRankAt_of_eq_on hrank fun a ha _ ↦ ?_
    dsimp only [packPermMem, permRankOffset] at ha ⊢
    have hneq : ∀ k < 4, a ≠ addr + k := by intro k hk; omega
    simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
      ↓reduceIte]
    exact packBitsMem_eq_of_outside _ _ (Or.inr (by omega))

/-- Congruence for `PermAt`: depends only on words in `[addr, addr + permWords w π t)`. -/
theorem permAt_of_eq_on {n addr w : ℕ} {π : Equiv.Perm (Fin n)} {t : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : PermAt addr w π t mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + permWords w π t → mem₂ a = mem₁ a) :
    PermAt addr w π t mem₂ := by
  obtain ⟨m0, m1, m2, m3, hbits, hrank⟩ := h
  have hpw : permWords w π t = permRankOffset w π t + binRankWords w n := rfl
  have hpo : permRankOffset w π t = 4 + wordCount w (buildPermData π t).arrBits.length := rfl
  have hBlen : (permShortcutBits π t).length = n := length_permShortcutBits π t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [bitsAt_iff] at hbits ⊢
    intro q hq
    rw [heq _ (by omega) (by omega)]
    exact hbits q hq
  · exact binRankAt_of_eq_on hrank fun a ha1 ha2 ↦ heq a (by omega) (by rw [hBlen] at ha2; omega)

/-- `packPermMem` leaves memory outside `[addr, addr + permWords w π t)` unchanged. -/
theorem packPermMem_eq_of_outside {n : ℕ} {addr w a : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ)
    (mem : ℕ → ℕ) (hout : a < addr ∨ addr + permWords w π t ≤ a) :
    packPermMem addr w π t mem a = mem a := by
  dsimp only [packPermMem, permWords, permRankOffset] at hout ⊢
  have hne : ∀ k < 4, a ≠ addr + k := by intro k hk; omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), ↓reduceIte]
  rw [packBitsMem_eq_of_outside _ _ (by omega)]
  have hlen : (permShortcutBits π t).length = n := length_permShortcutBits π t
  exact packBinRankMem_eq_of_outside (permShortcutBits π t) mem (by rw [hlen]; omega)

/-! ### Forward Query `permFwdCode` (`O(1)` Word-RAM Time) -/

/- Register indices for `permFwdCode` (`Fin 16`). -/
namespace PermFwdReg
/-- Input: base word address of `PermAt`. -/
abbrev base : Fin 16 := 0
/-- Input: index `i < n`. -/
abbrev idx : Fin 16 := 1
/-- Output: `(π ⟨i, hi⟩).val`. -/
abbrev out : Fin 16 := 2
/-- Scratch register. -/
abbrev tmp : Fin 16 := 3
/-- Injective register map embedding `ReadBitsReg` (`Fin 10`) into registers `6..15`. -/
def subMap : Fin 10 → Fin 16 := fun k ↦ ⟨6 + k.val, by omega⟩
/-- `subMap` is injective. -/
theorem subMap_injective : Function.Injective subMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [subMap] at this; omega
/-- Sub-register `base` (`6`). -/
abbrev sBase : Fin 16 := subMap ReadBitsReg.base
/-- Sub-register `pos` (`7`). -/
abbrev sPos : Fin 16 := subMap ReadBitsReg.pos
/-- Sub-register `len` (`8`). -/
abbrev sLen : Fin 16 := subMap ReadBitsReg.len
/-- Sub-register `out` (`9`). -/
abbrev sOut : Fin 16 := subMap ReadBitsReg.out
end PermFwdReg

/-- Fixed `Cslib.WordRAM` program computing `(π i).val` from `PermAt` in at most `30`
Word-RAM instructions (`O(1)` worst-case time). -/
def permFwdCode : Code .standard 16 :=
  open PermFwdReg in
  let prep : Code .standard 16 := ram[
    tmp ← #4;
    sBase ← base + tmp;
    tmp ← #1;
    tmp ← base + tmp;
    sLen ← *tmp;
    sPos ← idx * sLen
  ]
  let fin : Code .standard 16 := ram[
    out ← sOut
  ]
  .seq prep (.seq (readBitsCode.rename subMap) fin)

/-- Plain-`ℕ` prep phase of `permFwdCode`. -/
private lemma permFwd_prep {w addr i wN bound : ℕ} {x : Data 16}
    (hbound : bound < 2 ^ w) (h1 : addr + 4 ≤ bound) (h2 : i * wN ≤ bound)
    (hbase : x.regs PermFwdReg.base = addr) (hidx : x.regs PermFwdReg.idx = i)
    (hm1 : x.mem (addr + 1) = wN) :
    ∃ x1, ExecWithin w (open PermFwdReg in ram[
        tmp ← #4; sBase ← base + tmp; tmp ← #1; tmp ← base + tmp; sLen ← *tmp; sPos ← idx * sLen])
        x x1 6 ∧
      x1.regs PermFwdReg.base = addr ∧ x1.regs PermFwdReg.idx = i ∧
      x1.regs PermFwdReg.sBase = addr + 4 ∧ x1.regs PermFwdReg.sLen = wN ∧
      x1.regs PermFwdReg.sPos = i * wN ∧ x1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf4 : Fits w 4 := hfit 4 (by omega)
  have hfb1 : Fits w (addr + 1) := hfit _ (by omega)
  have hfb4 : Fits w (addr + 4) := hfit _ (by omega)
  have hfp : Fits w (i * wN) := hfit _ h2
  wram_exec [hbase, hidx, hm1, hf1, hf4, hfb1, hfb4, hfp]
  wram_simp [hbase, hidx]

/-- Plain-`ℕ` final copy phase of `permFwdCode`. -/
private lemma permFwd_fin {w addr i val : ℕ} {x2 : Data 16}
    (h2_out : x2.regs PermFwdReg.sOut = val)
    (h2_base : x2.regs PermFwdReg.base = addr)
    (h2_idx : x2.regs PermFwdReg.idx = i) :
    ∃ y, ExecWithin w (open PermFwdReg in (ram[out ← sOut] : Code .standard 16)) x2 y 1 ∧
      y.regs PermFwdReg.out = val ∧ y.regs PermFwdReg.base = addr ∧
      y.regs PermFwdReg.idx = i ∧ y.mem = x2.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [h2_out]
  wram_simp [h2_base, h2_idx]

/-- `permFwdCode` computes `(π ⟨i, hi⟩).val` in at most `30` Word-RAM instructions without
modifying memory or input registers `base`, `idx`. -/
theorem permFwdCode_exec {n w addr i : ℕ} {π : Equiv.Perm (Fin n)} {t : ℕ} {x : Data 16}
    (hw : 4 ≤ w)
    (hbits_fit : Fits w (addr + (buildPermData π t).arrBits.length + 16))
    (hwN_lt : bitWidth n < w)
    (hi : i < n)
    (hlayout : PermAt addr w π t x.mem)
    (hbase : x.regs PermFwdReg.base = addr)
    (hidx : x.regs PermFwdReg.idx = i) :
    ∃ y, ExecWithin w permFwdCode x y 30 ∧
      y.regs PermFwdReg.out = (π ⟨i, hi⟩).val ∧
      y.regs PermFwdReg.base = addr ∧
      y.regs PermFwdReg.idx = i ∧
      y.mem = x.mem := by
  obtain ⟨_, hm1, _, _, hbitsAt, _⟩ := hlayout
  obtain ⟨hpos_le, hval⟩ := perm_readFwd_val π t hi
  have hbound : addr + (buildPermData π t).arrBits.length + 16 < 2 ^ w := hbits_fit
  unfold permFwdCode
  rcases permFwd_prep hbound (by omega) (by omega) hbase hidx hm1 with
    ⟨x1, hx1, h1_base, h1_idx, h1_sBase, h1_sLen, h1_sPos, h1_mem⟩
  have hfit_addr : Fits w (addr + 4 + wordCount w (buildPermData π t).arrBits.length) := by
    have := wordCount_le (nBits := (buildPermData π t).arrBits.length) (by omega : 1 ≤ w)
    change _ < 2 ^ w; omega
  rcases readBitsCode_exec (w := w) (base := addr + 4) (pos := i * bitWidth n) (len := bitWidth n)
      (bits := (buildPermData π t).arrBits) (x := x1.comap PermFwdReg.subMap) (by omega)
      (one_le_bitWidth n) hwN_lt hpos_le (h1_mem ▸ hbitsAt) hfit_addr
      (by change _ < 2 ^ w; omega) h1_sBase h1_sPos h1_sLen with
    ⟨z, hz, hz_out, _, _, _, hz_mem⟩
  set x2 := z.extend PermFwdReg.subMap x1
  have hx2 : ExecWithin w (readBitsCode.rename PermFwdReg.subMap) x1 x2 18 :=
    hz.rename PermFwdReg.subMap_injective
  have hkeep : ∀ r : Fin 16, r.val < 6 → x2.regs r = x1.regs r := by
    intro r hr; dsimp only [x2, Data.extend]; apply Function.extend_apply'
    rintro ⟨k, hk⟩; have := congrArg Fin.val hk; dsimp [PermFwdReg.subMap] at this; omega
  have h2_out : x2.regs PermFwdReg.sOut = (π ⟨i, hi⟩).val := by
    dsimp only [x2, Data.extend, PermFwdReg.sOut]
    rw [PermFwdReg.subMap_injective.extend_apply, hz_out, hval]
  rcases permFwd_fin h2_out ((hkeep _ (by decide)).trans h1_base)
      ((hkeep _ (by decide)).trans h1_idx) with ⟨y, hy, hy_out, hy_base, hy_idx, hy_mem⟩
  exact ⟨y, (hx1.seq (hx2.seq hy)).mono (by omega), hy_out, hy_base, hy_idx,
    hy_mem.trans (hz_mem.trans h1_mem)⟩

/-! ### Inverse Query `permInvCode` (`O(t)` Word-RAM Time) -/

/- Register indices for `permInvCode` (`Fin 32`). -/
namespace PermInvReg
/-- Input: base word address of `PermAt`. -/
abbrev base : Fin 32 := 0
/-- Input: target `j < n`. -/
abbrev target : Fin 32 := 1
/-- Output: `(π.symm ⟨j, hj⟩).val`. -/
abbrev out : Fin 32 := 2
/-- Current vertex `u`. -/
abbrev cur : Fin 32 := 3
/-- Forward neighbor `nxt = π u`. -/
abbrev nxt : Fin 32 := 4
/-- Loop continuation flag (`1` while running, `0` when stopped). -/
abbrev run : Fin 32 := 5
/-- Constant `0`. -/
abbrev rZero : Fin 32 := 6
/-- Constant `1`. -/
abbrev rOne : Fin 32 := 7
/-- Cached `addrRank`. -/
abbrev rRank : Fin 32 := 8
/-- Scratch `bit` (`B[v]`). -/
abbrev rBit : Fin 32 := 9
/-- Scratch temp 1. -/
abbrev t1 : Fin 32 := 10
/-- Scratch temp 2. -/
abbrev t2 : Fin 32 := 11
/-- Injective register map embedding `ReadBitsReg` (`Fin 10`) into registers `12..21`. -/
def bitsMap : Fin 10 → Fin 32 := fun k ↦ ⟨12 + k.val, by omega⟩
/-- `bitsMap` is injective. -/
theorem bitsMap_injective : Function.Injective bitsMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [bitsMap] at this; omega
/-- Injective register map embedding `PermFwdReg` (`Fin 16`) into registers `12..27`. -/
def fwdMap : Fin 16 → Fin 32 := fun k ↦ ⟨12 + k.val, by omega⟩
/-- `fwdMap` is injective. -/
theorem fwdMap_injective : Function.Injective fwdMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [fwdMap] at this; omega
/-- Injective register map embedding `BinRankReg` (`Fin 20`) into registers `12..31`. -/
def rankMap : Fin 20 → Fin 32 := fun k ↦ ⟨12 + k.val, by omega⟩
/-- `rankMap` is injective. -/
theorem rankMap_injective : Function.Injective rankMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rankMap] at this; omega
end PermInvReg

/-- Subroutine reading 1-bit `B[rBit]` into `rBit`. -/
private def permInvReadBitSub : Code .standard 32 :=
  open PermInvReg in
  let rbBase : Fin 32 := bitsMap ReadBitsReg.base
  let rbPos : Fin 32 := bitsMap ReadBitsReg.pos
  let rbLen : Fin 32 := bitsMap ReadBitsReg.len
  let rbOut : Fin 32 := bitsMap ReadBitsReg.out
  .seq (ram[t1 ← #8; rbBase ← rRank + t1; rbPos ← rBit; rbLen ← rOne])
    (.seq (readBitsCode.rename bitsMap) (ram[rBit ← rbOut]))

/-- Subroutine computing `nxt ← π(cur)`. -/
private def permInvFwdToNxt : Code .standard 32 :=
  open PermInvReg in
  let pfBase : Fin 32 := fwdMap PermFwdReg.base
  let pfIdx : Fin 32 := fwdMap PermFwdReg.idx
  let pfOut : Fin 32 := fwdMap PermFwdReg.out
  .seq (ram[pfBase ← base; pfIdx ← cur])
    (.seq (permFwdCode.rename fwdMap) (ram[nxt ← pfOut]))

/-- Subroutine jumping `cur ← back[binRank1(rRank, cur)]`. -/
private def permInvJumpCurSub : Code .standard 32 :=
  open PermInvReg in
  let rbBase : Fin 32 := bitsMap ReadBitsReg.base
  let rbPos : Fin 32 := bitsMap ReadBitsReg.pos
  let rbLen : Fin 32 := bitsMap ReadBitsReg.len
  let rbOut : Fin 32 := bitsMap ReadBitsReg.out
  let brBase : Fin 32 := rankMap BinRankReg.base
  let brIdx : Fin 32 := rankMap BinRankReg.idx
  let brOut : Fin 32 := rankMap BinRankReg.out
  .seq (ram[brBase ← rRank; brIdx ← cur])
    (.seq (binRank1Code.rename rankMap)
      (.seq (ram[
          rbPos ← brOut;
          t1 ← #4; rbBase ← base + t1;
          t1 ← #1; t1 ← base + t1; rbLen ← *t1;
          t1 ← #2; t1 ← base + t1; t2 ← *t1;
          rbPos ← rbPos * rbLen; rbPos ← t2 + rbPos])
        (.seq (readBitsCode.rename bitsMap) (ram[cur ← rbOut]))))

/-- Subroutine computing `nxt ← π(cur)` and setting `run := (nxt ≠ target)`. -/
private def permInvStepFwdSub : Code .standard 32 :=
  open PermInvReg in
  .seq permInvFwdToNxt (.branch (.eq nxt target) (ram[run ← rZero]) (ram[run ← rOne]))

/-- Loop 2: forward walk after a shortcut jump until `nxt = target`. -/
private def permInvLoop2 : Code .standard 32 :=
  open PermInvReg in
  .seq permInvStepFwdSub (.loop (.lt rZero run) (.seq (ram[cur ← nxt]) permInvStepFwdSub))

/-- Loop 1 check: sets `run := 0` iff `nxt = target ∨ B[nxt] = 1`. -/
private def permInvLoop1Check : Code .standard 32 :=
  open PermInvReg in
  let checkNxtBit : Code .standard 32 :=
    .seq (ram[rBit ← nxt])
      (.seq permInvReadBitSub
        (.branch (.eq rBit rOne) (ram[run ← rZero]) (ram[run ← rOne])))
  .branch (.eq nxt target) (ram[run ← rZero]) checkNxtBit

/-- Loop 1 body: advance `cur ← nxt`, compute `nxt ← π(cur)`, run `permInvLoop1Check`. -/
private def permInvLoop1Body : Code .standard 32 :=
  open PermInvReg in
  .seq (ram[cur ← nxt]) (.seq permInvFwdToNxt permInvLoop1Check)

/-- Fixed `Cslib.WordRAM` program computing `(π.symm j).val` from `PermAt` in at most
`260 + 140 * t` Word-RAM instructions (worst-case `O(t)` time, at most one `binRank1Code` call). -/
def permInvCode : Code .standard 32 :=
  open PermInvReg in
  let markedBranch : Code .standard 32 :=
    .seq permInvJumpCurSub (.seq permInvLoop2 (ram[out ← cur]))
  let unmarkedBranch : Code .standard 32 :=
    .seq permInvFwdToNxt
      (.seq permInvLoop1Check
        (.seq (.loop (.lt rZero run) permInvLoop1Body)
          (.branch (.eq nxt target) (ram[out ← cur])
            (.seq (ram[cur ← nxt])
              (.seq permInvJumpCurSub (.seq permInvLoop2 (ram[out ← cur])))))))
  .seq (ram[
      rZero ← #0; rOne ← #1; cur ← target;
      t1 ← #3; t1 ← base + t1; rRank ← *t1; rBit ← target])
    (.seq permInvReadBitSub (.branch (.eq rBit rOne) markedBranch unmarkedBranch))

/-! ### Plain-`ℕ` Micro-Phase Helpers for `permInvCode` -/

private lemma permInv_keep_lt12 {r' : ℕ} (f : Fin r' → Fin 32) (hf : ∀ k, 12 ≤ (f k).val)
    (z : Data r') (u : Data 32) (r : Fin 32) (hr : r.val < 12) :
    (z.extend f u).regs r = u.regs r := by
  dsimp only [Data.extend]
  apply Function.extend_apply'
  rintro ⟨k, hk⟩
  have := congrArg Fin.val hk
  have := hf k
  omega

private lemma permInv_copyReg {w val : ℕ} {dst src : Fin 32} {u : Data 32}
    (hsrc : u.regs src = val) :
    ∃ z, ExecWithin w (ram[dst ← src] : Code .standard 32) u z 1 ∧
      z.regs dst = val ∧ (∀ r : Fin 32, r ≠ dst → z.regs r = u.regs r) ∧ z.mem = u.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [hsrc]
  refine ⟨by wram_simp, ?_, rfl⟩
  intro r hr; simp [Data.set_regs_of_ne hr]

private lemma permInv_entry {w addr j addrRank bound : ℕ} {x : Data 32}
    (hbound : bound < 2 ^ w) (h1 : addr + 3 ≤ bound)
    (hbase : x.regs PermInvReg.base = addr) (htarget : x.regs PermInvReg.target = j)
    (hm3 : x.mem (addr + 3) = addrRank) :
    ∃ u1, ExecWithin w (open PermInvReg in ram[
        rZero ← #0; rOne ← #1; cur ← target;
        t1 ← #3; t1 ← base + t1; rRank ← *t1; rBit ← target]) x u1 7 ∧
      u1.regs PermInvReg.base = addr ∧ u1.regs PermInvReg.target = j ∧
      u1.regs PermInvReg.cur = j ∧ u1.regs PermInvReg.rZero = 0 ∧
      u1.regs PermInvReg.rOne = 1 ∧ u1.regs PermInvReg.rRank = addrRank ∧
      u1.regs PermInvReg.rBit = j ∧ u1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf0 : Fits w 0 := hfit 0 (by omega)
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf3 : Fits w 3 := hfit 3 (by omega)
  have hfb3 : Fits w (addr + 3) := hfit _ h1
  wram_exec [hbase, htarget, hm3, hf0, hf1, hf3, hfb3]
  wram_simp [hbase, htarget]

private lemma permInv_readBitPrep {w addrRank v bound : ℕ} {u : Data 32}
    (hbound : bound < 2 ^ w) (h1 : addrRank + 8 ≤ bound)
    (hrR : u.regs PermInvReg.rRank = addrRank) (hr1 : u.regs PermInvReg.rOne = 1)
    (hrB : u.regs PermInvReg.rBit = v) :
    ∃ u1, ExecWithin w (open PermInvReg in
        let rbBase : Fin 32 := bitsMap ReadBitsReg.base
        let rbPos : Fin 32 := bitsMap ReadBitsReg.pos
        let rbLen : Fin 32 := bitsMap ReadBitsReg.len
        ram[t1 ← #8; rbBase ← rRank + t1; rbPos ← rBit; rbLen ← rOne]) u u1 4 ∧
      u1.regs (PermInvReg.bitsMap ReadBitsReg.base) = addrRank + 8 ∧
      u1.regs (PermInvReg.bitsMap ReadBitsReg.pos) = v ∧
      u1.regs (PermInvReg.bitsMap ReadBitsReg.len) = 1 ∧
      (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.t1 → u1.regs r = u.regs r) ∧
      u1.mem = u.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf8 : Fits w 8 := hfit 8 (by omega)
  have hfa8 : Fits w (addrRank + 8) := hfit _ h1
  wram_exec [hrR, hrB, hr1, hf8, hfa8]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, ?_, rfl⟩
  intro r hr hne
  have hne1 : r ≠ PermInvReg.bitsMap ReadBitsReg.len := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  have hne2 : r ≠ PermInvReg.bitsMap ReadBitsReg.pos := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  have hne3 : r ≠ PermInvReg.bitsMap ReadBitsReg.base := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  simp [Data.set_regs_of_ne, hne, hne1, hne2, hne3]

private lemma permInv_fwdPrep {w addr v : ℕ} {u : Data 32}
    (hub : u.regs PermInvReg.base = addr) (huc : u.regs PermInvReg.cur = v) :
    ∃ u1, ExecWithin w (open PermInvReg in
        let pfBase : Fin 32 := fwdMap PermFwdReg.base
        let pfIdx : Fin 32 := fwdMap PermFwdReg.idx
        (ram[pfBase ← base; pfIdx ← cur] : Code .standard 32)) u u1 2 ∧
      u1.regs (PermInvReg.fwdMap PermFwdReg.base) = addr ∧
      u1.regs (PermInvReg.fwdMap PermFwdReg.idx) = v ∧
      (∀ r : Fin 32, r.val < 12 → u1.regs r = u.regs r) ∧ u1.mem = u.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [hub, huc]
  refine ⟨by wram_simp, by wram_simp, ?_, rfl⟩
  intro r hr
  have hne1 : r ≠ PermInvReg.fwdMap PermFwdReg.idx := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.fwdMap] at this; omega
  have hne2 : r ≠ PermInvReg.fwdMap PermFwdReg.base := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.fwdMap] at this; omega
  simp [Data.set_regs_of_ne, hne1, hne2]

private lemma permInv_rankPrep {w addrRank v : ℕ} {u : Data 32}
    (hrR : u.regs PermInvReg.rRank = addrRank) (huc : u.regs PermInvReg.cur = v) :
    ∃ u1, ExecWithin w (open PermInvReg in
        let brBase : Fin 32 := rankMap BinRankReg.base
        let brIdx : Fin 32 := rankMap BinRankReg.idx
        (ram[brBase ← rRank; brIdx ← cur] : Code .standard 32)) u u1 2 ∧
      u1.regs (PermInvReg.rankMap BinRankReg.base) = addrRank ∧
      u1.regs (PermInvReg.rankMap BinRankReg.idx) = v ∧
      (∀ r : Fin 32, r.val < 12 → u1.regs r = u.regs r) ∧ u1.mem = u.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [hrR, huc]
  refine ⟨by wram_simp, by wram_simp, ?_, rfl⟩
  intro r hr
  have hne1 : r ≠ PermInvReg.rankMap BinRankReg.idx := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.rankMap] at this; omega
  have hne2 : r ≠ PermInvReg.rankMap BinRankReg.base := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.rankMap] at this; omega
  simp [Data.set_regs_of_ne, hne1, hne2]

private lemma permInv_jumpBitsPrep {w addr wN offBack rk bound : ℕ} {u2 : Data 32}
    (hbound : bound < 2 ^ w) (h1 : addr + 4 ≤ bound) (h2 : offBack + rk * wN ≤ bound)
    (h2_base : u2.regs PermInvReg.base = addr)
    (h2_out : u2.regs (PermInvReg.rankMap BinRankReg.out) = rk)
    (hm1 : u2.mem (addr + 1) = wN) (hm2 : u2.mem (addr + 2) = offBack) :
    ∃ u3, ExecWithin w (open PermInvReg in
        let rbBase : Fin 32 := bitsMap ReadBitsReg.base
        let rbPos : Fin 32 := bitsMap ReadBitsReg.pos
        let rbLen : Fin 32 := bitsMap ReadBitsReg.len
        let brOut : Fin 32 := rankMap BinRankReg.out
        ram[rbPos ← brOut;
          t1 ← #4; rbBase ← base + t1;
          t1 ← #1; t1 ← base + t1; rbLen ← *t1;
          t1 ← #2; t1 ← base + t1; t2 ← *t1;
          rbPos ← rbPos * rbLen; rbPos ← t2 + rbPos]) u2 u3 11 ∧
      u3.regs (PermInvReg.bitsMap ReadBitsReg.base) = addr + 4 ∧
      u3.regs (PermInvReg.bitsMap ReadBitsReg.pos) = offBack + rk * wN ∧
      u3.regs (PermInvReg.bitsMap ReadBitsReg.len) = wN ∧
      (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.t1 → r ≠ PermInvReg.t2 → u3.regs r = u2.regs r) ∧
      u3.mem = u2.mem := by
  have hfit : ∀ y, y ≤ bound → Fits w y := fun y hy ↦ by change y < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hf4 : Fits w 4 := hfit 4 (by omega)
  have hfb1 : Fits w (addr + 1) := hfit _ (by omega)
  have hfb2 : Fits w (addr + 2) := hfit _ (by omega)
  have hfb4 : Fits w (addr + 4) := hfit _ h1
  have hfm : Fits w (rk * wN) := hfit _ (by omega)
  have hfp : Fits w (offBack + rk * wN) := hfit _ h2
  wram_exec [h2_base, h2_out, hm1, hm2, hf1, hf2, hf4, hfb1, hfb2, hfb4, hfm, hfp]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, ?_, rfl⟩
  intro r hr hnt1 hnt2
  have hne1 : r ≠ PermInvReg.bitsMap ReadBitsReg.pos := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  have hne2 : r ≠ PermInvReg.bitsMap ReadBitsReg.len := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  have hne3 : r ≠ PermInvReg.bitsMap ReadBitsReg.base := by
    intro h; have := congrArg Fin.val h; dsimp [PermInvReg.bitsMap] at this; omega
  simp only [Data.set_regs_of_ne hne1, Data.set_regs_of_ne hnt2, Data.set_regs_of_ne hnt1,
    Data.set_regs_of_ne hne2, Data.set_regs_of_ne hne3]

/-- **Lemma 9 (`lem:perm`, `main.tex:348-355`, Munro–Raman–Raman–Rao 2012)**:
`permInvCode` computes `(π.symm ⟨j, hj⟩).val` in at most `260 + 140 * t` Word-RAM instructions
(`O(t) = O(f(n))` time) without modifying memory or input registers `base`, `target`. -/
theorem permInvCode_exec {n w addr j t : ℕ} {π : Equiv.Perm (Fin n)} {x : Data 32}
    (ht : 1 ≤ t)
    (hw : 5 ≤ w)
    (hfit_tot : Fits w (addr + permRankOffset w π t +
      (buildBinRankData (permShortcutBits π t)).bits.length +
      (buildPermData π t).arrBits.length + 32))
    (hwN_lt : bitWidth n < w)
    (hb_lt : rankBlockSize n < w)
    (hs_lt : bitWidth (rankSuperSize n) < w)
    (hwb_lt : bitWidth (rankBlockSize n) < w)
    (hj : j < n)
    (hlayout : PermAt addr w π t x.mem)
    (hbase : x.regs PermInvReg.base = addr)
    (htarget : x.regs PermInvReg.target = j) :
    ∃ y, ExecWithin w permInvCode x y (260 + 140 * t) ∧
      y.regs PermInvReg.out = (π.symm ⟨j, hj⟩).val ∧
      y.regs PermInvReg.base = addr ∧
      y.regs PermInvReg.target = j ∧
      y.mem = x.mem := by
  set addrRank := addr + permRankOffset w π t
  have hBlen : (permShortcutBits π t).length = n := length_permShortcutBits π t
  have ⟨_, hm1, hm2, hm3, hbitsAt, hrankAt⟩ := hlayout
  have hrankBits : BitsAt (addrRank + 8) w (buildBinRankData (permShortcutBits π t)).bits x.mem :=
    binRankAt_bitsAt hrankAt
  have hbound : addr + permRankOffset w π t +
      (buildBinRankData (permShortcutBits π t)).bits.length +
      (buildPermData π t).arrBits.length + 32 < 2 ^ w := hfit_tot
  have hfit_rankAddr :
      Fits w (addrRank + 8 +
        wordCount w (buildBinRankData (permShortcutBits π t)).bits.length) := by
    have := wordCount_le (nBits := (buildBinRankData (permShortcutBits π t)).bits.length)
      (by omega : 1 ≤ w)
    change _ < 2 ^ w; omega
  have hfit_arrAddr : Fits w (addr + 4 + wordCount w (buildPermData π t).arrBits.length) := by
    have := wordCount_le (nBits := (buildPermData π t).arrBits.length) (by omega : 1 ≤ w)
    change _ < 2 ^ w; omega
  -- (A) `permInvReadBitSub` specification (`≤ 23` instrs).
  have hreadBit : ∀ (u : Data 32) (v : ℕ) (hv : v < n),
      u.mem = x.mem → u.regs PermInvReg.rRank = addrRank →
      u.regs PermInvReg.rOne = 1 → u.regs PermInvReg.rBit = v →
      ∃ z, ExecWithin w permInvReadBitSub u z 23 ∧
        z.regs PermInvReg.rBit = (if isPermShortcut π t ⟨v, hv⟩ then 1 else 0) ∧
        (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.rBit → r ≠ PermInvReg.t1 →
          z.regs r = u.regs r) ∧
        z.mem = x.mem := by
    intro u v hv hmem hrR hr1 hrB
    obtain ⟨hpos_bd, hbit_val⟩ := perm_readBit_val π t hv
    unfold permInvReadBitSub
    rcases permInv_readBitPrep hbound (by omega) hrR hr1 hrB with
      ⟨u1, hu1, h1b, h1p, h1l, h1k, h1m⟩
    rw [hmem] at h1m
    rcases readBitsCode_exec (w := w) (base := addrRank + 8) (pos := v) (len := 1)
        (bits := (buildBinRankData (permShortcutBits π t)).bits)
        (x := u1.comap PermInvReg.bitsMap) (by omega) le_rfl (by omega) hpos_bd
        (h1m ▸ hrankBits) hfit_rankAddr (by change _ < 2 ^ w; omega) h1b h1p h1l with
      ⟨w1, hw1, hw1_out, _, _, _, hw1_m⟩
    set u2 := w1.extend PermInvReg.bitsMap u1
    have hu2 : ExecWithin w (readBitsCode.rename PermInvReg.bitsMap) u1 u2 18 :=
      hw1.rename PermInvReg.bitsMap_injective
    have h2_out : u2.regs (PermInvReg.bitsMap ReadBitsReg.out) =
        if isPermShortcut π t ⟨v, hv⟩ then 1 else 0 := by
      dsimp only [u2, Data.extend]
      rw [PermInvReg.bitsMap_injective.extend_apply, hw1_out, hbit_val]
    rcases permInv_copyReg (dst := PermInvReg.rBit) h2_out with ⟨z, hz, hzb, hzk, hzm⟩
    refine ⟨z, (hu1.seq (hu2.seq hz)).mono (by omega), hzb, ?_, hzm.trans (hw1_m.trans h1m)⟩
    intro r hr hnb hnt
    exact (hzk r hnb).trans
      ((permInv_keep_lt12 PermInvReg.bitsMap
        (fun _ ↦ by dsimp [PermInvReg.bitsMap]; omega) w1 u1 r hr).trans (h1k r hr hnt))
  -- (B) `permInvFwdToNxt` specification (`≤ 33` instrs).
  have hfwdToNxt : ∀ (u : Data 32) (v : Fin n),
      u.mem = x.mem → u.regs PermInvReg.base = addr → u.regs PermInvReg.cur = v.val →
      ∃ z, ExecWithin w permInvFwdToNxt u z 33 ∧
        z.regs PermInvReg.nxt = (π v).val ∧
        (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.nxt → z.regs r = u.regs r) ∧
        z.mem = x.mem := by
    intro u v hmem hub huc
    unfold permInvFwdToNxt
    rcases permInv_fwdPrep hub huc with ⟨u1, hu1, h1b, h1i, h1k, h1m⟩
    rw [hmem] at h1m
    rcases permFwdCode_exec (w := w) (addr := addr) (i := v.val) (π := π) (t := t)
        (x := u1.comap PermInvReg.fwdMap) (by omega) (by change _ < 2 ^ w; omega) hwN_lt v.isLt
        (h1m ▸ hlayout) h1b h1i with
      ⟨w1, hw1, hw1_out, _, _, hw1_m⟩
    set u2 := w1.extend PermInvReg.fwdMap u1
    have hu2 : ExecWithin w (permFwdCode.rename PermInvReg.fwdMap) u1 u2 30 :=
      hw1.rename PermInvReg.fwdMap_injective
    have h2_out : u2.regs (PermInvReg.fwdMap PermFwdReg.out) = (π v).val := by
      dsimp only [u2, Data.extend]
      rw [PermInvReg.fwdMap_injective.extend_apply, hw1_out]
    rcases permInv_copyReg (dst := PermInvReg.nxt) h2_out with ⟨z, hz, hzn, hzk, hzm⟩
    refine ⟨z, (hu1.seq (hu2.seq hz)).mono (by omega), hzn, ?_, hzm.trans (hw1_m.trans h1m)⟩
    intro r hr hnn
    exact (hzk r hnn).trans
      ((permInv_keep_lt12 PermInvReg.fwdMap
        (fun _ ↦ by dsimp [PermInvReg.fwdMap]; omega) w1 u1 r hr).trans (h1k r hr))
  -- (C) `permInvJumpCurSub` specification (`≤ 155` instrs).
  have hjumpCur : ∀ (u : Data 32) (v : Fin n),
      isPermShortcut π t v = true →
      u.mem = x.mem → u.regs PermInvReg.base = addr → u.regs PermInvReg.rRank = addrRank →
      u.regs PermInvReg.cur = v.val →
      ∃ z, ExecWithin w permInvJumpCurSub u z 155 ∧
        z.regs PermInvReg.cur = (permBackTarget π t v).val ∧
        (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.cur → r ≠ PermInvReg.t1 →
          r ≠ PermInvReg.t2 → z.regs r = u.regs r) ∧
        z.mem = x.mem := by
    intro u v hmark hmem hub hrR huc
    obtain ⟨hback_pos, hback_val⟩ := perm_readBack_val π t v.isLt hmark
    set rk := bitRank1 (permShortcutBits π t) v.val
    unfold permInvJumpCurSub
    rcases permInv_rankPrep hrR huc with ⟨u1, hu1, h1b, h1i, h1k, h1m⟩
    rw [hmem] at h1m
    rcases binRank1Code_exec (w := w) (addr := addrRank) (i := v.val) (B := permShortcutBits π t)
        (x := u1.comap PermInvReg.rankMap) (by omega) (by change _ < 2 ^ w; omega)
        (by rw [hBlen]; exact hwN_lt) (by rw [hBlen]; exact hb_lt)
        (by rw [hBlen]; exact hs_lt) (by rw [hBlen]; exact hwb_lt)
        (by rw [hBlen]; exact v.isLt.le) (h1m ▸ hrankAt) h1b h1i with
      ⟨w1, hw1, hw1_out, _, _, hw1_m⟩
    set u2 := w1.extend PermInvReg.rankMap u1
    have hu2 : ExecWithin w (binRank1Code.rename PermInvReg.rankMap) u1 u2 120 :=
      hw1.rename PermInvReg.rankMap_injective
    have h2_out : u2.regs (PermInvReg.rankMap BinRankReg.out) = rk := by
      dsimp only [u2, Data.extend]
      rw [PermInvReg.rankMap_injective.extend_apply, hw1_out]
    have h2_mem : u2.mem = x.mem := hw1_m.trans h1m
    have h2_keep : ∀ r : Fin 32, r.val < 12 → u2.regs r = u.regs r := fun r hr ↦
      (permInv_keep_lt12 PermInvReg.rankMap
        (fun _ ↦ by dsimp [PermInvReg.rankMap]; omega) w1 u1 r hr).trans (h1k r hr)
    rcases permInv_jumpBitsPrep hbound (by omega) (by omega)
        ((h2_keep _ (by decide)).trans hub) h2_out (h2_mem ▸ hm1) (h2_mem ▸ hm2) with
      ⟨u3, hu3, h3b, h3p, h3l, h3k, h3m⟩
    rw [h2_mem] at h3m
    rcases readBitsCode_exec (w := w) (base := addr + 4)
        (pos := permOffBack n + rk * bitWidth n) (len := bitWidth n)
        (bits := (buildPermData π t).arrBits) (x := u3.comap PermInvReg.bitsMap) (by omega)
        (one_le_bitWidth n) hwN_lt hback_pos (h3m ▸ hbitsAt) hfit_arrAddr
        (by change _ < 2 ^ w; omega) h3b h3p h3l with
      ⟨w2, hw2, hw2_out, _, _, _, hw2_m⟩
    set u4 := w2.extend PermInvReg.bitsMap u3
    have hu4 : ExecWithin w (readBitsCode.rename PermInvReg.bitsMap) u3 u4 18 :=
      hw2.rename PermInvReg.bitsMap_injective
    have h4_out : u4.regs (PermInvReg.bitsMap ReadBitsReg.out) = (permBackTarget π t v).val := by
      dsimp only [u4, Data.extend]
      rw [PermInvReg.bitsMap_injective.extend_apply, hw2_out, hback_val]
    rcases permInv_copyReg (dst := PermInvReg.cur) h4_out with ⟨z, hz, hzc, hzk, hzm⟩
    refine ⟨z, (hu1.seq (hu2.seq (hu3.seq (hu4.seq hz)))).mono (by omega), hzc, ?_,
      hzm.trans (hw2_m.trans h3m)⟩
    intro r hr hnc hnt1 hnt2
    exact (hzk r hnc).trans
      ((permInv_keep_lt12 PermInvReg.bitsMap
        (fun _ ↦ by dsimp [PermInvReg.bitsMap]; omega) w2 u3 r hr).trans
        ((h3k r hr hnt1 hnt2).trans (h2_keep r hr)))
  -- (D) `permInvStepFwdSub` & `permInvLoop2` specifications.
  have hstepFwd : ∀ (u : Data 32) (v : Fin n),
      u.mem = x.mem → u.regs PermInvReg.base = addr → u.regs PermInvReg.target = j →
      u.regs PermInvReg.rZero = 0 → u.regs PermInvReg.rOne = 1 → u.regs PermInvReg.cur = v.val →
      ∃ z, ExecWithin w permInvStepFwdSub u z 36 ∧
        z.regs PermInvReg.nxt = (π v).val ∧
        z.regs PermInvReg.run = (if (π v).val = j then 0 else 1) ∧
        (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.nxt → r ≠ PermInvReg.run →
          z.regs r = u.regs r) ∧
        z.mem = x.mem := by
    intro u v hmem hub hut hr0 hr1 huc
    unfold permInvStepFwdSub
    rcases hfwdToNxt u v hmem hub huc with ⟨u1, hu1, h1n, h1k, h1m⟩
    by_cases heq : (π v).val = j
    · rcases permInv_copyReg (dst := PermInvReg.run)
          ((h1k _ (by decide) (by decide)).trans hr0) with ⟨z, hz, hzr, hzk, hzm⟩
      exact ⟨z, (hu1.seq (hz.branch_pos (cond := .eq PermInvReg.nxt PermInvReg.target)
          (by change u1.regs PermInvReg.nxt = u1.regs PermInvReg.target
              rw [h1n, (h1k _ (by decide) (by decide)).trans hut, heq]))).mono (by omega),
        (hzk _ (by decide)).trans h1n, by simp [heq, hzr],
        fun r hr hnn hnr ↦ (hzk r hnr).trans (h1k r hr hnn), hzm.trans h1m⟩
    · rcases permInv_copyReg (dst := PermInvReg.run)
          ((h1k _ (by decide) (by decide)).trans hr1) with ⟨z, hz, hzr, hzk, hzm⟩
      exact ⟨z, (hu1.seq (hz.branch_neg (cond := .eq PermInvReg.nxt PermInvReg.target)
          (by change u1.regs PermInvReg.nxt ≠ u1.regs PermInvReg.target
              rw [h1n, (h1k _ (by decide) (by decide)).trans hut]; exact heq))).mono (by omega),
        (hzk _ (by decide)).trans h1n, by simp [heq, hzr],
        fun r hr hnn hnr ↦ (hzk r hnr).trans (h1k r hr hnn), hzm.trans h1m⟩
  have hloop2 : ∀ (K : ℕ) (start : Fin n) (u : Data 32),
      π^[K + 1] start = ⟨j, hj⟩ →
      (∀ k < K, π^[k + 1] start ≠ ⟨j, hj⟩) →
      u.mem = x.mem → u.regs PermInvReg.base = addr → u.regs PermInvReg.target = j →
      u.regs PermInvReg.rZero = 0 → u.regs PermInvReg.rOne = 1 →
      u.regs PermInvReg.cur = start.val →
      ∃ z, ExecWithin w permInvLoop2 u z (40 * (K + 1)) ∧
        z.regs PermInvReg.cur = (π.symm ⟨j, hj⟩).val ∧
        z.regs PermInvReg.base = addr ∧ z.regs PermInvReg.target = j ∧ z.mem = x.mem := by
    intro K start u hhit hne hmem hub hut hr0 hr1 huc
    unfold permInvLoop2
    have hind : ∀ (m : ℕ) (v : Fin n) (u' : Data 32),
        π^[m + 1] v = ⟨j, hj⟩ → (∀ k < m, π^[k + 1] v ≠ ⟨j, hj⟩) →
        u'.mem = x.mem → u'.regs PermInvReg.base = addr → u'.regs PermInvReg.target = j →
        u'.regs PermInvReg.rZero = 0 → u'.regs PermInvReg.rOne = 1 →
        u'.regs PermInvReg.cur = v.val → u'.regs PermInvReg.nxt = (π v).val →
        u'.regs PermInvReg.run = (if (π v).val = j then 0 else 1) →
        ∃ z, ExecWithin w (.loop (.lt PermInvReg.rZero PermInvReg.run)
            (.seq (open PermInvReg in ram[cur ← nxt]) permInvStepFwdSub)) u' z (40 * m + 2) ∧
          z.regs PermInvReg.cur = (π.symm ⟨j, hj⟩).val ∧
          z.regs PermInvReg.base = addr ∧ z.regs PermInvReg.target = j ∧ z.mem = x.mem := by
      intro m
      induction m with
      | zero =>
        intro v u' hhit' _ hmem' hub' hut' hr0' _ huc' _ hur'
        have hpv : π v = ⟨j, hj⟩ := by simpa using hhit'
        have hv_symm : v = π.symm ⟨j, hj⟩ := by rw [← hpv, Equiv.symm_apply_apply]
        have hr_zero : u'.regs PermInvReg.run = 0 := by
          rw [hur', show (π v).val = j from congrArg Fin.val hpv]; simp
        have hexit := ExecWithin.loop_exit (w := w)
          (cond := .lt PermInvReg.rZero PermInvReg.run)
          (body := .seq (open PermInvReg in ram[cur ← nxt]) permInvStepFwdSub)
          (by change ¬ u'.regs _ < u'.regs _; rw [hr0', hr_zero]; omega)
        exact ⟨u', hexit.mono (by omega), by rw [huc', hv_symm], hub', hut', hmem'⟩
      | succ m ih =>
        intro v u' hhit' hne' hmem' hub' hut' hr0' hr1' _ hun' hur'
        have hpv_ne : (π v).val ≠ j := fun h ↦ hne' 0 (by omega) (by simpa using Fin.ext h)
        have hr_one : u'.regs PermInvReg.run = 1 := by rw [hur']; simp [hpv_ne]
        rcases permInv_copyReg (dst := PermInvReg.cur) hun' with ⟨u1, hu1, h1c, h1k, h1m⟩
        rw [hmem'] at h1m
        rcases hstepFwd u1 (π v) h1m ((h1k _ (by decide)).trans hub')
            ((h1k _ (by decide)).trans hut') ((h1k _ (by decide)).trans hr0')
            ((h1k _ (by decide)).trans hr1') h1c with ⟨u2, hu2, h2n, h2r, h2k, h2m⟩
        rcases ih (π v) u2 (by rwa [← Function.iterate_succ_apply])
            (fun k hk ↦ by rw [← Function.iterate_succ_apply]; exact hne' (k + 1) (by omega))
            h2m ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hub'))
            ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hut'))
            ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr0'))
            ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr1'))
            ((h2k _ (by decide) (by decide) (by decide)).trans h1c) h2n h2r with
          ⟨z, hz, hzc, hzb, hzt, hzm⟩
        have hiter := ExecWithin.loop_iter
          (by change u'.regs _ < u'.regs _; rw [hr0', hr_one]; omega) (hu1.seq hu2) hz
        exact ⟨z, hiter.mono (by omega), hzc, hzb, hzt, hzm⟩
    rcases hstepFwd u start hmem hub hut hr0 hr1 huc with ⟨u1, hu1, h1n, h1r, h1k, h1m⟩
    rcases hind K start u1 hhit hne h1m
        ((h1k _ (by decide) (by decide) (by decide)).trans hub)
        ((h1k _ (by decide) (by decide) (by decide)).trans hut)
        ((h1k _ (by decide) (by decide) (by decide)).trans hr0)
        ((h1k _ (by decide) (by decide) (by decide)).trans hr1)
        ((h1k _ (by decide) (by decide) (by decide)).trans huc) h1n h1r with
      ⟨z, hz, hzc, hzb, hzt, hzm⟩
    exact ⟨z, (hu1.seq hz).mono (by omega), hzc, hzb, hzt, hzm⟩
  -- (E) `permInvLoop1Check` & Loop 1 induction specifications.
  have hloop1Check : ∀ (u : Data 32) (wn : Fin n),
      u.mem = x.mem → u.regs PermInvReg.target = j → u.regs PermInvReg.rZero = 0 →
      u.regs PermInvReg.rOne = 1 → u.regs PermInvReg.rRank = addrRank →
      u.regs PermInvReg.nxt = wn.val →
      ∃ z, ExecWithin w permInvLoop1Check u z 30 ∧
        z.regs PermInvReg.run =
          (if wn.val = j ∨ isPermShortcut π t wn = true then 0 else 1) ∧
        (∀ r : Fin 32, r.val < 12 → r ≠ PermInvReg.run → r ≠ PermInvReg.rBit →
          r ≠ PermInvReg.t1 → z.regs r = u.regs r) ∧
        z.mem = x.mem := by
    intro u wn hmem hut hr0 hr1 hrR hun
    unfold permInvLoop1Check
    by_cases hnj : wn.val = j
    · rcases permInv_copyReg (dst := PermInvReg.run) hr0 with ⟨z, hz, hzr, hzk, hzm⟩
      exact ⟨z, (hz.branch_pos (cond := .eq PermInvReg.nxt PermInvReg.target)
          (by change u.regs PermInvReg.nxt = u.regs PermInvReg.target; rw [hun, hut, hnj])).mono
          (by omega),
        by simp [hnj, hzr], fun r _ hnr _ _ ↦ hzk r hnr, hzm.trans hmem⟩
    · rcases permInv_copyReg (dst := PermInvReg.rBit) hun with ⟨u1, hu1, h1bit, h1k, h1m⟩
      rw [hmem] at h1m
      rcases hreadBit u1 wn.val wn.isLt h1m ((h1k _ (by decide)).trans hrR)
          ((h1k _ (by decide)).trans hr1) h1bit with ⟨u2, hu2, h2bit, h2k, h2m⟩
      by_cases hmw : isPermShortcut π t wn = true
      · rcases permInv_copyReg (dst := PermInvReg.run)
            ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr0)) with
          ⟨z, hz, hzr, hzk, hzm⟩
        exact ⟨z, ((hu1.seq (hu2.seq (hz.branch_pos (cond := .eq PermInvReg.rBit PermInvReg.rOne)
            (by change u2.regs PermInvReg.rBit = u2.regs PermInvReg.rOne
                rw [h2bit, (h2k _ (by decide) (by decide) (by decide)).trans
                  ((h1k _ (by decide)).trans hr1), hmw]; rfl)))).branch_neg
            (cond := .eq PermInvReg.nxt PermInvReg.target)
            (by change u.regs PermInvReg.nxt ≠ u.regs PermInvReg.target
                rw [hun, hut]; exact hnj)).mono (by omega),
          by simp [hnj, hmw, hzr],
          fun r hr hnr hnb hnt ↦ (hzk r hnr).trans ((h2k r hr hnb hnt).trans (h1k r hnb)),
          hzm.trans h2m⟩
      · have hmw_f : isPermShortcut π t wn = false := by
          cases h : isPermShortcut π t wn <;> simp_all
        rcases permInv_copyReg (dst := PermInvReg.run)
            ((h2k _ (by decide) (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr1)) with
          ⟨z, hz, hzr, hzk, hzm⟩
        exact ⟨z, ((hu1.seq (hu2.seq (hz.branch_neg (cond := .eq PermInvReg.rBit PermInvReg.rOne)
            (by change u2.regs PermInvReg.rBit ≠ u2.regs PermInvReg.rOne
                rw [h2bit, (h2k _ (by decide) (by decide) (by decide)).trans
                  ((h1k _ (by decide)).trans hr1), hmw_f]; simp)))).branch_neg
            (cond := .eq PermInvReg.nxt PermInvReg.target)
            (by change u.regs PermInvReg.nxt ≠ u.regs PermInvReg.target
                rw [hun, hut]; exact hnj)).mono (by omega),
          by simp [hnj, hmw, hzr],
          fun r hr hnr hnb hnt ↦ (hzk r hnr).trans ((h2k r hr hnb hnt).trans (h1k r hnb)),
          hzm.trans h2m⟩
  have hloop1_ind : ∀ (m : ℕ) (v : Fin n) (u' : Data 32),
      (∀ k < m, π^[k + 1] v ≠ ⟨j, hj⟩ ∧ isPermShortcut π t (π^[k + 1] v) = false) →
      (π^[m + 1] v = ⟨j, hj⟩ ∨ isPermShortcut π t (π^[m + 1] v) = true) →
      u'.mem = x.mem → u'.regs PermInvReg.base = addr → u'.regs PermInvReg.target = j →
      u'.regs PermInvReg.rZero = 0 → u'.regs PermInvReg.rOne = 1 →
      u'.regs PermInvReg.rRank = addrRank → u'.regs PermInvReg.cur = v.val →
      u'.regs PermInvReg.nxt = (π v).val →
      u'.regs PermInvReg.run =
        (if (π v).val = j ∨ isPermShortcut π t (π v) = true then 0 else 1) →
      ∃ z, ExecWithin w (.loop (.lt PermInvReg.rZero PermInvReg.run) permInvLoop1Body)
          u' z (68 * m + 2) ∧
        z.regs PermInvReg.cur = (π^[m] v).val ∧
        z.regs PermInvReg.nxt = (π^[m + 1] v).val ∧
        z.regs PermInvReg.base = addr ∧ z.regs PermInvReg.target = j ∧
        z.regs PermInvReg.rZero = 0 ∧ z.regs PermInvReg.rOne = 1 ∧
        z.regs PermInvReg.rRank = addrRank ∧ z.mem = x.mem := by
    intro m
    induction m with
    | zero =>
      intro v u' _ hstop hmem' hub' hut' hr0' hr1' hrR' huc' hun' hur'
      have hcond : (π v).val = j ∨ isPermShortcut π t (π v) = true := by
        rcases hstop with h | h
        · left; exact congrArg Fin.val (by simpa using h)
        · right; simpa using h
      have hr_zero : u'.regs PermInvReg.run = 0 := by rw [hur']; simp [hcond]
      have hexit := ExecWithin.loop_exit (w := w)
        (cond := .lt PermInvReg.rZero PermInvReg.run) (body := permInvLoop1Body)
        (by change ¬ u'.regs _ < u'.regs _; rw [hr0', hr_zero]; omega)
      exact ⟨u', hexit.mono (by omega), by simpa using huc', by simpa using hun',
        hub', hut', hr0', hr1', hrR', hmem'⟩
    | succ m ih =>
      intro v u' hne' hstop hmem' hub' hut' hr0' hr1' hrR' _ hun' hur'
      have h0 := hne' 0 (by omega)
      have hne_val : (π v).val ≠ j := fun h ↦ h0.1 (by simpa using Fin.ext h)
      have hnot_m : isPermShortcut π t (π v) = false := by simpa using h0.2
      have hr_one : u'.regs PermInvReg.run = 1 := by rw [hur']; simp [hne_val, hnot_m]
      rcases permInv_copyReg (dst := PermInvReg.cur) hun' with ⟨u1, hu1, h1c, h1k, h1m⟩
      rw [hmem'] at h1m
      rcases hfwdToNxt u1 (π v) h1m ((h1k _ (by decide)).trans hub') h1c with
        ⟨u2, hu2, h2n, h2k, h2m⟩
      rcases hloop1Check u2 (π (π v)) h2m
          ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hut'))
          ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr0'))
          ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr1'))
          ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hrR')) h2n with
        ⟨u3, hu3, h3r, h3k, h3m⟩
      have hne_next : ∀ k < m, π^[k + 1] (π v) ≠ ⟨j, hj⟩ ∧
          isPermShortcut π t (π^[k + 1] (π v)) = false := by
        intro k hk; rw [← Function.iterate_succ_apply]; exact hne' (k + 1) (by omega)
      have hstop_next : π^[m + 1] (π v) = ⟨j, hj⟩ ∨
          isPermShortcut π t (π^[m + 1] (π v)) = true := by
        rw [← Function.iterate_succ_apply]; exact hstop
      rcases ih (π v) u3 hne_next hstop_next h3m
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hub')))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hut')))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr0')))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hr1')))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans ((h1k _ (by decide)).trans hrR')))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h2k _ (by decide) (by decide)).trans h1c))
          ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans h2n) h3r with
        ⟨z, hz, hzc, hzn, hzb, hzt, hz0, hz1, hzR, hzm⟩
      have hbody : ExecWithin w permInvLoop1Body u' u3 (1 + (33 + 30)) :=
        hu1.seq (hu2.seq hu3)
      have hiter := ExecWithin.loop_iter
        (by change u'.regs _ < u'.regs _; rw [hr0', hr_one]; omega) hbody hz
      refine ⟨z, hiter.mono (by omega), ?_, ?_, hzb, hzt, hz0, hz1, hzR, hzm⟩
      · rwa [← Function.iterate_succ_apply] at hzc
      · rwa [← Function.iterate_succ_apply] at hzn
  -- (F) Execute entry of `permInvCode` and branch on `B[j]`.
  unfold permInvCode
  rcases permInv_entry hbound (by omega) hbase htarget hm3 with
    ⟨u1, hu1, h1b, h1t, h1c, h10, h11, h1R, h1bit, h1m⟩
  rcases hreadBit u1 j hj h1m h1R h11 h1bit with ⟨u2, hu2, h2bit, h2k, h2m⟩
  have h2b : u2.regs PermInvReg.base = addr :=
    (h2k _ (by decide) (by decide) (by decide)).trans h1b
  have h2t : u2.regs PermInvReg.target = j :=
    (h2k _ (by decide) (by decide) (by decide)).trans h1t
  have h2c : u2.regs PermInvReg.cur = j :=
    (h2k _ (by decide) (by decide) (by decide)).trans h1c
  have h20 : u2.regs PermInvReg.rZero = 0 :=
    (h2k _ (by decide) (by decide) (by decide)).trans h10
  have h21 : u2.regs PermInvReg.rOne = 1 :=
    (h2k _ (by decide) (by decide) (by decide)).trans h11
  have h2R : u2.regs PermInvReg.rRank = addrRank :=
    (h2k _ (by decide) (by decide) (by decide)).trans h1R
  obtain ⟨hplan_mark, hplan_unmark⟩ := mrrr_orbit_plan π ht ⟨j, hj⟩
  by_cases hmarkJ : isPermShortcut π t ⟨j, hj⟩ = true
  · rcases hplan_mark hmarkJ with ⟨K, hK_lt, hK_hit, hK_ne⟩
    rcases hjumpCur u2 ⟨j, hj⟩ hmarkJ h2m h2b h2R h2c with ⟨u3, hu3, h3c, h3k, h3m⟩
    rcases hloop2 K (permBackTarget π t ⟨j, hj⟩) u3 hK_hit hK_ne h3m
        ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans h2b)
        ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans h2t)
        ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((h3k _ (by decide) (by decide) (by decide) (by decide)).trans h21) h3c with
      ⟨u4, hu4, h4c, h4b, h4t, h4m⟩
    rcases permInv_copyReg (dst := PermInvReg.out) h4c with ⟨y, hy, hy_out, hy_k, hy_m⟩
    exact ⟨y, (hu1.seq (hu2.seq ((hu3.seq (hu4.seq hy)).branch_pos
        (cond := .eq PermInvReg.rBit PermInvReg.rOne)
        (by change u2.regs PermInvReg.rBit = u2.regs PermInvReg.rOne
            rw [h2bit, h21, hmarkJ]; rfl)))).mono (by omega),
      hy_out, (hy_k _ (by decide)).trans h4b, (hy_k _ (by decide)).trans h4t, hy_m.trans h4m⟩
  · have hmarkJ_f : isPermShortcut π t ⟨j, hj⟩ = false := by
      cases h : isPermShortcut π t ⟨j, hj⟩ <;> simp_all
    rcases hfwdToNxt u2 ⟨j, hj⟩ h2m h2b h2c with ⟨u3, hu3, h3n, h3k, h3m⟩
    rcases hloop1Check u3 (π ⟨j, hj⟩) h3m
        ((h3k _ (by decide) (by decide)).trans h2t)
        ((h3k _ (by decide) (by decide)).trans h20)
        ((h3k _ (by decide) (by decide)).trans h21)
        ((h3k _ (by decide) (by decide)).trans h2R) h3n with ⟨u4, hu4, h4r, h4k, h4m⟩
    have h4b : u4.regs PermInvReg.base = addr :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h2b)
    have h4t : u4.regs PermInvReg.target = j :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h2t)
    have h40 : u4.regs PermInvReg.rZero = 0 :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h20)
    have h41 : u4.regs PermInvReg.rOne = 1 :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h21)
    have h4R : u4.regs PermInvReg.rRank = addrRank :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h2R)
    have h4c : u4.regs PermInvReg.cur = j :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans
        ((h3k _ (by decide) (by decide)).trans h2c)
    have h4n : u4.regs PermInvReg.nxt = (π ⟨j, hj⟩).val :=
      (h4k _ (by decide) (by decide) (by decide) (by decide)).trans h3n
    rcases hplan_unmark hmarkJ_f with ⟨K1, hK1_lt, hK1_hit, hK1_ne⟩ |
        ⟨K1, K2, hK12_lt, hK1_ne, hK1_nej, hK1_mark, hK2_hit, hK2_ne⟩
    · rcases hloop1_ind K1 ⟨j, hj⟩ u4 hK1_ne (Or.inl hK1_hit) h4m h4b h4t h40 h41 h4R h4c h4n
          h4r with ⟨u5, hu5, h5c, h5n, h5b, h5t, _, _, _, h5m⟩
      have hcur_symm : π^[K1] ⟨j, hj⟩ = π.symm ⟨j, hj⟩ := by
        have h1 : π (π^[K1] ⟨j, hj⟩) = ⟨j, hj⟩ := by
          rw [← Function.iterate_succ_apply' (⇑π) K1 ⟨j, hj⟩]; exact hK1_hit
        exact (Equiv.eq_symm_apply π).mpr h1
      rcases permInv_copyReg (dst := PermInvReg.out) h5c with ⟨y, hy, hy_out, hy_k, hy_m⟩
      exact ⟨y, (hu1.seq (hu2.seq ((hu3.seq (hu4.seq (hu5.seq
          (hy.branch_pos (cond := .eq PermInvReg.nxt PermInvReg.target)
            (by change u5.regs PermInvReg.nxt = u5.regs PermInvReg.target
                rw [h5n, h5t, hK1_hit]))))).branch_neg
          (cond := .eq PermInvReg.rBit PermInvReg.rOne)
          (by change u2.regs PermInvReg.rBit ≠ u2.regs PermInvReg.rOne
              rw [h2bit, h21, hmarkJ_f]; simp)))).mono (by omega),
        hy_out.trans (congrArg Fin.val hcur_symm),
        (hy_k _ (by decide)).trans h5b, (hy_k _ (by decide)).trans h5t, hy_m.trans h5m⟩
    · rcases hloop1_ind K1 ⟨j, hj⟩ u4 hK1_ne (Or.inr hK1_mark) h4m h4b h4t h40 h41 h4R h4c h4n
          h4r with ⟨u5, hu5, _, h5n, h5b, h5t, h50, h51, h5R, h5m⟩
      set vHit := π^[K1 + 1] ⟨j, hj⟩
      rcases permInv_copyReg (dst := PermInvReg.cur) h5n with ⟨u6, hu6, h6c, h6k, h6m⟩
      rw [h5m] at h6m
      rcases hjumpCur u6 vHit hK1_mark h6m ((h6k _ (by decide)).trans h5b)
          ((h6k _ (by decide)).trans h5R) h6c with ⟨u7, hu7, h7c, h7k, h7m⟩
      rcases hloop2 K2 (permBackTarget π t vHit) u7 hK2_hit hK2_ne h7m
          ((h7k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h6k _ (by decide)).trans h5b))
          ((h7k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h6k _ (by decide)).trans h5t))
          ((h7k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h6k _ (by decide)).trans h50))
          ((h7k _ (by decide) (by decide) (by decide) (by decide)).trans
            ((h6k _ (by decide)).trans h51)) h7c with
        ⟨u8, hu8, h8c, h8b, h8t, h8m⟩
      rcases permInv_copyReg (dst := PermInvReg.out) h8c with ⟨y, hy, hy_out, hy_k, hy_m⟩
      exact ⟨y, (hu1.seq (hu2.seq ((hu3.seq (hu4.seq (hu5.seq
          ((hu6.seq (hu7.seq (hu8.seq hy))).branch_neg
            (cond := .eq PermInvReg.nxt PermInvReg.target)
            (by change u5.regs PermInvReg.nxt ≠ u5.regs PermInvReg.target
                rw [h5n, h5t]; exact fun h ↦ hK1_nej (Fin.ext h)))))).branch_neg
          (cond := .eq PermInvReg.rBit PermInvReg.rOne)
          (by change u2.regs PermInvReg.rBit ≠ u2.regs PermInvReg.rOne
              rw [h2bit, h21, hmarkJ_f]; simp)))).mono (by omega),
        hy_out, (hy_k _ (by decide)).trans h8b, (hy_k _ (by decide)).trans h8t, hy_m.trans h8m⟩

end Papers.arxiv_2311_02427
