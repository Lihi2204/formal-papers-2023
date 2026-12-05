module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.SuccinctBitvectorLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Uniform Word-RAM Query Programs for the Succinct Bitvector `𝒱`

This module defines the uniform `O(1)`-instruction `Cslib.WordRAM` query programs on `Fin 24`
(header/packed-array calling combinators `loadHdr`, `callPackedHdr`, `callPackedOne`,
`callReadBits`, and top-level query programs `bvRank1Code`, `bvRank0Code`, `bvSelectCode`).
-/

public section

namespace Papers.arxiv_2310_19702

open Cslib.WordRAM

/-! ## Register Layout and Reusable Calling Combinators on `Fin 24` -/

/-- Register count of the uniform succinct bitvector query programs. -/
@[expose] def bvRegs : ℕ := 24

/-- Register embedding `Fin 10 → Fin 24` placing `readPackedCode`/`readBitsAtCode` in `14..23`,
strictly disjoint from working registers `0..13`. -/
@[expose] def packRegMap : Fin 10 → Fin bvRegs := fun k ↦ ⟨14 + k.val, by unfold bvRegs; omega⟩

theorem packRegMap_injective : Function.Injective packRegMap := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; simp [packRegMap] at this; omega)

/-- Input/output query register `0` of the succinct bitvector machine. -/
abbrev rArg : Fin bvRegs := ⟨0, by decide⟩
/-- Arena base-address register `2` of the succinct bitvector machine. -/
abbrev rBase : Fin bvRegs := ⟨2, by decide⟩
/-- Cached word-width register `3` of the succinct bitvector machine. -/
abbrev rW : Fin bvRegs := ⟨3, by decide⟩
/-- Scratch register `4` of the succinct bitvector machine. -/
abbrev rT0 : Fin bvRegs := ⟨4, by decide⟩
/-- Scratch register `5` of the succinct bitvector machine. -/
abbrev rT1 : Fin bvRegs := ⟨5, by decide⟩
/-- Scratch register `6` of the succinct bitvector machine. -/
abbrev rT2 : Fin bvRegs := ⟨6, by decide⟩
/-- Scratch register `7` of the succinct bitvector machine. -/
abbrev rT3 : Fin bvRegs := ⟨7, by decide⟩
/-- Scratch register `8` of the succinct bitvector machine. -/
abbrev rT4 : Fin bvRegs := ⟨8, by decide⟩
/-- Scratch register `9` of the succinct bitvector machine. -/
abbrev rT5 : Fin bvRegs := ⟨9, by decide⟩
/-- Scratch register `10` of the succinct bitvector machine. -/
abbrev rT6 : Fin bvRegs := ⟨10, by decide⟩
/-- Scratch register `11` of the succinct bitvector machine. -/
abbrev rT7 : Fin bvRegs := ⟨11, by decide⟩
/-- Scratch register `12` of the succinct bitvector machine. -/
abbrev rT8 : Fin bvRegs := ⟨12, by decide⟩
/-- Scratch register `13` of the succinct bitvector machine. -/
abbrev rT9 : Fin bvRegs := ⟨13, by decide⟩
private abbrev pBase : Fin bvRegs := packRegMap 0
private abbrev pIdx : Fin bvRegs := packRegMap 1
private abbrev pOut : Fin bvRegs := packRegMap 2
private abbrev pW : Fin bvRegs := packRegMap 8
private abbrev pK : Fin bvRegs := packRegMap 9

/-- Load header word `mem (regs rBase + off)` into `dst` in `3` exact instructions. -/
def loadHdr (dst : Fin bvRegs) (off : ℕ) : Code .exact bvRegs :=
  .seq (.op (.const dst off))
  (.seq (.op (.exactBin .add dst rBase dst))
        (.op (.load dst dst)))

/-- `loadHdr dst off` loads `x.mem (base + off)` into `dst` in `3` exact instructions. -/
theorem loadHdr_exec {w base off : ℕ} {x : Data bvRegs} {dst : Fin bvRegs}
    (hdst : dst ≠ rBase) (hbase : x.regs rBase = base)
    (hoff : Fits w off) (hadd : Fits w (base + off)) :
    ExecWithin w (loadHdr dst off) x (x.set dst (x.mem (base + off))) 3 := by
  have h1 : Exec w (.op (.const dst off) : Code .exact bvRegs) x (x.set dst off) 1 :=
    Exec.const hoff
  have h2 : Exec w (.op (.exactBin .add dst rBase dst) : Code .exact bvRegs)
      (x.set dst off) ((x.set dst off).set dst (base + off)) 1 :=
    ExactLog.exec_exactBin
      (by simp [BinOp.evalExact, Data.set_regs_self, Data.set_regs_of_ne hdst.symm, hbase]) hadd
  have h3 : Exec w (.op (.load dst dst) : Code .exact bvRegs)
      ((x.set dst off).set dst (base + off))
      (((x.set dst off).set dst (base + off)).set dst (x.mem (base + off))) 1 := by
    have hreg : ((x.set dst off).set dst (base + off)).regs dst = base + off :=
      Data.set_regs_self _ _ _
    have hmem : ((x.set dst off).set dst (base + off)).mem = x.mem := rfl
    simpa only [hreg, hmem] using (Exec.load (B := .exact) (w := w) (d := dst) (a := dst)
      (x := (x.set dst off).set dst (base + off)))
  have hclean : (((x.set dst off).set dst (base + off)).set dst (x.mem (base + off))) =
      x.set dst (x.mem (base + off)) := by
    cases x; simp [Data.set, Function.update_idem]
  rw [hclean] at h3
  exact (h1.seq (h2.seq h3)).within

/-- Call `readPackedCode` on array whose base pointer is at header offset `arrHdr` and bit-width
is at header offset `kHdr`, reading index `idxReg` and storing the result in `dst` (`dst.val < 14`).
Runs in `≤ 43` instructions, preserving `mem` and all registers `< 14` other than `dst`. -/
def callPackedHdr (dst idxReg : Fin bvRegs) (arrHdr kHdr : ℕ) : Code .exact bvRegs :=
  .seq (loadHdr pBase arrHdr)
  (.seq (.op (.copy pIdx idxReg))
  (.seq (.op (.copy pW rW))
  (.seq (loadHdr pK kHdr)
  (.seq (readPackedCode.rename packRegMap)
        (.op (.copy dst pOut))))))

/-- Call `readPackedCode` for a `1`-bit packed array whose base pointer is at `arrHdr`.
Runs in `≤ 41` instructions. -/
def callPackedOne (dst idxReg : Fin bvRegs) (arrHdr : ℕ) : Code .exact bvRegs :=
  .seq (loadHdr pBase arrHdr)
  (.seq (.op (.copy pIdx idxReg))
  (.seq (.op (.copy pW rW))
  (.seq (.op (.const pK 1))
  (.seq (readPackedCode.rename packRegMap)
        (.op (.copy dst pOut))))))

/-- Call `readBitsAtCode` on the raw bitvector (`arrHdr = 10`) with position `posReg` and width
`bReg`, storing the `b`-bit window in `dst` (`dst.val < 14`). Runs in `≤ 36` instructions. -/
def callReadBits (dst posReg bReg : Fin bvRegs) : Code .exact bvRegs :=
  .seq (loadHdr pBase 10)
  (.seq (.op (.copy pIdx posReg))
  (.seq (.op (.copy pW rW))
  (.seq (.op (.copy pK bReg))
  (.seq (readBitsAtCode.rename packRegMap)
        (.op (.copy dst pOut))))))

private theorem packRegMap_ne_of_lt14 (k : Fin 10) {r : Fin bvRegs} (hr : r.val < 14) :
    packRegMap k ≠ r := by
  intro h
  have := congrArg Fin.val h
  simp [packRegMap] at this
  omega

private theorem not_mem_range_packRegMap {r : Fin bvRegs} (hr : r.val < 14) :
    r ∉ Set.range packRegMap := by
  rintro ⟨k, hk⟩
  exact packRegMap_ne_of_lt14 k hr hk

private theorem packRegMap_setup_regs {x : Data bvRegs} {idxReg : Fin bvRegs}
    (hidxReg : idxReg.val < 14) {v0 idx w v9 : ℕ}
    (hri : x.regs idxReg = idx) (hrw : x.regs rW = w) :
    let x1 := x.set pBase v0
    let x2 := x1.set pIdx (x1.regs idxReg)
    let x3 := x2.set pW (x2.regs rW)
    let x4 := x3.set pK v9
    (x4.comap packRegMap).regs 0 = v0 ∧
    (x4.comap packRegMap).regs 1 = idx ∧
    (x4.comap packRegMap).regs 8 = w ∧
    (x4.comap packRegMap).regs 9 = v9 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Data.comap_regs]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), Data.set_regs_self]
  · simp only [Data.comap_regs]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_self, Data.set_regs_of_ne (packRegMap_ne_of_lt14 0 hidxReg).symm, hri]
  · simp only [Data.comap_regs]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_self,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 1 (by decide)).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 0 (by decide)).symm, hrw]
  · simp only [Data.comap_regs]; exact Data.set_regs_self _ _ _

private theorem packRegMap_finish_regs {x : Data bvRegs} {idxReg dst : Fin bvRegs}
    {v0 v9 : ℕ} {z : Data 10} :
    let x1 := x.set pBase v0
    let x2 := x1.set pIdx (x1.regs idxReg)
    let x3 := x2.set pW (x2.regs rW)
    let x4 := x3.set pK v9
    let x5 := z.extend packRegMap x4
    let y := x5.set dst (x5.regs pOut)
    y.regs dst = z.regs 2 ∧
    ∀ r : Fin bvRegs, r.val < 14 → r ≠ dst → y.regs r = x.regs r := by
  intro x1 x2 x3 x4 x5 y
  refine ⟨?_, ?_⟩
  · simp only [y, Data.set_regs_self, x5, pOut]
    have := congrArg (fun d ↦ d.regs 2) (Data.comap_extend packRegMap_injective z x4)
    simpa [Data.comap_regs] using this
  · intro r hr hne
    simp only [y, Data.set_regs_of_ne hne, x5]
    rw [show (z.extend packRegMap x4).regs r = x4.regs r from
      Function.extend_apply' z.regs x4.regs r (not_mem_range_packRegMap hr)]
    simp only [x4, x3, x2, x1]
    rw [Data.set_regs_of_ne (packRegMap_ne_of_lt14 9 hr).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 8 hr).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 1 hr).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 0 hr).symm]

private theorem packRegMap_call_exec {w arrHdr t4 t5 tTot : ℕ}
    {x : Data bvRegs} {dst idxReg : Fin bvRegs} {c4 : Code .exact bvRegs} {c5 : Code .exact 10}
    {v9 : ℕ} {z : Data 10}
    (hx : x.Bounded w)
    (h1 : ExecWithin w (loadHdr pBase arrHdr) x (x.set pBase (x.mem (x.regs rBase + arrHdr))) 3)
    (h4 : let x1 := x.set pBase (x.mem (x.regs rBase + arrHdr))
      let x2 := x1.set pIdx (x1.regs idxReg)
      let x3 := x2.set pW (x2.regs rW)
      ExecWithin w c4 x3 (x3.set pK v9) t4)
    (hz : let x1 := x.set pBase (x.mem (x.regs rBase + arrHdr))
      let x2 := x1.set pIdx (x1.regs idxReg)
      let x3 := x2.set pW (x2.regs rW)
      let x4 := x3.set pK v9
      ExecWithin w c5 (x4.comap packRegMap) z t5)
    (hz_mem : z.mem = x.mem)
    (ht : 3 + (1 + (1 + (t4 + (t5 + 1)))) ≤ tTot) :
    ∃ y : Data bvRegs,
      ExecWithin w (.seq (loadHdr pBase arrHdr) (.seq (.op (.copy pIdx idxReg))
        (.seq (.op (.copy pW rW)) (.seq c4 (.seq (c5.rename packRegMap)
          (.op (.copy dst pOut))))))) x y tTot ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.regs dst = z.regs 2 ∧
      ∀ r : Fin bvRegs, r.val < 14 → r ≠ dst → y.regs r = x.regs r := by
  set x1 := x.set pBase (x.mem (x.regs rBase + arrHdr))
  have h2 : ExecWithin w (.op (.copy pIdx idxReg) : Code .exact bvRegs) x1
      (x1.set pIdx (x1.regs idxReg)) 1 := ExecWithin.copy
  set x2 := x1.set pIdx (x1.regs idxReg)
  have h3 : ExecWithin w (.op (.copy pW rW) : Code .exact bvRegs) x2
      (x2.set pW (x2.regs rW)) 1 := ExecWithin.copy
  set x3 := x2.set pW (x2.regs rW)
  set x4 := x3.set pK v9
  have h5 : ExecWithin w (c5.rename packRegMap) x4 (z.extend packRegMap x4) t5 :=
    hz.rename packRegMap_injective
  set x5 := z.extend packRegMap x4
  have h6 : ExecWithin w (.op (.copy dst pOut) : Code .exact bvRegs) x5
      (x5.set dst (x5.regs pOut)) 1 := ExecWithin.copy
  set y := x5.set dst (x5.regs pOut)
  have htotal : ExecWithin w (.seq (loadHdr pBase arrHdr) (.seq (.op (.copy pIdx idxReg))
      (.seq (.op (.copy pW rW)) (.seq c4 (.seq (c5.rename packRegMap)
        (.op (.copy dst pOut))))))) x y tTot :=
    (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono ht
  obtain ⟨hyout, hypres⟩ :=
    packRegMap_finish_regs (x := x) (idxReg := idxReg) (dst := dst)
      (v0 := x.mem (x.regs rBase + arrHdr)) (v9 := v9) (z := z)
  exact ⟨y, htotal, htotal.bounded hx, hz_mem, hyout, hypres⟩

/-- `callPackedHdr` reads `readPacked arrBase k w x.mem idx` into `dst` in `≤ 43` instructions. -/
theorem callPackedHdr_exec {w base arrBase N k idx arrHdr kHdr : ℕ}
    {x : Data bvRegs} {dst idxReg : Fin bvRegs}
    (hidxReg : idxReg.val < 14)
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs rBase = base) (hrw : x.regs rW = w) (hri : x.regs idxReg = idx)
    (harrHdr : Fits w arrHdr) (harrAdd : Fits w (base + arrHdr))
    (hkHdr : Fits w kHdr) (hkAdd : Fits w (base + kHdr))
    (harrVal : x.mem (base + arrHdr) = arrBase) (hkVal : x.mem (base + kHdr) = k)
    (hfit_end : Fits w (arrBase + packedWords N k w)) :
    ∃ y : Data bvRegs,
      ExecWithin w (callPackedHdr dst idxReg arrHdr kHdr) x y 43 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs dst = readPacked arrBase k w x.mem idx ∧
      ∀ r : Fin bvRegs, r.val < 14 → r ≠ dst → y.regs r = x.regs r := by
  subst hbase
  have hpBase_ne : pBase ≠ rBase := packRegMap_ne_of_lt14 0 (by decide)
  have hpK_ne : pK ≠ rBase := packRegMap_ne_of_lt14 9 (by decide)
  have h1 := loadHdr_exec hpBase_ne rfl harrHdr harrAdd
  set x1 := x.set pBase (x.mem (x.regs rBase + arrHdr))
  set x2 := x1.set pIdx (x1.regs idxReg)
  set x3 := x2.set pW (x2.regs rW)
  have hx3_base : x3.regs rBase = x.regs rBase := by
    simp only [x3, x2, x1]
    rw [Data.set_regs_of_ne (packRegMap_ne_of_lt14 8 (by decide)).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 1 (by decide)).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 0 (by decide)).symm]
  have h4 := loadHdr_exec (x := x3) hpK_ne hx3_base hkHdr hkAdd
  set x4 := x3.set pK (x3.mem (x.regs rBase + kHdr))
  have hx4_b : x4.Bounded w :=
    (h1.seq (ExecWithin.copy.seq (ExecWithin.copy.seq h4))).bounded hx
  have hcomap_b : (x4.comap packRegMap).Bounded w := ⟨fun i ↦ hx4_b.1 (packRegMap i), hx4_b.2⟩
  obtain ⟨hr0, hr1, hr8, hr9⟩ :=
    packRegMap_setup_regs (x := x) hidxReg (v0 := x.mem (x.regs rBase + arrHdr))
      (v9 := x3.mem (x.regs rBase + kHdr)) hri hrw
  obtain ⟨z, hz_exec, hz_mem, _, _, hz_out⟩ :=
    readPackedCode_execWithin (base := arrBase) (offset := 0) (N := N) (k := k) (w := w)
      (idx := idx) hw hkw hidx hcomap_b (by rw [hr0, harrVal, Nat.add_zero]) hr1 hr8
      (by rw [hr9]; exact hkVal) (by simpa using hfit_end)
  obtain ⟨y, he, hb, hm, hout, hpres⟩ :=
    packRegMap_call_exec (tTot := 43) (dst := dst) (idxReg := idxReg)
      hx h1 h4 hz_exec hz_mem (by omega)
  exact ⟨y, he, hb, hm, by rw [hout, hz_out, Nat.add_zero]; rfl, hpres⟩

/-- `callPackedOne` reads `readPacked arrBase 1 w x.mem idx` into `dst` in `≤ 41` instructions. -/
theorem callPackedOne_exec {w base arrBase N idx arrHdr : ℕ}
    {x : Data bvRegs} {dst idxReg : Fin bvRegs}
    (hidxReg : idxReg.val < 14)
    (hw : 0 < w) (hidx : idx < N) (hx : x.Bounded w)
    (hbase : x.regs rBase = base) (hrw : x.regs rW = w) (hri : x.regs idxReg = idx)
    (harrHdr : Fits w arrHdr) (harrAdd : Fits w (base + arrHdr))
    (harrVal : x.mem (base + arrHdr) = arrBase)
    (hfit_end : Fits w (arrBase + packedWords N 1 w)) :
    ∃ y : Data bvRegs,
      ExecWithin w (callPackedOne dst idxReg arrHdr) x y 41 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs dst = readPacked arrBase 1 w x.mem idx ∧
      ∀ r : Fin bvRegs, r.val < 14 → r ≠ dst → y.regs r = x.regs r := by
  subst hbase
  have hpBase_ne : pBase ≠ rBase := packRegMap_ne_of_lt14 0 (by decide)
  have hfit1 : Fits w 1 := Fits.mono (show Fits 1 1 by decide) hw
  have h1 := loadHdr_exec hpBase_ne rfl harrHdr harrAdd
  set x1 := x.set pBase (x.mem (x.regs rBase + arrHdr))
  set x2 := x1.set pIdx (x1.regs idxReg)
  set x3 := x2.set pW (x2.regs rW)
  have h4 : ExecWithin w (.op (.const pK 1) : Code .exact bvRegs) x3 (x3.set pK 1) 1 :=
    ExecWithin.const hfit1
  set x4 := x3.set pK 1
  have hx4_b : x4.Bounded w :=
    (h1.seq (ExecWithin.copy.seq (ExecWithin.copy.seq h4))).bounded hx
  have hcomap_b : (x4.comap packRegMap).Bounded w := ⟨fun i ↦ hx4_b.1 (packRegMap i), hx4_b.2⟩
  obtain ⟨hr0, hr1, hr8, hr9⟩ :=
    packRegMap_setup_regs (x := x) hidxReg (v0 := x.mem (x.regs rBase + arrHdr)) (v9 := 1) hri hrw
  obtain ⟨z, hz_exec, hz_mem, _, _, hz_out⟩ :=
    readPackedCode_execWithin (base := arrBase) (offset := 0) (N := N) (k := 1) (w := w)
      (idx := idx) hw hw hidx hcomap_b (by rw [hr0, harrVal, Nat.add_zero]) hr1 hr8 hr9
      (by simpa using hfit_end)
  obtain ⟨y, he, hb, hm, hout, hpres⟩ :=
    packRegMap_call_exec (tTot := 41) (dst := dst) (idxReg := idxReg)
      hx h1 h4 hz_exec hz_mem (by omega)
  exact ⟨y, he, hb, hm, by rw [hout, hz_out, Nat.add_zero]; rfl, hpres⟩

/-- `callReadBits` reads a `b`-bit window from the raw bitvector into `dst` in `≤ 36` steps. -/
theorem callReadBits_exec {w base baseB ℓ b pos : ℕ}
    {x : Data bvRegs} {dst posReg bReg : Fin bvRegs}
    (hposReg : posReg.val < 14) (hbReg : bReg.val < 14)
    (hw : 0 < w) (hb1 : 1 ≤ b) (hbw : b ≤ w) (hpos : pos ≤ ℓ) (hx : x.Bounded w)
    (hbase : x.regs rBase = base) (hrw : x.regs rW = w)
    (hrp : x.regs posReg = pos) (hrb : x.regs bReg = b)
    (h10 : Fits w 10) (h10Add : Fits w (base + 10))
    (hrawVal : x.mem (base + 10) = baseB)
    (hfit_end : Fits w (baseB + packedWords (ℓ + b) 1 w)) :
    ∃ y : Data bvRegs,
      ExecWithin w (callReadBits dst posReg bReg) x y 36 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs dst = readBitSlice baseB (pos / w) (pos % w) b w x.mem ∧
      ∀ r : Fin bvRegs, r.val < 14 → r ≠ dst → y.regs r = x.regs r := by
  subst hbase
  have hpBase_ne : pBase ≠ rBase := packRegMap_ne_of_lt14 0 (by decide)
  have h1 := loadHdr_exec hpBase_ne rfl h10 h10Add
  set x1 := x.set pBase (x.mem (x.regs rBase + 10))
  set x2 := x1.set pIdx (x1.regs posReg)
  set x3 := x2.set pW (x2.regs rW)
  have h4 : ExecWithin w (.op (.copy pK bReg) : Code .exact bvRegs) x3
      (x3.set pK (x3.regs bReg)) 1 := ExecWithin.copy
  set x4 := x3.set pK (x3.regs bReg)
  have hx4_b : x4.Bounded w :=
    (h1.seq (ExecWithin.copy.seq (ExecWithin.copy.seq h4))).bounded hx
  have hcomap_b : (x4.comap packRegMap).Bounded w := ⟨fun i ↦ hx4_b.1 (packRegMap i), hx4_b.2⟩
  have hx3_b : x3.regs bReg = b := by
    simp only [x3, x2, x1]
    rw [Data.set_regs_of_ne (packRegMap_ne_of_lt14 8 hbReg).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 1 hbReg).symm,
      Data.set_regs_of_ne (packRegMap_ne_of_lt14 0 hbReg).symm, hrb]
  obtain ⟨hr0, hr1, hr8, hr9⟩ :=
    packRegMap_setup_regs (x := x) hposReg (v0 := x.mem (x.regs rBase + 10))
      (v9 := x3.regs bReg) hrp hrw
  obtain ⟨z, hz_exec, hz_mem, _, _, hz_out⟩ :=
    readBitsAtCode_execWithin hw hb1 hbw hpos hcomap_b (by rw [hr0, hrawVal]) hr1 hr8
      (by rw [hr9, hx3_b]) hfit_end
  obtain ⟨y, he, hb, hm, hout, hpres⟩ :=
    packRegMap_call_exec (tTot := 36) (dst := dst) (idxReg := posReg)
      hx h1 h4 hz_exec hz_mem (by omega)
  exact ⟨y, he, hb, hm, by rw [hout, hz_out]; rfl, hpres⟩

/-! ## Uniform Constant-Time Programs `bvRank1Code`, `bvRank0Code`, `bvSelectCode` -/

/-- Universal constant instruction budget for `bvRank1Code`. -/
@[expose] def bvRank1Time : ℕ := 190

/-- Universal constant instruction budget for `bvRank0Code`. -/
@[expose] def bvRank0Time : ℕ := 192

/-- Universal constant instruction budget for `bvSelectCode`. -/
@[expose] def bvSelectTime : ℕ := 380

/-- Uniform `O(1)` Word-RAM program answering `bitRank B i true` (`i` in `reg 0`, `base` in
`reg 2`, result in `reg 0`). Preserves `rT5` (used by `bvRank0Code` to save `i`). -/
@[expose] def bvRank1Code : Code .exact bvRegs :=
  .seq (loadHdr rW 0)
  (.seq (loadHdr rT7 1)
  (.seq (loadHdr rT0 3)
  (.seq (.op (.exactBin .div rT1 rArg rT0))
  (.seq (.op (.exactBin .div rT3 rArg rT7))
  (.seq (.op (.exactBin .mod rT4 rArg rT7))
  (.seq (callPackedHdr rT1 rT1 11 2)
  (.seq (callPackedHdr rT2 rT3 12 4)
  (.seq (.op (.exactBin .mul rT3 rT3 rT7))
  (.seq (callReadBits rT8 rT3 rT7)
  (.seq (.op (.const rT9 1))
  (.seq (.op (.exactBin .shiftLeft rT9 rT9 rT4))
  (.seq (.op (.const rT0 1))
  (.seq (.op (.exactBin .sub rT9 rT9 rT0))
  (.seq (.op (.exactBin .and rT9 rT8 rT9))
  (.seq (callPackedHdr rT9 rT9 13 5)
  (.seq (.op (.exactBin .add rArg rT1 rT2))
        (.op (.exactBin .add rArg rArg rT9))))))))))))))))))

/-- Uniform `O(1)` Word-RAM program answering `bitRank B i false = i - bitRank B i true`. -/
@[expose] def bvRank0Code : Code .exact bvRegs :=
  .seq (.op (.copy rT5 rArg))
  (.seq bvRank1Code
        (.op (.exactBin .sub rArg rT5 rArg)))

/-- Uniform `O(1)` Word-RAM program answering `bitSelect B q pol` (`q` in `reg 0`, `base` in
`reg 2`, result in `reg 0`) via Clark's two-level + Four-Russians lookup. -/
@[expose] def bvSelectCode (pol : Bool) : Code .exact bvRegs :=
  let po := if pol then 16 else 25
  let flipSlice : Code .exact bvRegs :=
    if pol then
      .op (.copy rT8 rT8)
    else
      .seq (.op (.const rT9 1))
      (.seq (.op (.exactBin .shiftLeft rT9 rT9 rT7))
      (.seq (.op (.const rT0 1))
      (.seq (.op (.exactBin .sub rT9 rT9 rT0))
            (.op (.exactBin .xor rT8 rT8 rT9)))))
  .seq (loadHdr rW 0)
  (.seq (.op (.const rT0 1))
  (.seq (.op (.exactBin .sub rT0 rArg rT0))
  (.seq (loadHdr rT9 6)
  (.seq (.op (.exactBin .div rT1 rT0 rT9))
  (.seq (.op (.exactBin .mod rT2 rT0 rT9))
  (.seq (callPackedOne rT8 rT1 (po + 1))
  (.seq (.op (.const rT9 1))
        (.branch (.eq rT8 rT9)
          -- Level-1 sparse branch:
          (.seq (callPackedHdr rT3 rT1 (po + 3) 2)
          (.seq (.op (.exactBin .add rT3 rT3 rT2))
          (.seq (callPackedHdr rT8 rT3 (po + 4) 2)
          (.seq (.op (.const rT9 1))
                (.op (.exactBin .add rArg rT8 rT9))))))
          -- Level-1 dense branch:
          (.seq (callPackedHdr rT5 rT1 po 2)
          (.seq (callPackedHdr rT6 rT1 (po + 2) 2)
          (.seq (callPackedHdr rT7 rT1 (po + 3) 2)
          (.seq (loadHdr rT9 7)
          (.seq (.op (.exactBin .div rT3 rT2 rT9))
          (.seq (.op (.exactBin .mod rT4 rT2 rT9))
          (.seq (.op (.exactBin .add rT6 rT6 rT3))
          (.seq (callPackedOne rT8 rT6 (po + 6))
          (.seq (.op (.const rT9 1))
                (.branch (.eq rT8 rT9)
                  -- Level-2 sparse branch:
                  (.seq (callPackedHdr rT8 rT6 (po + 7) 9)
                  (.seq (.op (.exactBin .add rT7 rT7 rT8))
                  (.seq (.op (.exactBin .add rT7 rT7 rT4))
                  (.seq (callPackedHdr rT8 rT7 (po + 8) 8)
                  (.seq (.op (.exactBin .add rArg rT5 rT8))
                  (.seq (.op (.const rT9 1))
                        (.op (.exactBin .add rArg rArg rT9))))))))
                  -- Level-2 dense branch (Four-Russians lookup):
                  (.seq (callPackedHdr rT8 rT6 (po + 5) 8)
                  (.seq (.op (.exactBin .add rT5 rT5 rT8))
                  (.seq (loadHdr rT7 1)
                  (.seq (callReadBits rT8 rT5 rT7)
                  (.seq flipSlice
                  (.seq (.op (.exactBin .mul rT8 rT8 rT7))
                  (.seq (.op (.exactBin .add rT8 rT8 rT4))
                  (.seq (callPackedHdr rT8 rT8 14 5)
                  (.seq (.op (.exactBin .add rArg rT5 rT8))
                  (.seq (.op (.const rT9 1))
                        (.op (.exactBin .add rArg rArg rT9))))))))))))))))))))))))))))))

end Papers.arxiv_2310_19702
