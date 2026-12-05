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

public import Papers.arxiv_2311_02427.SmallRankSelect
import Mathlib.Tactic.Ring

/-!
# Small-Alphabet Word-RAM `select` (Lemma 8, Regime 1)

This module gives the verified `O(1)`-time Word-RAM `select` program `r1SelectCode` (`≤ 380`
instructions) operating on `R1At` memory layouts.
-/

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

public section

/-! ### Regime 1 Word-RAM `select` Program (`≤ 380` instructions) -/
private def r1Adv (dst : Fin 26) : Code .standard 26 :=
  open R1Reg in ram[dst ← sOut; sPos ← sPos + rW]
private def r1Save1 (dst : Fin 26) : Code .standard 26 :=
  open R1Reg in ram[dst ← sOut; rTmp ← #1]
private def r1SelCBPrep : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #28; sBase ← base + rTmp;
    rTmp ← #14; rTmp ← base + rTmp; rW ← *rTmp;
    sLen ← rW; rTmp ← arg1 * rW;
    rTmp2 ← #22; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]
private def r1SelSuperInit : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #7; rTmp ← base + rTmp; rTmp ← *rTmp;
    rQ ← arg2 / rTmp; rOff ← arg2 % rTmp;
    rQ ← sOut + rQ;
    rTmp ← #4; rTmp ← rTmp * rQ; rTmp ← rTmp * rW;
    rTmp2 ← #23; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]
private def r1SelSuperA : Code .standard 26 :=
  r1SelCBPrep.seq <| r1CallRead.seq <| r1SelSuperInit.seq <|
  r1CallRead.seq <| (r1Adv R1Reg.rBlk).seq <|
  r1CallRead.seq (r1Adv R1Reg.rFlag)
private def r1SelSuperB : Code .standard 26 :=
  r1CallRead.seq <| (r1Adv R1Reg.rPtr1).seq <|
  r1CallRead.seq (r1Save1 R1Reg.rPtr2)
private def r1SelLongSuperPrep : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #12; rTmp ← base + rTmp; sLen ← *rTmp;
    rTmp ← rPtr1 + rOff; rTmp ← rTmp * sLen;
    rTmp2 ← #24; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]
private def r1SelLongSuperCode : Code .standard 26 :=
  r1SelLongSuperPrep.seq <| r1CallRead.seq r1CopyOut
private def r1SelMiniInit : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #8; rTmp ← base + rTmp; rTmp ← *rTmp;
    rQ ← rOff / rTmp; rRem ← rOff % rTmp;
    rTmp ← #6; rTmp ← base + rTmp; rTmp ← *rTmp;
    rTmp ← rPtr1 * rTmp; rQ ← rTmp + rQ;
    rTmp ← #15; rTmp ← base + rTmp; rW ← *rTmp;
    sLen ← rW; rTmp ← #3; rTmp ← rTmp * rQ; rTmp ← rTmp * rW;
    rTmp2 ← #25; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]
private def r1SelMiniDirCode : Code .standard 26 :=
  r1SelMiniInit.seq <|
  r1CallRead.seq <| (r1Adv R1Reg.rOff).seq <|
  r1CallRead.seq <| (r1Adv R1Reg.rFlag).seq <|
  r1CallRead.seq (r1Save1 R1Reg.rPtr1)

private def r1SelLongMiniPrep : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← rPtr2 + rPtr1; rTmp ← rTmp + rRem; rTmp ← rTmp * rW;
    rTmp2 ← #26; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]

private def r1SelLongMiniFin : Code .standard 26 :=
  open R1Reg in ram[out ← rBlk + sOut]

private def r1SelLongMiniCode : Code .standard 26 :=
  r1SelLongMiniPrep.seq <| r1CallRead.seq r1SelLongMiniFin

private def r1SelShortPrep1 : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← rBlk + rOff;
    rTmp2 ← #2; rTmp2 ← base + rTmp2; rB ← *rTmp2;
    rQ ← rTmp / rB; rOff ← rTmp % rB;
    rTmp2 ← #9; rTmp2 ← base + rTmp2; sLen ← *rTmp2;
    sPos ← rQ * sLen]

private def r1SelShortPrep2A : Code .standard 26 :=
  open R1Reg in ram[
    rBlk ← sOut; rA ← *base;
    rTmp2 ← rBlk * rA; rTmp2 ← rTmp2 + arg1;
    rTmp ← #27; rTmp ← base + rTmp; rTmp ← *rTmp;
    rTmp ← rTmp2 * rTmp; rTmp ← rTmp + rOff;
    rW ← #11; rW ← base + rW; rW ← *rW;
    sLen ← rW; rTmp ← rTmp * rW;
    rPtr1 ← #18; rPtr1 ← base + rPtr1; sPos ← *rPtr1;
    sPos ← sPos + rTmp]

private def r1SelShortPrep2B : Code .standard 26 :=
  open R1Reg in ram[
    rPtr1 ← sOut; rTmp ← rB - rOff; rTmp ← rTmp * rW; sPos ← sPos + rTmp]

private def r1SelShortInBlk0 : Code .standard 26 :=
  open R1Reg in ram[rPtr2 ← sOut - rPtr1]

private def r1SelShort0Prep : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← rTmp2 * rB; rOff ← rPtr1 + rRem; rTmp ← rTmp + rOff; rTmp ← rTmp * rW;
    rOff ← #19; rOff ← base + rOff; sPos ← *rOff;
    sPos ← sPos + rTmp]

private def r1SelShortFin : Code .standard 26 :=
  open R1Reg in ram[rTmp ← rQ * rB; out ← rTmp + sOut]

private def r1SelShort0Code : Code .standard 26 :=
  r1SelShort0Prep.seq <| r1CallRead.seq r1SelShortFin

private def r1SelShort1PrepA : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #1; rQ ← rQ + rTmp;
    rTmp ← #9; rTmp ← base + rTmp; sLen ← *rTmp;
    sPos ← rQ * sLen]

private def r1SelShort1PrepB : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← sOut * rA; rTmp ← rTmp + arg1; rTmp ← rTmp * rB;
    rOff ← rRem - rPtr2; rTmp ← rTmp + rOff;
    sLen ← rW; rTmp ← rTmp * rW;
    rOff ← #19; rOff ← base + rOff; sPos ← *rOff;
    sPos ← sPos + rTmp]

private def r1SelShort1Code : Code .standard 26 :=
  r1SelShort1PrepA.seq <| r1CallRead.seq <| r1SelShort1PrepB.seq <| r1CallRead.seq r1SelShortFin

private def r1SelShortMiniCode : Code .standard 26 :=
  r1SelShortPrep1.seq <| r1CallRead.seq <|
  r1SelShortPrep2A.seq <| r1CallRead.seq <|
  r1SelShortPrep2B.seq <| r1CallRead.seq <|
  r1SelShortInBlk0.seq <|
  .branch (.lt R1Reg.rRem R1Reg.rPtr2) r1SelShort0Code r1SelShort1Code

private def r1SelShortSuperCode : Code .standard 26 :=
  r1SelMiniDirCode.seq <|
  .branch (.eq R1Reg.rFlag R1Reg.rTmp) r1SelLongMiniCode r1SelShortMiniCode

/-- Word-RAM `select(c, k)` program for Regime 1 (`≤ 380` instructions). -/
def r1SelectCode : Code .standard 26 :=
  (r1SelSuperA.seq r1SelSuperB).seq <|
  .branch (.eq R1Reg.rFlag R1Reg.rTmp) r1SelLongSuperCode r1SelShortSuperCode

/-! ### Execution Lemmas for `r1SelectCode` -/

private lemma r1Adv_exec {w bound v p bw : ℕ} {dst : Fin 26} {x : Data 26}
    (hdst : dst.val < 16) (hdst_w : dst ≠ R1Reg.rW)
    (hbound : bound < 2 ^ w) (hsum : p + bw ≤ bound)
    (hout : x.regs R1Reg.sOut = v) (hpos : x.regs R1Reg.sPos = p) (hw : x.regs R1Reg.rW = bw) :
    ∃ y, ExecWithin w (r1Adv dst) x y 2 ∧
      y.regs dst = v ∧ y.regs R1Reg.sPos = p + bw ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      (∀ r : Fin 26, r.val < 16 → r ≠ dst → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  have hfit : Fits w (p + bw) := lt_of_le_of_lt hsum hbound
  have hsPos_ne : R1Reg.sPos ≠ dst := fun h ↦ by
    have := congrArg Fin.val h; rw [R1Reg.sPos_val] at this; omega
  have hsBase_ne : R1Reg.sBase ≠ dst := fun h ↦ by
    have := congrArg Fin.val h; rw [R1Reg.sBase_val] at this; omega
  have hsLen_ne : R1Reg.sLen ≠ dst := fun h ↦ by
    have := congrArg Fin.val h; rw [R1Reg.sLen_val] at this; omega
  refine WP.exists_execWithin ?_
  unfold r1Adv
  wram_exec [hout, hpos, hw, hfit, hsPos_ne, hdst_w.symm]
  refine ⟨by rw [Data.set_regs_of_ne hsPos_ne.symm, Data.set_regs_self],
    by wram_simp [hpos, hw, hsPos_ne, hdst_w.symm],
    by rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hsBase_ne],
    by rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hsLen_ne],
    fun r hr hne ↦ by
      have h1 : r ≠ R1Reg.sPos := fun h ↦ by subst h; rw [R1Reg.sPos_val] at hr; omega
      rw [Data.set_regs_of_ne h1, Data.set_regs_of_ne hne], rfl⟩

private lemma r1Save1_exec {w bound v : ℕ} {dst : Fin 26} {x : Data 26}
    (hdst : dst.val < 16) (hdst_t : dst ≠ R1Reg.rTmp)
    (hbound : bound < 2 ^ w) (h1 : 1 ≤ bound) (hout : x.regs R1Reg.sOut = v) :
    ∃ y, ExecWithin w (r1Save1 dst) x y 2 ∧
      y.regs dst = v ∧ y.regs R1Reg.rTmp = 1 ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      (∀ r : Fin 26, r.val < 16 → r ≠ dst → r ≠ R1Reg.rTmp → y.regs r = x.regs r) ∧
      y.mem = x.mem := by
  have hf1 : Fits w 1 := lt_of_le_of_lt h1 hbound
  have hsBase_ne : R1Reg.sBase ≠ dst := fun h ↦ by
    have := congrArg Fin.val h; rw [R1Reg.sBase_val] at this; omega
  have hsLen_ne : R1Reg.sLen ≠ dst := fun h ↦ by
    have := congrArg Fin.val h; rw [R1Reg.sLen_val] at this; omega
  refine WP.exists_execWithin ?_
  unfold r1Save1
  wram_exec [hout, hf1]
  refine ⟨by rw [Data.set_regs_of_ne hdst_t, Data.set_regs_self], by wram_simp,
    by rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hsBase_ne],
    by rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne hsLen_ne],
    fun r _ h1' h2' ↦ by rw [Data.set_regs_of_ne h2', Data.set_regs_of_ne h1'], rfl⟩

private lemma r1SelCBPrep_exec {w addr c wPtr oCB bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound)
    (hpos : oCB + c * wPtr ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (hm14 : x.mem (addr + 14) = wPtr) (hm22 : x.mem (addr + 22) = oCB) :
    ∃ y, ExecWithin w r1SelCBPrep x y 11 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧
      y.regs R1Reg.rW = wPtr ∧ y.regs R1Reg.sBase = addr + 28 ∧ y.regs R1Reg.sLen = wPtr ∧
      y.regs R1Reg.sPos = oCB + c * wPtr ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hf14 := hfit 14 (by omega); have hf22 := hfit 22 (by omega); have hf28 := hfit 28 (by omega)
  have hfa14 := hfit (addr + 14) (by omega); have hfa22 := hfit (addr + 22) (by omega)
  have hfa28 := hfit (addr + 28) haddr
  have hfm := hfit (c * wPtr) (by omega); have hfp := hfit (oCB + c * wPtr) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelCBPrep
  wram_exec [hbase, harg1, hm14, hm22, hf14, hf22, hf28, hfa14, hfa22, hfa28, hfm, hfp]
  wram_simp [hbase, harg1, hm14, hm22]

private lemma r1SelSuperInit_exec {w addr k S1 cBase wPtr oSD bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hS1 : 0 < S1) (hwPtr : 1 ≤ wPtr)
    (hk : k ≤ bound) (hpos : oSD + 4 * (cBase + k / S1) * wPtr ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg2 : x.regs R1Reg.arg2 = k)
    (hrW : x.regs R1Reg.rW = wPtr) (hsOut : x.regs R1Reg.sOut = cBase)
    (hm7 : x.mem (addr + 7) = S1) (hm23 : x.mem (addr + 23) = oSD) :
    ∃ y, ExecWithin w r1SelSuperInit x y 13 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = k ∧ y.regs R1Reg.rOff = k % S1 ∧
      y.regs R1Reg.rW = wPtr ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      y.regs R1Reg.sPos = oSD + 4 * (cBase + k / S1) * wPtr ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : 4 * (cBase + k / S1) ≤ 4 * (cBase + k / S1) * wPtr := Nat.le_mul_of_pos_right _ hwPtr
  have hf4 := hfit 4 (by omega); have hf7 := hfit 7 (by omega); have hf23 := hfit 23 (by omega)
  have hfa7 := hfit (addr + 7) (by omega); have hfa23 := hfit (addr + 23) (by omega)
  have hfq := hfit (k / S1) ((Nat.div_le_self k S1).trans hk)
  have hfo := hfit (k % S1) ((Nat.mod_le k S1).trans hk)
  have hfs := hfit (cBase + k / S1) (by omega)
  have hf4s := hfit (4 * (cBase + k / S1)) (by omega)
  have hf4sw := hfit (4 * (cBase + k / S1) * wPtr) (by omega)
  have hfp := hfit (oSD + 4 * (cBase + k / S1) * wPtr) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelSuperInit
  wram_exec [hbase, harg2, hrW, hsOut, hm7, hm23,
    hf4, hf7, hf23, hfa7, hfa23, hfq, hfo, hfs, hf4s, hf4sw, hfp]
  wram_simp [hbase, harg2, hrW, hsOut, hm7, hm23]

private lemma r1SelLongSuperPrep_exec {w addr ptr1 rem1 wN oLS bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwN : 1 ≤ wN)
    (hpos : oLS + (ptr1 + rem1) * wN ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hptr1 : x.regs R1Reg.rPtr1 = ptr1)
    (hoff : x.regs R1Reg.rOff = rem1)
    (hm12 : x.mem (addr + 12) = wN) (hm24 : x.mem (addr + 24) = oLS) :
    ∃ y, ExecWithin w r1SelLongSuperPrep x y 9 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wN ∧ y.regs R1Reg.sPos = oLS + (ptr1 + rem1) * wN ∧
      y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : ptr1 + rem1 ≤ (ptr1 + rem1) * wN := Nat.le_mul_of_pos_right _ hwN
  have hf12 := hfit 12 (by omega); have hf24 := hfit 24 (by omega)
  have hfa12 := hfit (addr + 12) (by omega); have hfa24 := hfit (addr + 24) (by omega)
  have hfs := hfit (ptr1 + rem1) (by omega); have hfm := hfit ((ptr1 + rem1) * wN) (by omega)
  have hfp := hfit (oLS + (ptr1 + rem1) * wN) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelLongSuperPrep
  wram_exec [hbase, hptr1, hoff, hm12, hm24, hf12, hf24, hfa12, hfa24, hfs, hfm, hfp]
  wram_simp [hbase, hptr1, hoff, hm12, hm24]

private lemma r1SelMiniInit_exec {w addr rem1 ptr1 S2 L wT1 oMD bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hS2 : 0 < S2) (hwT1 : 1 ≤ wT1)
    (hrem1 : rem1 ≤ bound) (hpos : oMD + 3 * (ptr1 * L + rem1 / S2) * wT1 ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hoff : x.regs R1Reg.rOff = rem1)
    (hptr1 : x.regs R1Reg.rPtr1 = ptr1)
    (hm6 : x.mem (addr + 6) = L) (hm8 : x.mem (addr + 8) = S2)
    (hm15 : x.mem (addr + 15) = wT1) (hm25 : x.mem (addr + 25) = oMD) :
    ∃ y, ExecWithin w r1SelMiniInit x y 21 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rBlk = x.regs R1Reg.rBlk ∧
      y.regs R1Reg.rPtr2 = x.regs R1Reg.rPtr2 ∧ y.regs R1Reg.rRem = rem1 % S2 ∧
      y.regs R1Reg.rW = wT1 ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wT1 ∧
      y.regs R1Reg.sPos = oMD + 3 * (ptr1 * L + rem1 / S2) * wT1 ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : 3 * (ptr1 * L + rem1 / S2) ≤ 3 * (ptr1 * L + rem1 / S2) * wT1 :=
    Nat.le_mul_of_pos_right _ hwT1
  have hf3 := hfit 3 (by omega); have hf6 := hfit 6 (by omega); have hf8 := hfit 8 (by omega)
  have hf15 := hfit 15 (by omega); have hf25 := hfit 25 (by omega)
  have hfa6 := hfit (addr + 6) (by omega); have hfa8 := hfit (addr + 8) (by omega)
  have hfa15 := hfit (addr + 15) (by omega); have hfa25 := hfit (addr + 25) (by omega)
  have hfq := hfit (rem1 / S2) ((Nat.div_le_self rem1 S2).trans hrem1)
  have hfr := hfit (rem1 % S2) ((Nat.mod_le rem1 S2).trans hrem1)
  have hfpl := hfit (ptr1 * L) (le_trans (Nat.le_add_right (ptr1 * L) (rem1 / S2)) (by omega))
  have hfs := hfit (ptr1 * L + rem1 / S2) (by omega)
  have hf3s := hfit (3 * (ptr1 * L + rem1 / S2)) (by omega)
  have hf3sw := hfit (3 * (ptr1 * L + rem1 / S2) * wT1) (by omega)
  have hfp := hfit (oMD + 3 * (ptr1 * L + rem1 / S2) * wT1) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelMiniInit
  wram_exec [hbase, hoff, hptr1, hm6, hm8, hm15, hm25, hf3, hf6, hf8, hf15, hf25,
    hfa6, hfa8, hfa15, hfa25, hfq, hfr, hfpl, hfs, hf3s, hf3sw, hfp]
  wram_simp [hbase, hoff, hptr1, hm6, hm8, hm15, hm25]

private lemma r1SelLongMiniPrep_exec {w addr ptr2 ptrM rem wT1 oLM bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwT1 : 1 ≤ wT1)
    (hpos : oLM + (ptr2 + ptrM + rem) * wT1 ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hptr2 : x.regs R1Reg.rPtr2 = ptr2)
    (hptr1 : x.regs R1Reg.rPtr1 = ptrM) (hrem : x.regs R1Reg.rRem = rem)
    (hrW : x.regs R1Reg.rW = wT1) (hm26 : x.mem (addr + 26) = oLM) :
    ∃ y, ExecWithin w r1SelLongMiniPrep x y 7 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rBlk = x.regs R1Reg.rBlk ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      y.regs R1Reg.sPos = oLM + (ptr2 + ptrM + rem) * wT1 ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : ptr2 + ptrM + rem ≤ (ptr2 + ptrM + rem) * wT1 := Nat.le_mul_of_pos_right _ hwT1
  have hf26 := hfit 26 (by omega); have hfa26 := hfit (addr + 26) (by omega)
  have hfs1 := hfit (ptr2 + ptrM) (by omega); have hfs2 := hfit (ptr2 + ptrM + rem) (by omega)
  have hfm := hfit ((ptr2 + ptrM + rem) * wT1) (by omega)
  have hfp := hfit (oLM + (ptr2 + ptrM + rem) * wT1) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelLongMiniPrep
  wram_exec [hbase, hptr2, hptr1, hrem, hrW, hm26, hf26, hfa26, hfs1, hfs2, hfm, hfp]
  wram_simp [hbase, hptr2, hptr1, hrem, hrW, hm26]

private lemma r1SelLongMiniFin_exec {w v1 v2 bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (hsum : v1 + v2 ≤ bound)
    (hblk : x.regs R1Reg.rBlk = v1) (hout : x.regs R1Reg.sOut = v2) :
    ∃ y, ExecWithin w r1SelLongMiniFin x y 1 ∧
      y.regs R1Reg.out = v1 + v2 ∧ y.regs R1Reg.base = x.regs R1Reg.base ∧
      y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧ y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧
      y.mem = x.mem := by
  have hfs : Fits w (v1 + v2) := lt_of_le_of_lt hsum hbound
  refine WP.exists_execWithin ?_
  unfold r1SelLongMiniFin
  wram_exec [hblk, hout, hfs]
  wram_simp [hblk, hout]

private lemma r1SelShortPrep1_exec {w addr startG relStart b wBlk bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hb : 0 < b)
    (hsm : startG + relStart ≤ bound) (hpos : ((startG + relStart) / b) * wBlk ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hblk : x.regs R1Reg.rBlk = startG)
    (hoff : x.regs R1Reg.rOff = relStart)
    (hm2 : x.mem (addr + 2) = b) (hm9 : x.mem (addr + 9) = wBlk) :
    ∃ y, ExecWithin w r1SelShortPrep1 x y 10 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rRem = x.regs R1Reg.rRem ∧
      y.regs R1Reg.rB = b ∧ y.regs R1Reg.rQ = (startG + relStart) / b ∧
      y.regs R1Reg.rOff = (startG + relStart) % b ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wBlk ∧ y.regs R1Reg.sPos = ((startG + relStart) / b) * wBlk ∧
      y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hf2 := hfit 2 (by omega); have hf9 := hfit 9 (by omega)
  have hfa2 := hfit (addr + 2) (by omega); have hfa9 := hfit (addr + 9) (by omega)
  have hfsm := hfit (startG + relStart) hsm
  have hfq := hfit ((startG + relStart) / b) ((Nat.div_le_self _ b).trans hsm)
  have hfo := hfit ((startG + relStart) % b) ((Nat.mod_le _ b).trans hsm)
  have hfp := hfit ((startG + relStart) / b * wBlk) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelShortPrep1
  wram_exec [hbase, hblk, hoff, hm2, hm9, hf2, hf9, hfa2, hfa9, hfsm, hfq, hfo, hfp]
  wram_simp [hbase, hblk, hoff, hm2, hm9]

private lemma r1SelShortPrep2A_exec {w addr A blk0 c b off wB oFrR bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwB : 1 ≤ wB)
    (hpos : oFrR + ((blk0 * A + c) * (b + 1) + off) * wB ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (hoff : x.regs R1Reg.rOff = off) (hout : x.regs R1Reg.sOut = blk0)
    (hm0 : x.mem (addr + 0) = A) (hm11 : x.mem (addr + 11) = wB)
    (hm18 : x.mem (addr + 18) = oFrR) (hm27 : x.mem (addr + 27) = b + 1) :
    ∃ y, ExecWithin w r1SelShortPrep2A x y 18 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rA = A ∧
      y.regs R1Reg.rB = x.regs R1Reg.rB ∧ y.regs R1Reg.rQ = x.regs R1Reg.rQ ∧
      y.regs R1Reg.rOff = off ∧ y.regs R1Reg.rRem = x.regs R1Reg.rRem ∧
      y.regs R1Reg.rTmp2 = blk0 * A + c ∧ y.regs R1Reg.rW = wB ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = wB ∧
      y.regs R1Reg.sPos = oFrR + ((blk0 * A + c) * (b + 1) + off) * wB ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : (blk0 * A + c) * (b + 1) + off ≤ ((blk0 * A + c) * (b + 1) + off) * wB :=
    Nat.le_mul_of_pos_right _ hwB
  have h2 : blk0 * A + c ≤ (blk0 * A + c) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hm0' : x.mem addr = A := by simpa using hm0
  have hf11 := hfit 11 (by omega); have hf18 := hfit 18 (by omega); have hf27 := hfit 27 (by omega)
  have hfa11 := hfit (addr + 11) (by omega); have hfa18 := hfit (addr + 18) (by omega)
  have hfa27 := hfit (addr + 27) (by omega)
  have hfba := hfit (blk0 * A) (by omega); have hfbac := hfit (blk0 * A + c) (by omega)
  have hfbacb := hfit ((blk0 * A + c) * (b + 1)) (by omega)
  have hfi := hfit ((blk0 * A + c) * (b + 1) + off) (by omega)
  have hfm := hfit (((blk0 * A + c) * (b + 1) + off) * wB) (by omega)
  have hfp := hfit (oFrR + ((blk0 * A + c) * (b + 1) + off) * wB) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelShortPrep2A
  wram_exec [hbase, harg1, hoff, hout, hm0', hm11, hm18, hm27,
    hf11, hf18, hf27, hfa11, hfa18, hfa27, hfba, hfbac, hfbacb, hfi, hfm, hfp]
  wram_simp [hbase, harg1, hoff, hout, hm0', hm11, hm18, hm27]

private lemma r1SelShortPrep2B_exec {w p b off wB rBefore bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (hsum : p + (b - off) * wB ≤ bound) (hb : b ≤ bound)
    (hout : x.regs R1Reg.sOut = rBefore) (hB : x.regs R1Reg.rB = b)
    (hoff : x.regs R1Reg.rOff = off) (hrW : x.regs R1Reg.rW = wB)
    (hsPos : x.regs R1Reg.sPos = p) :
    ∃ y, ExecWithin w r1SelShortPrep2B x y 4 ∧
      y.regs R1Reg.rPtr1 = rBefore ∧ y.regs R1Reg.sPos = p + (b - off) * wB ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      (∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rPtr1 → r ≠ R1Reg.rTmp → y.regs r = x.regs r) ∧
      y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hfd := hfit (b - off) (by omega)
  have hfm := hfit ((b - off) * wB) (by omega)
  have hfs := hfit (p + (b - off) * wB) hsum
  refine WP.exists_execWithin ?_
  unfold r1SelShortPrep2B
  wram_exec [hout, hB, hoff, hrW, hsPos, hfd, hfm, hfs]
  refine ⟨by wram_simp [hout], by wram_simp [hB, hoff, hrW, hsPos], by wram_simp, by wram_simp,
    fun r hr h1 h2 ↦ by
      have h3 : r ≠ R1Reg.sPos := fun h ↦ by subst h; rw [R1Reg.sPos_val] at hr; omega
      rw [Data.set_regs_of_ne h3, Data.set_regs_of_ne h2, Data.set_regs_of_ne h2,
        Data.set_regs_of_ne h1], rfl⟩

private lemma r1SelShortInBlk0_exec {w v1 v2 bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (hv1 : v1 ≤ bound)
    (hout : x.regs R1Reg.sOut = v1) (hptr1 : x.regs R1Reg.rPtr1 = v2) :
    ∃ y, ExecWithin w r1SelShortInBlk0 x y 1 ∧
      y.regs R1Reg.rPtr2 = v1 - v2 ∧
      (∀ r : Fin 26, r ≠ R1Reg.rPtr2 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  have hfd : Fits w (v1 - v2) := lt_of_le_of_lt (by omega) hbound
  refine WP.exists_execWithin ?_
  unfold r1SelShortInBlk0
  wram_exec [hout, hptr1, hfd]
  exact ⟨by wram_simp [hout, hptr1], fun r hr ↦ by rw [Data.set_regs_of_ne hr], rfl⟩

private lemma r1SelShort0Prep_exec {w addr t2 b rBefore rem wB oFrS bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwB : 1 ≤ wB)
    (hpos : oFrS + (t2 * b + (rBefore + rem)) * wB ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (ht2 : x.regs R1Reg.rTmp2 = t2)
    (hB : x.regs R1Reg.rB = b) (hptr1 : x.regs R1Reg.rPtr1 = rBefore)
    (hrem : x.regs R1Reg.rRem = rem) (hrW : x.regs R1Reg.rW = wB)
    (hm19 : x.mem (addr + 19) = oFrS) :
    ∃ y, ExecWithin w r1SelShort0Prep x y 8 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rQ = x.regs R1Reg.rQ ∧
      y.regs R1Reg.rB = b ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = x.regs R1Reg.sLen ∧
      y.regs R1Reg.sPos = oFrS + (t2 * b + (rBefore + rem)) * wB ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : t2 * b + (rBefore + rem) ≤ (t2 * b + (rBefore + rem)) * wB :=
    Nat.le_mul_of_pos_right _ hwB
  have hf19 := hfit 19 (by omega); have hfa19 := hfit (addr + 19) (by omega)
  have hftb := hfit (t2 * b) (by omega); have hfrr := hfit (rBefore + rem) (by omega)
  have hfi := hfit (t2 * b + (rBefore + rem)) (by omega)
  have hfm := hfit ((t2 * b + (rBefore + rem)) * wB) (by omega)
  have hfp := hfit (oFrS + (t2 * b + (rBefore + rem)) * wB) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelShort0Prep
  wram_exec [hbase, ht2, hB, hptr1, hrem, hrW, hm19, hf19, hfa19, hftb, hfrr, hfi, hfm, hfp]
  wram_simp [hbase, ht2, hB, hptr1, hrem, hrW, hm19]

private lemma r1SelShortFin_exec {w q b sVal bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (hsum : q * b + sVal ≤ bound)
    (hQ : x.regs R1Reg.rQ = q) (hB : x.regs R1Reg.rB = b) (hout : x.regs R1Reg.sOut = sVal) :
    ∃ y, ExecWithin w r1SelShortFin x y 2 ∧
      y.regs R1Reg.out = q * b + sVal ∧ y.regs R1Reg.base = x.regs R1Reg.base ∧
      y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧ y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧
      y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hfqb := hfit (q * b) (by omega); have hfs := hfit (q * b + sVal) hsum
  refine WP.exists_execWithin ?_
  unfold r1SelShortFin
  wram_exec [hQ, hB, hout, hfqb, hfs]
  wram_simp [hQ, hB, hout]

private lemma r1SelShort1PrepA_exec {w addr q wBlk bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwBlk : 1 ≤ wBlk)
    (hpos : (q + 1) * wBlk ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hQ : x.regs R1Reg.rQ = q)
    (hm9 : x.mem (addr + 9) = wBlk) :
    ∃ y, ExecWithin w r1SelShort1PrepA x y 6 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rA = x.regs R1Reg.rA ∧
      y.regs R1Reg.rB = x.regs R1Reg.rB ∧ y.regs R1Reg.rQ = q + 1 ∧
      y.regs R1Reg.rPtr2 = x.regs R1Reg.rPtr2 ∧ y.regs R1Reg.rRem = x.regs R1Reg.rRem ∧
      y.regs R1Reg.rW = x.regs R1Reg.rW ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wBlk ∧ y.regs R1Reg.sPos = (q + 1) * wBlk ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : q + 1 ≤ (q + 1) * wBlk := Nat.le_mul_of_pos_right _ hwBlk
  have hf1 := hfit 1 (by omega); have hf9 := hfit 9 (by omega)
  have hfa9 := hfit (addr + 9) (by omega)
  have hfq1 := hfit (q + 1) (by omega); have hfp := hfit ((q + 1) * wBlk) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelShort1PrepA
  wram_exec [hbase, hQ, hm9, hf1, hf9, hfa9, hfq1, hfp]
  wram_simp [hbase, hQ, hm9]

private lemma r1SelShort1PrepB_exec {w addr A c b blk1 rem in0 wB oFrS bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hb : 1 ≤ b) (hwB : 1 ≤ wB)
    (_hrem_b : rem ≤ bound) (hpos : oFrS + ((blk1 * A + c) * b + (rem - in0)) * wB ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (hA : x.regs R1Reg.rA = A) (hB : x.regs R1Reg.rB = b)
    (hout : x.regs R1Reg.sOut = blk1) (hrem : x.regs R1Reg.rRem = rem)
    (hptr2 : x.regs R1Reg.rPtr2 = in0) (hrW : x.regs R1Reg.rW = wB)
    (hm19 : x.mem (addr + 19) = oFrS) :
    ∃ y, ExecWithin w r1SelShort1PrepB x y 11 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rQ = x.regs R1Reg.rQ ∧
      y.regs R1Reg.rB = b ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wB ∧
      y.regs R1Reg.sPos = oFrS + ((blk1 * A + c) * b + (rem - in0)) * wB ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : (blk1 * A + c) * b + (rem - in0) ≤ ((blk1 * A + c) * b + (rem - in0)) * wB :=
    Nat.le_mul_of_pos_right _ hwB
  have h2 : blk1 * A + c ≤ (blk1 * A + c) * b := Nat.le_mul_of_pos_right _ hb
  have hf19 := hfit 19 (by omega); have hfa19 := hfit (addr + 19) (by omega)
  have hfba := hfit (blk1 * A) (by omega); have hfbac := hfit (blk1 * A + c) (by omega)
  have hfbacb := hfit ((blk1 * A + c) * b) (by omega)
  have hfd := hfit (rem - in0) (by omega)
  have hfi := hfit ((blk1 * A + c) * b + (rem - in0)) (by omega)
  have hfm := hfit (((blk1 * A + c) * b + (rem - in0)) * wB) (by omega)
  have hfp := hfit (oFrS + ((blk1 * A + c) * b + (rem - in0)) * wB) hpos
  refine WP.exists_execWithin ?_
  unfold r1SelShort1PrepB
  wram_exec [hbase, harg1, hA, hB, hout, hrem, hptr2, hrW, hm19,
    hf19, hfa19, hfba, hfbac, hfbacb, hfd, hfi, hfm, hfp]
  wram_simp [hbase, harg1, hA, hB, hout, hrem, hptr2, hrW, hm19]

private lemma r1SelSuperA_exec {w addr A c k : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwPtr_lt : r1PtrWidth A S.length < w)
    (hk_b : k ≤ (buildR1Data A S).bits.length)
    (hlayout : R1At addr w A S x.mem)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (harg2 : x.regs R1Reg.arg2 = k)
    (hcb : c < (buildR1Data A S).cSuperBase.length)
    (hsd0 : 4 * ((buildR1Data A S).cSuperBase[c]'hcb + k / r1SelS1 S.length) <
      (buildR1Data A S).superDir.length)
    (hsd1 : 4 * ((buildR1Data A S).cSuperBase[c]'hcb + k / r1SelS1 S.length) + 1 <
      (buildR1Data A S).superDir.length)
    (hsd2 : 4 * ((buildR1Data A S).cSuperBase[c]'hcb + k / r1SelS1 S.length) + 2 <
      (buildR1Data A S).superDir.length) :
    let D := buildR1Data A S
    let sIdx := D.cSuperBase[c]'hcb + k / r1SelS1 S.length
    ∃ y, ExecWithin w r1SelSuperA x y 84 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = k ∧
      y.regs R1Reg.rOff = k % r1SelS1 S.length ∧
      y.regs R1Reg.rBlk = D.superDir[4 * sIdx]'hsd0 ∧
      y.regs R1Reg.rFlag = D.superDir[4 * sIdx + 1]'hsd1 ∧
      y.regs R1Reg.rW = r1PtrWidth A S.length ∧
      y.regs R1Reg.sBase = addr + 28 ∧ y.regs R1Reg.sLen = r1PtrWidth A S.length ∧
      y.regs R1Reg.sPos = r1OffSD A S + (4 * sIdx + 2) * r1PtrWidth A S.length ∧
      y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length; set wPtr := r1PtrWidth A N
  set oCB := r1OffCB A S; set oSD := r1OffSD A S; set S1 := r1SelS1 N
  set sIdx := D.cSuperBase[c]'hcb + k / S1
  set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have hS1_pos : 1 ≤ S1 := (r1Params_pos A N).2.2.2.2.2.2.1
  have hwPtr_pos : 1 ≤ wPtr := one_le_bitWidth _
  have ⟨_, _, _, _, _, _, _, hm7, _, _, _, _, _, _, hm14, _, _, _, _, _, _, _, hm22, hm23, _, _, _,
    _, hbitsAt⟩ := hlayout
  obtain ⟨_, _, _, _, _, _, hread_cb, hread_sd, _, _, _⟩ := r1_read_arrays hA hS
  have hcb_r := hread_cb c hcb
  have hsd_r0 := hread_sd (4 * sIdx) hsd0
  have hsd_r1 := hread_sd (4 * sIdx + 1) hsd1
  have hsd_r2 := hread_sd (4 * sIdx + 2) hsd2
  have hp1 : oSD + 4 * sIdx * wPtr + wPtr = oSD + (4 * sIdx + 1) * wPtr := by ring
  have hp2 : oSD + (4 * sIdx + 1) * wPtr + wPtr = oSD + (4 * sIdx + 2) * wPtr := by ring
  have hcb_le : oCB + c * wPtr ≤ bound := by
    have h : oCB + c * wPtr + wPtr ≤ D.bits.length := hcb_r.1; omega
  have hsd0_le : oSD + 4 * sIdx * wPtr ≤ bound := by
    have h : oSD + 4 * sIdx * wPtr + wPtr ≤ D.bits.length := hsd_r0.1; omega
  have hsd1_le : oSD + (4 * sIdx + 1) * wPtr ≤ bound := by
    have h : oSD + (4 * sIdx + 1) * wPtr + wPtr ≤ D.bits.length := hsd_r1.1; omega
  have hsd2_le : oSD + (4 * sIdx + 2) * wPtr ≤ bound := by
    have h : oSD + (4 * sIdx + 2) * wPtr + wPtr ≤ D.bits.length := hsd_r2.1; omega
  rcases r1SelCBPrep_exec hbound (by omega) hcb_le hbase harg1 hm14 hm22 with
    ⟨u1, hu1, h1b, h1a1, h1a2, h1W, h1sB, h1sL, h1sP, h1m⟩
  rw [harg2] at h1a2
  rcases r1CallRead_exec hw hbits_fit (h1m ▸ hbitsAt) hwPtr_pos hwPtr_lt hcb_r.1
      h1sB h1sP h1sL with ⟨u2, hu2, h2out, h2sB, _, h2sL, h2k, h2m⟩
  rw [hcb_r.2] at h2out
  rcases r1SelSuperInit_exec hbound (by omega) hS1_pos hwPtr_pos (by omega) hsd0_le
      ((h2k _ (by decide)).trans h1b) ((h2k _ (by decide)).trans h1a2)
      ((h2k _ (by decide)).trans h1W) h2out (h2m ▸ h1m ▸ hm7) (h2m ▸ h1m ▸ hm23) with
    ⟨u3, hu3, h3b, h3a1, h3a2, h3off, h3W, h3sB, h3sL, h3sP, h3m⟩
  rw [(h2k _ (by decide)).trans h1a1] at h3a1; rw [h2sB] at h3sB; rw [h2sL] at h3sL
  have hm3 : u3.mem = x.mem := h3m.trans (h2m.trans h1m)
  rcases r1CallRead_exec hw hbits_fit (hm3 ▸ hbitsAt) hwPtr_pos hwPtr_lt hsd_r0.1
      h3sB h3sP h3sL with ⟨u4, hu4, h4out, h4sB, h4sP, h4sL, h4k, h4m⟩
  rw [hsd_r0.2] at h4out
  rcases r1Adv_exec (dst := R1Reg.rBlk) (by decide) (by decide) hbound (by rw [hp1]; exact hsd1_le)
      h4out h4sP ((h4k _ (by decide)).trans h3W) with ⟨u5, hu5, h5blk, h5sP, h5sB, h5sL, h5k, h5m⟩
  rw [h4sB] at h5sB; rw [h4sL] at h5sL; rw [hp1] at h5sP
  have hm5 : u5.mem = x.mem := h5m.trans (h4m.trans hm3)
  have h5k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rBlk → u5.regs r = u3.regs r :=
    fun r hr hn ↦ (h5k r hr hn).trans (h4k r hr)
  rcases r1CallRead_exec hw hbits_fit (hm5 ▸ hbitsAt) hwPtr_pos hwPtr_lt hsd_r1.1
      h5sB h5sP h5sL with ⟨u6, hu6, h6out, h6sB, h6sP, h6sL, h6k, h6m⟩
  rw [hsd_r1.2] at h6out
  rcases r1Adv_exec (dst := R1Reg.rFlag) (by decide) (by decide) hbound (by rw [hp2]; exact hsd2_le)
      h6out h6sP ((h6k _ (by decide)).trans ((h5k' _ (by decide) (by decide)).trans h3W)) with
    ⟨u7, hu7, h7fl, h7sP, h7sB, h7sL, h7k, h7m⟩
  rw [h6sB] at h7sB; rw [h6sL] at h7sL; rw [hp2] at h7sP
  have h7k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rFlag → u7.regs r = u5.regs r :=
    fun r hr hn ↦ (h7k r hr hn).trans (h6k r hr)
  have h73 : ∀ r : Fin 26, r.val < 16 ∧ r ≠ R1Reg.rBlk ∧ r ≠ R1Reg.rFlag →
      u7.regs r = u3.regs r := fun r ⟨hr, h1, h2⟩ ↦ (h7k' r hr h2).trans (h5k' r hr h1)
  unfold r1SelSuperA
  exact ⟨u7, (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq hu7)))))).mono (by decide),
    (h73 _ (by decide)).trans h3b, (h73 _ (by decide)).trans h3a1, (h73 _ (by decide)).trans h3a2,
    (h73 _ (by decide)).trans h3off, (h7k' _ (by decide) (by decide)).trans h5blk, h7fl,
    (h73 _ (by decide)).trans h3W, h7sB, h7sL, h7sP, h7m.trans (h6m.trans hm5)⟩

private lemma r1SelSuperB_exec {w addr A sIdx : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwPtr_lt : r1PtrWidth A S.length < w)
    (hbitsAt : BitsAt (addr + 28) w (buildR1Data A S).bits x.mem)
    (hsd2 : 4 * sIdx + 2 < (buildR1Data A S).superDir.length)
    (hsd3 : 4 * sIdx + 3 < (buildR1Data A S).superDir.length)
    (hrW : x.regs R1Reg.rW = r1PtrWidth A S.length)
    (hsB : x.regs R1Reg.sBase = addr + 28)
    (hsL : x.regs R1Reg.sLen = r1PtrWidth A S.length)
    (hsP : x.regs R1Reg.sPos = r1OffSD A S + (4 * sIdx + 2) * r1PtrWidth A S.length) :
    let D := buildR1Data A S
    ∃ y, ExecWithin w r1SelSuperB x y 40 ∧
      y.regs R1Reg.rPtr1 = D.superDir[4 * sIdx + 2]'hsd2 ∧
      y.regs R1Reg.rPtr2 = D.superDir[4 * sIdx + 3]'hsd3 ∧
      y.regs R1Reg.rTmp = 1 ∧ y.regs R1Reg.sBase = addr + 28 ∧
      (∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rPtr1 → r ≠ R1Reg.rPtr2 → r ≠ R1Reg.rTmp →
        y.regs r = x.regs r) ∧ y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length; set wPtr := r1PtrWidth A N
  set oSD := r1OffSD A S; set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have hwPtr_pos : 1 ≤ wPtr := one_le_bitWidth _
  obtain ⟨_, _, _, _, _, _, _, hread_sd, _, _, _⟩ := r1_read_arrays hA hS
  have hsd_r2 := hread_sd (4 * sIdx + 2) hsd2
  have hsd_r3 := hread_sd (4 * sIdx + 3) hsd3
  have hp3 : oSD + (4 * sIdx + 2) * wPtr + wPtr = oSD + (4 * sIdx + 3) * wPtr := by ring
  have hsd3_le : oSD + (4 * sIdx + 3) * wPtr ≤ bound := by
    have h : oSD + (4 * sIdx + 3) * wPtr + wPtr ≤ D.bits.length := hsd_r3.1; omega
  rcases r1CallRead_exec hw hbits_fit hbitsAt hwPtr_pos hwPtr_lt hsd_r2.1
      hsB hsP hsL with ⟨u8, hu8, h8out, h8sB, h8sP, h8sL, h8k, h8m⟩
  rw [hsd_r2.2] at h8out
  rcases r1Adv_exec (dst := R1Reg.rPtr1) (by decide) (by decide) hbound (by rw [hp3]; exact hsd3_le)
      h8out h8sP ((h8k _ (by decide)).trans hrW) with
    ⟨u9, hu9, h9p1, h9sP, h9sB, h9sL, h9k, h9m⟩
  rw [h8sB] at h9sB; rw [h8sL] at h9sL; rw [hp3] at h9sP
  have hm9' : u9.mem = x.mem := h9m.trans h8m
  have h9k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rPtr1 → u9.regs r = x.regs r :=
    fun r hr hn ↦ (h9k r hr hn).trans (h8k r hr)
  rcases r1CallRead_exec hw hbits_fit (hm9' ▸ hbitsAt) hwPtr_pos hwPtr_lt hsd_r3.1
      h9sB h9sP h9sL with ⟨u10, hu10, h10out, h10sB, _, _, h10k, h10m⟩
  rw [hsd_r3.2] at h10out
  rcases r1Save1_exec (dst := R1Reg.rPtr2) (by decide) (by decide) hbound (by omega) h10out with
    ⟨u11, hu11, h11p2, h11t, h11sB, _, h11k, h11m⟩
  rw [h10sB] at h11sB
  unfold r1SelSuperB
  exact ⟨u11, (hu8.seq (hu9.seq (hu10.seq hu11))).mono (by decide),
    (h11k _ (by decide) (by decide) (by decide)).trans ((h10k _ (by decide)).trans h9p1),
    h11p2, h11t, h11sB,
    fun r hr h1 h2 h3 ↦ (h11k r hr h2 h3).trans ((h10k r hr).trans (h9k' r hr h1)),
    h11m.trans (h10m.trans hm9')⟩

private lemma r1SelMiniDir_exec {w addr A rem1 ptr1 startG ptr2 : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwT1_lt : bitWidth (r1SelT1 S.length) < w)
    (hrem1_b : rem1 ≤ (buildR1Data A S).bits.length)
    (hlayout : R1At addr w A S x.mem)
    (hbase : x.regs R1Reg.base = addr) (hoff : x.regs R1Reg.rOff = rem1)
    (hblk : x.regs R1Reg.rBlk = startG) (hptr1 : x.regs R1Reg.rPtr1 = ptr1)
    (hptr2 : x.regs R1Reg.rPtr2 = ptr2) (hsBase : x.regs R1Reg.sBase = addr + 28)
    (hmd0 : 3 * (ptr1 * r1L S.length + rem1 / r1SelS2 S.length) < (buildR1Data A S).miniDir.length)
    (hmd1 : 3 * (ptr1 * r1L S.length + rem1 / r1SelS2 S.length) + 1 <
      (buildR1Data A S).miniDir.length)
    (hmd2 : 3 * (ptr1 * r1L S.length + rem1 / r1SelS2 S.length) + 2 <
      (buildR1Data A S).miniDir.length) :
    let D := buildR1Data A S
    let mIdx := ptr1 * r1L S.length + rem1 / r1SelS2 S.length
    ∃ y, ExecWithin w r1SelMiniDirCode x y 82 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rBlk = startG ∧
      y.regs R1Reg.rPtr2 = ptr2 ∧ y.regs R1Reg.rRem = rem1 % r1SelS2 S.length ∧
      y.regs R1Reg.rOff = D.miniDir[3 * mIdx]'hmd0 ∧
      y.regs R1Reg.rFlag = D.miniDir[3 * mIdx + 1]'hmd1 ∧
      y.regs R1Reg.rPtr1 = D.miniDir[3 * mIdx + 2]'hmd2 ∧
      y.regs R1Reg.rTmp = 1 ∧ y.regs R1Reg.rW = bitWidth (r1SelT1 S.length) ∧
      y.regs R1Reg.sBase = addr + 28 ∧ y.regs R1Reg.sLen = bitWidth (r1SelT1 S.length) ∧
      y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length; set wT1 := bitWidth (r1SelT1 N)
  set oMD := r1OffMD A S; set S2 := r1SelS2 N; set L := r1L N
  set mIdx := ptr1 * L + rem1 / S2
  set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have hS2_pos : 1 ≤ S2 := (r1Params_pos A N).2.2.2.2.2.1
  have hwT1_pos : 1 ≤ wT1 := one_le_bitWidth _
  have ⟨_, _, _, _, _, _, hm6, _, hm8, _, _, _, _, _, _, hm15, _, _, _, _, _, _, _, _, _, hm25, _,
    _, hbitsAt⟩ := hlayout
  obtain ⟨_, _, _, _, _, _, _, _, _, hread_md, _⟩ := r1_read_arrays hA hS
  have hmd_r0 := hread_md (3 * mIdx) hmd0
  have hmd_r1 := hread_md (3 * mIdx + 1) hmd1
  have hmd_r2 := hread_md (3 * mIdx + 2) hmd2
  have hp1 : oMD + 3 * mIdx * wT1 + wT1 = oMD + (3 * mIdx + 1) * wT1 := by ring
  have hp2 : oMD + (3 * mIdx + 1) * wT1 + wT1 = oMD + (3 * mIdx + 2) * wT1 := by ring
  have hmd0_le : oMD + 3 * mIdx * wT1 ≤ bound := by
    have h : oMD + 3 * mIdx * wT1 + wT1 ≤ D.bits.length := hmd_r0.1; omega
  have hmd1_le : oMD + (3 * mIdx + 1) * wT1 ≤ bound := by
    have h : oMD + (3 * mIdx + 1) * wT1 + wT1 ≤ D.bits.length := hmd_r1.1; omega
  have hmd2_le : oMD + (3 * mIdx + 2) * wT1 ≤ bound := by
    have h : oMD + (3 * mIdx + 2) * wT1 + wT1 ≤ D.bits.length := hmd_r2.1; omega
  rcases r1SelMiniInit_exec hbound (by omega) hS2_pos hwT1_pos (by omega) hmd0_le hbase hoff hptr1
      hm6 hm8 hm15 hm25 with
    ⟨u1, hu1, h1b, h1a1, h1a2, h1blk, h1p2, h1rem, h1W, h1sB, h1sL, h1sP, h1m⟩
  rw [hblk] at h1blk; rw [hptr2] at h1p2; rw [hsBase] at h1sB
  rcases r1CallRead_exec hw hbits_fit (h1m ▸ hbitsAt) hwT1_pos hwT1_lt hmd_r0.1
      h1sB h1sP h1sL with ⟨u2, hu2, h2out, h2sB, h2sP, h2sL, h2k, h2m⟩
  rw [hmd_r0.2] at h2out
  rcases r1Adv_exec (dst := R1Reg.rOff) (by decide) (by decide) hbound (by rw [hp1]; exact hmd1_le)
      h2out h2sP ((h2k _ (by decide)).trans h1W) with ⟨u3, hu3, h3off, h3sP, h3sB, h3sL, h3k, h3m⟩
  rw [h2sB] at h3sB; rw [h2sL] at h3sL; rw [hp1] at h3sP
  have hm3 : u3.mem = x.mem := h3m.trans (h2m.trans h1m)
  have h3k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rOff → u3.regs r = u1.regs r :=
    fun r hr hn ↦ (h3k r hr hn).trans (h2k r hr)
  rcases r1CallRead_exec hw hbits_fit (hm3 ▸ hbitsAt) hwT1_pos hwT1_lt hmd_r1.1
      h3sB h3sP h3sL with ⟨u4, hu4, h4out, h4sB, h4sP, h4sL, h4k, h4m⟩
  rw [hmd_r1.2] at h4out
  rcases r1Adv_exec (dst := R1Reg.rFlag) (by decide) (by decide) hbound (by rw [hp2]; exact hmd2_le)
      h4out h4sP ((h4k _ (by decide)).trans ((h3k' _ (by decide) (by decide)).trans h1W)) with
    ⟨u5, hu5, h5fl, h5sP, h5sB, h5sL, h5k, h5m⟩
  rw [h4sB] at h5sB; rw [h4sL] at h5sL; rw [hp2] at h5sP
  have hm5 : u5.mem = x.mem := h5m.trans (h4m.trans hm3)
  have h5k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rFlag → u5.regs r = u3.regs r :=
    fun r hr hn ↦ (h5k r hr hn).trans (h4k r hr)
  rcases r1CallRead_exec hw hbits_fit (hm5 ▸ hbitsAt) hwT1_pos hwT1_lt hmd_r2.1
      h5sB h5sP h5sL with ⟨u6, hu6, h6out, h6sB, _, h6sL, h6k, h6m⟩
  rw [hmd_r2.2] at h6out
  rcases r1Save1_exec (dst := R1Reg.rPtr1) (by decide) (by decide) hbound (by omega) h6out with
    ⟨u7, hu7, h7p1, h7t, h7sB, h7sL, h7k, h7m⟩
  rw [h6sB] at h7sB; rw [h6sL] at h7sL
  have h7k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rPtr1 → r ≠ R1Reg.rTmp →
      u7.regs r = u5.regs r := fun r hr h1 h2 ↦ (h7k r hr h1 h2).trans (h6k r hr)
  have h71 : ∀ r : Fin 26, r.val < 16 ∧ r ≠ R1Reg.rOff ∧ r ≠ R1Reg.rFlag ∧
      r ≠ R1Reg.rPtr1 ∧ r ≠ R1Reg.rTmp → u7.regs r = u1.regs r := fun r ⟨hr, h1, h2, h3, h4⟩ ↦
    (h7k' r hr h3 h4).trans ((h5k' r hr h2).trans (h3k' r hr h1))
  unfold r1SelMiniDirCode
  exact ⟨u7, (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq hu7)))))).mono (by decide),
    (h71 _ (by decide)).trans h1b, (h71 _ (by decide)).trans h1a1, (h71 _ (by decide)).trans h1a2,
    (h71 _ (by decide)).trans h1blk, (h71 _ (by decide)).trans h1p2,
    (h71 _ (by decide)).trans h1rem,
    (h7k' _ (by decide) (by decide) (by decide)).trans
      ((h5k' _ (by decide) (by decide)).trans h3off),
    (h7k' _ (by decide) (by decide) (by decide)).trans h5fl, h7p1, h7t,
    (h71 _ (by decide)).trans h1W, h7sB, h7sL, h7m.trans (h6m.trans hm5)⟩

private theorem r1SelShortMini_exec {w addr A c k g m rem vStartG relStart : ℕ}
    {S : List ℕ} {x2 : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwBlk_lt : r1BlockWidth A S.length < w) (hwB_lt : bitWidth (r1BlockSize A S.length) < w)
    (hc : c < A) (hk : k < S.count c)
    (hkgm : g * r1SelS1 S.length + (m * r1SelS2 S.length + rem) = k)
    (hrem_lt : rem < r1SelS2 S.length) (hlm_f : r1IsLongMini A S c g m = false)
    (hstartM_eq : vStartG + relStart = strSelect S c (g * r1SelS1 S.length + m * r1SelS2 S.length))
    (hlayout : R1At addr w A S x2.mem)
    (h2b : x2.regs R1Reg.base = addr) (h2a1 : x2.regs R1Reg.arg1 = c)
    (h2a2 : x2.regs R1Reg.arg2 = k) (h2blk : x2.regs R1Reg.rBlk = vStartG)
    (h2off : x2.regs R1Reg.rOff = relStart) (h2rem : x2.regs R1Reg.rRem = rem)
    (h2sB : x2.regs R1Reg.sBase = addr + 28)
    (hlook : (let D := buildR1Data A S; let b := r1BlockSize A S.length
      let startM := vStartG + relStart; let q := startM / b; let off := startM % b
      let blk0 := D.rawBlocks.getD q 0
      let rBefore := D.frRank.getD ((blk0 * A + c) * (b + 1) + off) 0
      let rTotal := D.frRank.getD ((blk0 * A + c) * (b + 1) + b) 0
      let inBlk0 := rTotal - rBefore
      if rem < inBlk0 then q * b + D.frSelect.getD ((blk0 * A + c) * b + (rBefore + rem)) 0
      else let blk1 := D.rawBlocks.getD (q + 1) 0
        (q + 1) * b + D.frSelect.getD ((blk1 * A + c) * b + (rem - inBlk0)) 0) =
      strSelect S c k) :
    ∃ y, ExecWithin w r1SelShortMiniCode x2 y 144 ∧
      y.regs R1Reg.out = strSelect S c k ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = k ∧
      y.mem = x2.mem := by
  set D := buildR1Data A S; set N := S.length; set b := r1BlockSize A N
  set S1 := r1SelS1 N; set S2 := r1SelS2 N; set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have ⟨_, _, hb_pos, _, _, _, _, _⟩ := r1Params_pos A N
  have ⟨hm0, _, hm2, _, _, _, _, _, _, hm9, _, hm11, _, _, _, _, _, _, hm18, hm19, _, _, _, _,
    _, _, _, hm27, hbitsAt⟩ := hlayout
  obtain ⟨hread_raw, _, hread_frR, hread_frS, _, _, _, _, _, _, _⟩ := r1_read_arrays hA hS
  have hN_le_bits : N ≤ D.bits.length := r1_length_le_bits hA
  have hk_le_bits : k ≤ D.bits.length :=
    (le_of_lt hk).trans ((List.count_le_length).trans hN_le_bits)
  set startM := vStartG + relStart
  have hstartM_lt : startM < N := by rw [hstartM_eq]; exact strSelect_lt (by omega)
  set q := startM / b; set off := startM % b
  have hoff_lt : off < b := Nat.mod_lt startM (by omega)
  have hq_raw : q < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
    have : q ≤ N / b := Nat.div_le_div_right (le_of_lt hstartM_lt)
    change q < N / b + 1 + 1; omega
  have hq1_raw : q + 1 < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
    have : q ≤ N / b := Nat.div_le_div_right (le_of_lt hstartM_lt)
    change q + 1 < N / b + 1 + 1; omega
  have hblk0_lt : D.rawBlocks[q]'hq_raw < A ^ b :=
    (r1_rawBlock_unpack (by omega) hS (by
      rw [(buildR1Data_spec A S).2.2.1] at hq_raw; simpa using hq_raw)).1
  have hblk1_lt : D.rawBlocks[q + 1]'hq1_raw < A ^ b :=
    (r1_rawBlock_unpack (by omega) hS (by
      rw [(buildR1Data_spec A S).2.2.1] at hq1_raw; simpa using hq1_raw)).1
  set blk0 := D.rawBlocks[q]'hq_raw; set blk1 := D.rawBlocks[q + 1]'hq1_raw
  have hraw0_r := hread_raw q hq_raw; have hraw1_r := hread_raw (q + 1) hq1_raw
  obtain ⟨hrB_lt, _⟩ := r1_frRank_getElem A S hblk0_lt hc (le_of_lt hoff_lt)
  obtain ⟨hrT_lt, _⟩ := r1_frRank_getElem A S hblk0_lt hc le_rfl
  have hfrB_r := hread_frR ((blk0 * A + c) * (b + 1) + off) hrB_lt
  have hfrT_r := hread_frR ((blk0 * A + c) * (b + 1) + b) hrT_lt
  have hpos_step : r1OffFrR A S + ((blk0 * A + c) * (b + 1) + off) * bitWidth b +
      (b - off) * bitWidth b = r1OffFrR A S + ((blk0 * A + c) * (b + 1) + b) * bitWidth b := by
    have h1 : (b - off) * bitWidth b + off * bitWidth b = b * bitWidth b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hoff_lt)]
    have h2 : ((blk0 * A + c) * (b + 1) + off) * bitWidth b =
        ((blk0 * A + c) * (b + 1)) * bitWidth b + off * bitWidth b := by ring
    have h3 : ((blk0 * A + c) * (b + 1) + b) * bitWidth b =
        ((blk0 * A + c) * (b + 1)) * bitWidth b + b * bitWidth b := by ring
    omega
  have hraw0_le : q * r1BlockWidth A N ≤ bound := by
    have h : q * r1BlockWidth A N + r1BlockWidth A N ≤ D.bits.length := hraw0_r.1; omega
  have hfrB_le : r1OffFrR A S + ((blk0 * A + c) * (b + 1) + off) * bitWidth b ≤ bound := by
    have h : r1OffFrR A S + ((blk0 * A + c) * (b + 1) + off) * bitWidth b + bitWidth b ≤
        D.bits.length := hfrB_r.1
    omega
  have hfrT_le : r1OffFrR A S + ((blk0 * A + c) * (b + 1) + b) * bitWidth b ≤ bound := by
    have h : r1OffFrR A S + ((blk0 * A + c) * (b + 1) + b) * bitWidth b + bitWidth b ≤
        D.bits.length := hfrT_r.1
    omega
  have hwBlk_pos : 1 ≤ r1BlockWidth A S.length := one_le_bitWidth _
  have hb_le_b : b ≤ bound := by
    have h1 : D.frAccess.length = A ^ b * b := by
      rw [(buildR1Data_spec A S).2.2.2.1]; simp [List.length_flatMap, List.map_const', b, N]
    have h2 : b ≤ A ^ b * b := Nat.le_mul_of_pos_left b (Nat.pow_pos (by omega))
    have h3 : D.frAccess.length * bitWidth A ≤ D.bits.length := by
      change (buildR1Data A S).frAccess.length * bitWidth A ≤ (buildR1Data A S).bits.length
      rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.2]
      simp only [List.length_append, length_encodeArray]; omega
    have h4 : D.frAccess.length ≤ D.frAccess.length * bitWidth A :=
      Nat.le_mul_of_pos_right _ (one_le_bitWidth A)
    omega
  have haddr28 : addr + 28 ≤ bound := by omega
  have hstartM_b : startM ≤ bound := by omega
  rcases r1SelShortPrep1_exec hbound haddr28 hb_pos hstartM_b hraw0_le
      h2b h2blk h2off hm2 hm9 with
    ⟨x3, hx3, h3b, h3a1, h3a2, h3rem, h3B, h3Q, h3off, h3sB, h3sL, h3sP, h3m⟩
  rw [h2a1] at h3a1; rw [h2a2] at h3a2; rw [h2rem] at h3rem; rw [h2sB] at h3sB
  rcases r1CallRead_exec hw hbits_fit (h3m ▸ hbitsAt) hwBlk_pos hwBlk_lt
      hraw0_r.1 h3sB h3sP h3sL with ⟨x4, hx4, h4out, h4sB, _, _, h4k, h4m⟩
  rw [hraw0_r.2] at h4out
  have hm4' : x4.mem = x2.mem := h4m.trans h3m
  rcases r1SelShortPrep2A_exec hbound haddr28 (one_le_bitWidth b) hfrB_le
      ((h4k _ (by decide)).trans h3b) ((h4k _ (by decide)).trans h3a1)
      ((h4k _ (by decide)).trans h3off) h4out
      (hm4' ▸ hm0) (hm4' ▸ hm11) (hm4' ▸ hm18) (hm4' ▸ hm27) with
    ⟨x5, hx5, h5b, h5a1, h5a2, h5A, h5B, h5Q, h5off, h5rem, h5t2, h5W, h5sB, h5sL, h5sP, h5m⟩
  rw [(h4k _ (by decide)).trans h3a2] at h5a2; rw [(h4k _ (by decide)).trans h3B] at h5B
  rw [(h4k _ (by decide)).trans h3Q] at h5Q; rw [(h4k _ (by decide)).trans h3rem] at h5rem
  rw [h4sB] at h5sB
  have hm5' : x5.mem = x2.mem := h5m.trans hm4'
  rcases r1CallRead_exec hw hbits_fit (hm5' ▸ hbitsAt) (one_le_bitWidth b) hwB_lt
      hfrB_r.1 h5sB h5sP h5sL with ⟨x6, hx6, h6out, h6sB, h6sP, h6sL, h6k, h6m⟩
  rw [hfrB_r.2] at h6out
  have hm6' : x6.mem = x2.mem := h6m.trans hm5'
  rcases r1SelShortPrep2B_exec hbound (by rw [hpos_step]; exact hfrT_le) hb_le_b h6out
      ((h6k _ (by decide)).trans h5B) ((h6k _ (by decide)).trans h5off)
      ((h6k _ (by decide)).trans h5W) h6sP with
    ⟨x7, hx7, h7p1, h7sP, h7sB, h7sL, h7k, h7m⟩
  rw [h6sB] at h7sB; rw [h6sL] at h7sL; rw [hpos_step] at h7sP
  have hm7' : x7.mem = x2.mem := h7m.trans hm6'
  have h7k' : ∀ r : Fin 26, r.val < 16 → r ≠ R1Reg.rPtr1 → r ≠ R1Reg.rTmp →
      x7.regs r = x5.regs r := fun r hr h1 h2 ↦ (h7k r hr h1 h2).trans (h6k r hr)
  rcases r1CallRead_exec hw hbits_fit (hm7' ▸ hbitsAt) (one_le_bitWidth b) hwB_lt
      hfrT_r.1 h7sB h7sP h7sL with ⟨x8, hx8, h8out, h8sB, _, h8sL, h8k, h8m⟩
  rw [hfrT_r.2] at h8out
  have hm8' : x8.mem = x2.mem := h8m.trans hm7'
  set rBefore := D.frRank[(blk0 * A + c) * (b + 1) + off]'hrB_lt
  set rTotal := D.frRank[(blk0 * A + c) * (b + 1) + b]'hrT_lt
  set inBlk0 := rTotal - rBefore
  have hrT_le_b : rTotal ≤ b := by
    have h1 : rTotal = ((unpackBaseA A b blk0).take b).count c :=
      (r1_frRank_getElem A S hblk0_lt hc le_rfl).2
    rw [h1]; exact List.count_le_length.trans (List.length_take_le _ _)
  have h8p1 : x8.regs R1Reg.rPtr1 = rBefore := (h8k _ (by decide)).trans h7p1
  rcases r1SelShortInBlk0_exec hbound (le_trans hrT_le_b hb_le_b) h8out h8p1 with
    ⟨x9, h8sub, h9p2, h9k, h9m⟩
  have hm9' : x9.mem = x2.mem := h9m.trans hm8'
  have h95' : ∀ r : Fin 26, r.val < 16 ∧ r ≠ R1Reg.rPtr1 ∧ r ≠ R1Reg.rPtr2 ∧ r ≠ R1Reg.rTmp →
      x9.regs r = x5.regs r := fun r ⟨hr, h1, h2, h3⟩ ↦
    (h9k r h2).trans ((h8k r hr).trans (h7k' r hr h1 h3))
  have h9b := (h95' R1Reg.base (by decide)).trans h5b
  have h9a1 := (h95' R1Reg.arg1 (by decide)).trans h5a1
  have h9a2 := (h95' R1Reg.arg2 (by decide)).trans h5a2
  have h9A := (h95' R1Reg.rA (by decide)).trans h5A
  have h9B := (h95' R1Reg.rB (by decide)).trans h5B
  have h9Q := (h95' R1Reg.rQ (by decide)).trans h5Q
  have h9p1 := (h9k R1Reg.rPtr1 (by decide)).trans h8p1
  have h9rem := (h95' R1Reg.rRem (by decide)).trans h5rem
  have h9t2 := (h95' R1Reg.rTmp2 (by decide)).trans h5t2
  have h9W := (h95' R1Reg.rW (by decide)).trans h5W
  have h9sB := (h9k R1Reg.sBase (by decide)).trans h8sB
  have h9sL := (h9k R1Reg.sLen (by decide)).trans h8sL
  have hget0 : D.rawBlocks.getD q 0 = blk0 := by simp [List.getD_eq_getElem?_getD, hq_raw, blk0]
  have hget1 : D.rawBlocks.getD (q + 1) 0 = blk1 := by
    simp [List.getD_eq_getElem?_getD, hq1_raw, blk1]
  have hgetB : D.frRank.getD ((blk0 * A + c) * (b + 1) + off) 0 = rBefore := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrB_lt]; rfl
  have hgetT : D.frRank.getD ((blk0 * A + c) * (b + 1) + b) 0 = rTotal := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrT_lt]; rfl
  dsimp only at hlook; rw [hget0, hgetB, hgetT] at hlook
  have hsel_le : strSelect S c k ≤ N := le_of_lt (strSelect_lt hk)
  have hsel_bound : strSelect S c k ≤ bound := by clear * - hsel_le hN_le_bits; omega
  by_cases hlt0 : rem < inBlk0
  · have harg_lt : rBefore + rem < b := by clear * - hlt0 hrT_le_b; omega
    obtain ⟨hfs0_lt, _⟩ := r1_frSelect_getElem A S hblk0_lt hc harg_lt
    have hfs0_r := hread_frS ((blk0 * A + c) * b + (rBefore + rem)) hfs0_lt
    have hlt0' : rem < rTotal - rBefore := hlt0
    simp only [eq_true hlt0', ↓reduceIte] at hlook
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfs0_lt] at hlook
    have hlook' : q * b + D.frSelect[(blk0 * A + c) * b + (rBefore + rem)]'hfs0_lt =
        strSelect S c k := hlook
    have hfs0_le : r1OffFrS A S + ((blk0 * A + c) * b + (rBefore + rem)) * bitWidth b ≤ bound := by
      have h : r1OffFrS A S + ((blk0 * A + c) * b + (rBefore + rem)) * bitWidth b + bitWidth b ≤
          D.bits.length := hfs0_r.1
      clear * - h; omega
    rcases r1SelShort0Prep_exec hbound haddr28 (one_le_bitWidth b) hfs0_le
        h9b h9t2 h9B h9p1 h9rem h9W (hm9' ▸ hm19) with
      ⟨x10, hx10, h10b, h10a1, h10a2, h10Q, h10B, h10sB, h10sL, h10sP, h10m⟩
    rw [h9a1] at h10a1; rw [h9a2] at h10a2; rw [h9Q] at h10Q; rw [h9sB] at h10sB; rw [h9sL] at h10sL
    rcases r1CallRead_exec hw hbits_fit (h10m ▸ hm9' ▸ hbitsAt) (one_le_bitWidth b) hwB_lt
        hfs0_r.1 h10sB h10sP h10sL with ⟨x11, hx11, h11out, _, _, _, h11k, h11m⟩
    rw [hfs0_r.2] at h11out
    rcases r1SelShortFin_exec hbound (hlook'.symm ▸ hsel_bound) ((h11k _ (by decide)).trans h10Q)
        ((h11k _ (by decide)).trans h10B) h11out with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [(h11k _ (by decide)).trans h10b] at hyb; rw [(h11k _ (by decide)).trans h10a1] at hya1
    rw [(h11k _ (by decide)).trans h10a2] at hya2
    have hbr0 : ExecWithin w (.branch (.lt R1Reg.rRem R1Reg.rPtr2)
        r1SelShort0Code r1SelShort1Code) x9 y 30 :=
      ((hx10.seq (hx11.seq hy)).branch_pos (cond := .lt R1Reg.rRem R1Reg.rPtr2)
        (by change x9.regs R1Reg.rRem < x9.regs R1Reg.rPtr2; rw [h9rem, h9p2]; exact hlt0)).mono
        (by decide)
    unfold r1SelShortMiniCode
    exact ⟨y, (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (h8sub.seq hbr0))))))).mono
        (by decide), hyo.trans hlook', hyb, hya1, hya2, hym.trans (h11m.trans (h10m.trans hm9'))⟩
  · have hlt0' : ¬ rem < rTotal - rBefore := hlt0
    simp only [eq_false hlt0', ↓reduceIte] at hlook; rw [hget1] at hlook
    have harg_lt : rem - inBlk0 < b := by
      clear * - hA hS hc hk hkgm hrem_lt hlm_f hstartM_eq hstartM_lt hq_raw hblk0_lt hoff_lt hlt0
        hrB_lt hrT_lt
      have hspan_lt : r1MiniSpan S c g m < b := by
        rw [r1IsLongMini_eq] at hlm_f; exact Nat.lt_of_not_ge (of_decide_eq_false hlm_f)
      have hpos_lt_b : strSelect S c k < startM + b := by
        have hk0 : g * S1 + m * S2 < S.count c := by omega
        have hle := strSelect_mono (S := S) (c := c)
          (by omega : k ≤ min (S.count c - 1) (g * S1 + m * S2 + S2 - 1)) (by omega)
        have hsp : r1MiniSpan S c g m =
            strSelect S c (min (S.count c - 1) (g * S1 + m * S2 + S2 - 1)) - startM := by
          rw [hstartM_eq, r1MiniSpan_eq]; dsimp only [S1, S2, N]
          have hk0' : g * r1SelS1 S.length + m * r1SelS2 S.length < S.count c := hk0
          simp only [eq_true hk0', ↓reduceIte]
        omega
      have hdiv : q * b + off = startM := by dsimp only [q, off]; rw [Nat.mul_comm, Nat.div_add_mod]
      have hq1b_eq : (q + 1) * b = q * b + b := by ring
      have h1 := (r1_rawBlock_unpack (by omega) hS (by
        rw [(buildR1Data_spec A S).2.2.1] at hq_raw; simpa using hq_raw)).2
      have htake : ∀ t ≤ b, q * b + t ≤ N →
          (unpackBaseA A b blk0).take t = (S.drop (q * b)).take t := by
        intro t ht hleN
        have hqb_le : q * b ≤ S.length := by change q * b ≤ N; omega
        rw [show unpackBaseA A b blk0 = _ from h1, List.take_take, Nat.min_eq_left ht,
          List.drop_append_of_le_length hqb_le,
          List.take_append_of_le_length (by
            simp only [List.length_drop]; change t ≤ N - q * b; omega)]
      have hrB_eq : rBefore = (g * S1 + m * S2) - strRank S c (q * b) := by
        have hb1 : rBefore = ((unpackBaseA A b blk0).take off).count c :=
          (r1_frRank_getElem A S hblk0_lt hc (le_of_lt hoff_lt)).2
        rw [hb1, htake off (le_of_lt hoff_lt) (by omega)]
        have ha := strRank_add_take_drop S c (q * b) off
        rw [hdiv, hstartM_eq, strRank_strSelect (by omega)] at ha; omega
      have hqb_le : strRank S c (q * b) ≤ g * S1 + m * S2 := by
        rw [← strRank_strSelect (by omega : g * S1 + m * S2 < S.count c), ← hstartM_eq]
        exact strRank_mono S c (by omega)
      have hq1b_le_pos : (q + 1) * b ≤ strSelect S c k := by
        by_contra hlt_pos
        have hpos_lt : strSelect S c k < (q + 1) * b := by omega
        have hrT_ge : strRank S c (strSelect S c k + 1) - strRank S c (q * b) ≤ rTotal := by
          have ht1 : rTotal = ((unpackBaseA A b blk0).take b).count c :=
            (r1_frRank_getElem A S hblk0_lt hc le_rfl).2
          set p0 := strSelect S c k - q * b
          have hpos_ge : startM ≤ strSelect S c k := by
            rw [hstartM_eq]; exact strSelect_mono (by omega) hk
          have hle_cnt : ((unpackBaseA A b blk0).take (p0 + 1)).count c ≤ rTotal := by
            rw [ht1]
            conv_rhs => rw [List.take_of_length_le (by rw [unpackBaseA_length]),
              ← List.take_append_drop (p0 + 1) (unpackBaseA A b blk0), List.count_append]
            omega
          rw [htake (p0 + 1) (by omega) (by have := strSelect_lt hk; omega)] at hle_cnt
          have ha := strRank_add_take_drop S c (q * b) (p0 + 1)
          have hsum : q * b + (p0 + 1) = strSelect S c k + 1 := by omega
          rw [hsum] at ha; omega
        have hstep1 : strRank S c (strSelect S c k + 1) = k + 1 := by
          rw [strRank_add_take_drop, strRank_strSelect hk]
          have hdrop : (S.drop (strSelect S c k)).take 1 =
              [S[strSelect S c k]'(strSelect_lt hk)] := by
            rw [List.drop_eq_getElem_cons (strSelect_lt hk)]; rfl
          rw [hdrop, strSelect_getElem hk]; simp
        omega
      have hrT_eq : rTotal = strRank S c ((q + 1) * b) - strRank S c (q * b) := by
        have ht1 : rTotal = ((unpackBaseA A b blk0).take b).count c :=
          (r1_frRank_getElem A S hblk0_lt hc le_rfl).2
        rw [ht1, htake b le_rfl (by have := strSelect_lt hk; omega)]
        have ha := strRank_add_take_drop S c (q * b) b; rw [← hq1b_eq] at ha; omega
      have hk0_le_q1 : g * S1 + m * S2 ≤ strRank S c ((q + 1) * b) := by
        rw [← strRank_strSelect (by omega : g * S1 + m * S2 < S.count c), ← hstartM_eq]
        exact strRank_mono S c (by omega)
      have hdiff : strRank S c (strSelect S c k) - strRank S c ((q + 1) * b) ≤
          strSelect S c k - (q + 1) * b := by
        have ha := strRank_add_take_drop S c ((q + 1) * b) (strSelect S c k - (q + 1) * b)
        rw [Nat.add_sub_cancel' hq1b_le_pos] at ha
        have hc1 := List.count_le_length (a := c)
          (l := (S.drop ((q + 1) * b)).take (strSelect S c k - (q + 1) * b))
        have hc2 := List.length_take_le (strSelect S c k - (q + 1) * b) (S.drop ((q + 1) * b))
        omega
      rw [strRank_strSelect hk] at hdiff; omega
    obtain ⟨hfs1_lt, _⟩ := r1_frSelect_getElem A S hblk1_lt hc harg_lt
    have hfs1_r := hread_frS ((blk1 * A + c) * b + (rem - inBlk0)) hfs1_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfs1_lt] at hlook
    have hlook' : (q + 1) * b + D.frSelect[(blk1 * A + c) * b + (rem - inBlk0)]'hfs1_lt =
        strSelect S c k := hlook
    have hraw1_le : (q + 1) * r1BlockWidth A N ≤ bound := by
      have h : (q + 1) * r1BlockWidth A N + r1BlockWidth A N ≤ D.bits.length := hraw1_r.1
      clear * - h; omega
    have hfs1_le : r1OffFrS A S + ((blk1 * A + c) * b + (rem - inBlk0)) * bitWidth b ≤ bound := by
      have h : r1OffFrS A S + ((blk1 * A + c) * b + (rem - inBlk0)) * bitWidth b + bitWidth b ≤
          D.bits.length := hfs1_r.1
      clear * - h; omega
    have hrem_b : rem ≤ bound := by clear * - hkgm hk_le_bits; omega
    rcases r1SelShort1PrepA_exec hbound haddr28 hwBlk_pos hraw1_le
        h9b h9Q (hm9' ▸ hm9) with
      ⟨x10, hx10, h10b, h10a1, h10a2, h10A, h10B, h10Q, h10p2, h10rem, h10W, h10sB, h10sL,
        h10sP, h10m⟩
    rw [h9a1] at h10a1; rw [h9a2] at h10a2; rw [h9A] at h10A; rw [h9B] at h10B
    rw [h9p2] at h10p2; rw [h9rem] at h10rem; rw [h9W] at h10W; rw [h9sB] at h10sB
    have hm10' : x10.mem = x2.mem := h10m.trans hm9'
    rcases r1CallRead_exec hw hbits_fit (hm10' ▸ hbitsAt) hwBlk_pos hwBlk_lt
        hraw1_r.1 h10sB h10sP h10sL with ⟨x11, hx11, h11out, h11sB, _, _, h11k, h11m⟩
    rw [hraw1_r.2] at h11out
    have hm11' : x11.mem = x2.mem := h11m.trans hm10'
    rcases r1SelShort1PrepB_exec hbound haddr28 hb_pos (one_le_bitWidth b) hrem_b hfs1_le
        ((h11k _ (by decide)).trans h10b) ((h11k _ (by decide)).trans h10a1)
        ((h11k _ (by decide)).trans h10A) ((h11k _ (by decide)).trans h10B)
        h11out ((h11k _ (by decide)).trans h10rem) ((h11k _ (by decide)).trans h10p2)
        ((h11k _ (by decide)).trans h10W) (hm11' ▸ hm19) with
      ⟨x12, hx12, h12b, h12a1, h12a2, h12Q, h12B, h12sB, h12sL, h12sP, h12m⟩
    rw [(h11k _ (by decide)).trans h10a2] at h12a2; rw [(h11k _ (by decide)).trans h10Q] at h12Q
    rw [h11sB] at h12sB
    have hm12' : x12.mem = x2.mem := h12m.trans hm11'
    rcases r1CallRead_exec hw hbits_fit (hm12' ▸ hbitsAt) (one_le_bitWidth b) hwB_lt
        hfs1_r.1 h12sB h12sP h12sL with ⟨x13, hx13, h13out, _, _, _, h13k, h13m⟩
    rw [hfs1_r.2] at h13out
    rcases r1SelShortFin_exec hbound (hlook'.symm ▸ hsel_bound) ((h13k _ (by decide)).trans h12Q)
        ((h13k _ (by decide)).trans h12B) h13out with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [(h13k _ (by decide)).trans h12b] at hyb; rw [(h13k _ (by decide)).trans h12a1] at hya1
    rw [(h13k _ (by decide)).trans h12a2] at hya2
    have hbr1 : ExecWithin w (.branch (.lt R1Reg.rRem R1Reg.rPtr2)
        r1SelShort0Code r1SelShort1Code) x9 y 57 :=
      ((hx10.seq (hx11.seq (hx12.seq (hx13.seq hy)))).branch_neg
        (cond := .lt R1Reg.rRem R1Reg.rPtr2)
        (by change ¬ x9.regs R1Reg.rRem < x9.regs R1Reg.rPtr2; rw [h9rem, h9p2]; exact hlt0)).mono
        (by decide)
    unfold r1SelShortMiniCode
    exact ⟨y, (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq (h8sub.seq hbr1))))))).mono
        (by decide), hyo.trans hlook', hyb, hya1, hya2, hym.trans (h13m.trans hm12')⟩

/-- **`r1SelectCode` correctness**: returns `strSelect S c k` in at most `380` Word-RAM
instructions without modifying memory or input registers `base`, `arg1`, `arg2`. -/
theorem r1SelectCode_exec {w addr A c k : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwBlk_lt : r1BlockWidth A S.length < w) (hwB_lt : bitWidth (r1BlockSize A S.length) < w)
    (hwN_lt : bitWidth S.length < w) (hwPtr_lt : r1PtrWidth A S.length < w)
    (hwT1_lt : bitWidth (r1SelT1 S.length) < w)
    (hc : c < A) (hk : k < S.count c)
    (hlayout : R1At addr w A S x.mem)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (harg2 : x.regs R1Reg.arg2 = k) :
    ∃ y, ExecWithin w r1SelectCode x y 380 ∧
      y.regs R1Reg.out = strSelect S c k ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = k ∧
      y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length
  set L := r1L N; set S1 := r1SelS1 N; set S2 := r1SelS2 N
  set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have ⟨hL_pos, _, _, _, _, hS2_pos, hS1_pos, _⟩ := r1Params_pos A N
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm12, _, _, _, _, _, _, _, _, _, _, _,
    hm24, _, hm26, _, hbitsAt⟩ := hlayout
  obtain ⟨_, _, _, _, _, _, _, _, hread_ls, _, hread_lm⟩ := r1_read_arrays hA hS
  have hN_le_bits : N ≤ D.bits.length := r1_length_le_bits hA
  have hcb_lt : c < D.cSuperBase.length := by
    rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.1]; simpa using hc
  have hcBase_eq : D.cSuperBase[c]'hcb_lt = r1CSuperBase S c := by
    have hspec := (buildR1Data_spec A S).2.2.2.2.2.2.2.2.1
    have h1 : D.cSuperBase[c]'hcb_lt =
        ((List.range A).map (r1CSuperBase S))[c]'(by rw [← hspec]; exact hcb_lt) := by
      congr 1
    rw [h1, List.getElem_map, List.getElem_range]
  set g := k / S1; set rem1 := k % S1
  have hg_lt : g < r1NumSelSuper S c := by
    simp only [r1NumSelSuper_eq, show S.count c ≠ 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ S.count c - 1))
  have hkg : g * S1 + rem1 = k := by dsimp only [g, rem1]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hrem1_lt : rem1 < S1 := Nat.mod_lt k (by omega)
  set sIdx := D.cSuperBase[c]'hcb_lt + g
  have hsd_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
      (fun g' ↦ r1SuperDirEntry A S c' g')).length = 4 * r1NumSelSuper S c' := by
    intro c'; rw [List.length_flatMap]
    have h4 : ∀ g', (r1SuperDirEntry A S c' g').length = 4 := by
      intro g'; rw [r1SuperDirEntry_eq]; dsimp only; split_ifs <;> rfl
    simp only [h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
  have hsd_bound : ∀ j < 4, 4 * sIdx + j < D.superDir.length := by
    intro j hj
    rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.1, List.length_flatMap]
    simp only [hsd_len_c]
    have hsplit : List.range A = List.range (c + 1) ++ (List.range (A - (c + 1))).map
        ((c + 1) + ·) := by
      rw [← List.range_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit, List.map_append, List.sum_append, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    have hfac : ∀ l : List ℕ, (l.map fun c' ↦ 4 * r1NumSelSuper S c').sum =
        4 * (l.map fun c' ↦ r1NumSelSuper S c').sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    rw [hfac]; dsimp only [sIdx]; rw [hcBase_eq, r1CSuperBase_eq]; omega
  have hsd0 := hsd_bound 0 (by omega); simp only [Nat.add_zero] at hsd0
  have hsd1 := hsd_bound 1 (by omega); have hsd2 := hsd_bound 2 (by omega)
  have hsd3 := hsd_bound 3 (by omega)
  have hlook := r1_select_lookup_eq (by omega) hS hc hk; dsimp only at hlook
  have hget_cb : D.cSuperBase.getD c 0 = D.cSuperBase[c]'hcb_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcb_lt]; rfl
  have hget_sd : ∀ idx (h : idx < D.superDir.length), D.superDir.getD idx 0 = D.superDir[idx]'h :=
    fun idx h ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [hget_cb] at hlook
  change (if D.superDir.getD (4 * sIdx + 1) 0 = 1 then
      D.longSuperArr.getD (D.superDir.getD (4 * sIdx + 2) 0 + rem1) 0
    else _) = strSelect S c k at hlook
  rw [hget_sd (4 * sIdx) hsd0, hget_sd (4 * sIdx + 1) hsd1, hget_sd (4 * sIdx + 2) hsd2,
    hget_sd (4 * sIdx + 3) hsd3] at hlook
  have hk_le_bits : k ≤ D.bits.length :=
    (le_of_lt hk).trans ((List.count_le_length).trans hN_le_bits)
  unfold r1SelectCode
  rcases r1SelSuperA_exec hA hS hw hbits_fit hwPtr_lt hk_le_bits hlayout hbase harg1 harg2 hcb_lt
      hsd0 hsd1 hsd2 with
    ⟨x0, hx0, h0b, h0a1, h0a2, h0off, h0blk, h0fl, h0W, h0sB, h0sL, h0sP, h0m⟩
  rcases r1SelSuperB_exec hA hS hw hbits_fit hwPtr_lt (h0m ▸ hbitsAt) hsd2 hsd3
      h0W h0sB h0sL h0sP with ⟨x1, hx1B, h1p1, h1p2, h1t, h1sB, h1k, h1mB⟩
  have hx1 : ExecWithin w (r1SelSuperA.seq r1SelSuperB) x x1 125 := (hx0.seq hx1B).mono (by decide)
  have h10 : ∀ r : Fin 26, r.val < 16 ∧ r ≠ R1Reg.rPtr1 ∧ r ≠ R1Reg.rPtr2 ∧ r ≠ R1Reg.rTmp →
      x1.regs r = x0.regs r := fun r ⟨hr, h1, h2, h3⟩ ↦ h1k r hr h1 h2 h3
  have h1b := (h10 _ (by decide)).trans h0b; have h1a1 := (h10 _ (by decide)).trans h0a1
  have h1a2 := (h10 _ (by decide)).trans h0a2; have h1off := (h10 _ (by decide)).trans h0off
  have h1blk := (h10 _ (by decide)).trans h0blk; have h1fl := (h10 _ (by decide)).trans h0fl
  have h1m : x1.mem = x.mem := h1mB.trans h0m
  have hsd_val : ∀ j (hj : j < 4) (h : 4 * sIdx + j < D.superDir.length),
      D.superDir[4 * sIdx + j]'h = (r1SuperDirEntry A S c g).getD j 0 := by
    intro j hj h
    have h1 : ((List.range c).map fun c' ↦ ((List.range (r1NumSelSuper S c')).flatMap
        (fun g' ↦ r1SuperDirEntry A S c' g')).length).sum = 4 * r1CSuperBase S c := by
      simp only [hsd_len_c, r1CSuperBase_eq]; clear * -
      induction (List.range c) with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    have h4 : ∀ j', (r1SuperDirEntry A S c j').length = 4 := by
      intro j'; rw [r1SuperDirEntry_eq]; dsimp only; split_ifs <;> rfl
    have h2 : ((List.range g).map fun j' ↦ (r1SuperDirEntry A S c j').length).sum = 4 * g := by
      simp only [h4, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
    have hj' : j < (r1SuperDirEntry A S c g).length := by rw [h4]; exact hj
    have hin1 := getElem_flatMap_range (fun g' ↦ r1SuperDirEntry A S c g') hg_lt hj'
    have hin1_lt : 4 * g + j < ((List.range (r1NumSelSuper S c)).flatMap
        (fun g' ↦ r1SuperDirEntry A S c g')).length := by simpa [h2] using hin1.1
    have hin2 := getElem_flatMap_range
      (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap (fun g' ↦ r1SuperDirEntry A S c' g'))
      hc hin1_lt
    have hidx : 4 * sIdx + j = 4 * r1CSuperBase S c + (4 * g + j) := by
      dsimp only [sIdx]; rw [hcBase_eq]; ring
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    have heq2 := hin2.2; simp only [h1] at heq2
    have heq1 := hin1.2; simp only [h2] at heq1
    have hsd_eq := (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.1
    have hge : D.superDir[4 * sIdx + j]'h =
        ((List.range A).flatMap fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperDirEntry A S c' g'))[4 * r1CSuperBase S c + (4 * g + j)]'(by
            rw [← hsd_eq, ← hidx]; exact h) := by
      congr 1
    rw [hge, heq2, heq1]; rfl
  by_cases hfg : D.superDir[4 * sIdx + 1]'hsd1 = 1
  · -- Long superblock branch
    have hlong : r1IsLongSuper S c g = true := by
      have hv := hsd_val 1 (by omega) hsd1
      rw [hv, r1SuperDirEntry_eq] at hfg; dsimp only at hfg
      cases h : r1IsLongSuper S c g <;> simp [h] at hfg ⊢
    have hp1_eq : D.superDir[4 * sIdx + 2]'hsd2 = r1GlobalLongSuperOff S c g := by
      rw [hsd_val 2 (by omega) hsd2]; simp [r1SuperDirEntry_eq, hlong]
    have hls_lt : D.superDir[4 * sIdx + 2]'hsd2 + rem1 < D.longSuperArr.length := by
      rw [hp1_eq, (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.1]
      have hrem1_in : rem1 < (r1LongSuperChunk S c g).length := by
        simp only [r1LongSuperChunk_eq, List.length_map, List.length_range, r1LongSuperLen_eq,
          hlong, ↓reduceIte]
        change rem1 < min (S.count c - g * S1) S1; omega
      have hin1 := getElem_flatMap_range (fun g' ↦ r1LongSuperChunk S c g') hg_lt hrem1_in
      have hin2 := getElem_flatMap_range
        (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap (fun g' ↦ r1LongSuperChunk S c' g'))
        hc hin1.1
      have hlen_g : ∀ c' g', (r1LongSuperChunk S c' g').length = r1LongSuperLen S c' g' :=
        fun _ _ ↦ by simp [r1LongSuperChunk_eq]
      have hlen_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1LongSuperChunk S c' g')).length = r1SymLongSuperLen S c' := by
        intro c'; simp [List.length_flatMap, hlen_g, r1SymLongSuperLen_eq]
      simpa [r1GlobalLongSuperOff_eq, hlen_g, hlen_c, Nat.add_assoc] using hin2.1
    have hls_r := hread_ls (D.superDir[4 * sIdx + 2]'hsd2 + rem1) hls_lt
    have hls_le : r1OffLS A S + (D.superDir[4 * sIdx + 2]'hsd2 + rem1) * bitWidth N ≤ bound := by
      have h : r1OffLS A S + (D.superDir[4 * sIdx + 2]'hsd2 + rem1) * bitWidth N + bitWidth N ≤
          D.bits.length := hls_r.1
      omega
    rcases r1SelLongSuperPrep_exec hbound (by omega) (one_le_bitWidth N) hls_le
        h1b h1p1 h1off (h1m ▸ hm12) (h1m ▸ hm24) with
      ⟨x2, hx2, h2b, h2a1, h2a2, h2sB, h2sL, h2sP, h2m⟩
    rw [h1a1] at h2a1; rw [h1a2] at h2a2; rw [h1sB] at h2sB
    rcases r1CallRead_exec hw hbits_fit (h2m ▸ h1m ▸ hbitsAt) (one_le_bitWidth N) hwN_lt
        hls_r.1 h2sB h2sP h2sL with ⟨x3, hx3, h3out, _, _, _, h3k, h3m⟩
    rw [hls_r.2] at h3out
    rcases r1CopyOut_exec h3out with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [(h3k _ (by decide)).trans h2b] at hyb; rw [(h3k _ (by decide)).trans h2a1] at hya1
    rw [(h3k _ (by decide)).trans h2a2] at hya2
    have hlong_exec : ExecWithin w r1SelLongSuperCode x1 y 28 :=
      (hx2.seq (hx3.seq hy)).mono (by decide)
    have hbr : ExecWithin w
        (.branch (.eq R1Reg.rFlag R1Reg.rTmp) r1SelLongSuperCode r1SelShortSuperCode) x1 y 30 :=
      (hlong_exec.branch_pos (cond := .eq R1Reg.rFlag R1Reg.rTmp)
        (by change x1.regs R1Reg.rFlag = x1.regs R1Reg.rTmp; rw [h1fl, h1t]; exact hfg)).mono
        (by decide)
    refine ⟨y, (hx1.seq hbr).mono (by decide), ?_, hyb, hya1, hya2,
      hym.trans (h3m.trans (h2m.trans h1m))⟩
    rw [hyo]
    simp only [eq_true hfg, ↓reduceIte] at hlook
    rw [← hlook, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hls_lt]; rfl
  · -- Short superblock branch
    have hshort : r1IsLongSuper S c g = false := by
      have hv := hsd_val 1 (by omega) hsd1
      rw [hv, r1SuperDirEntry_eq] at hfg; dsimp only at hfg
      cases h : r1IsLongSuper S c g <;> simp [h] at hfg ⊢
    have hstartG_eq : D.superDir[4 * sIdx]'hsd0 = strSelect S c (g * S1) := by
      have hv := hsd_val 0 (by omega) (by simpa using hsd0)
      simp only [Nat.add_zero] at hv
      rw [hv]; simp [r1SuperDirEntry_eq, hshort, S1]; rfl
    have hp1_eq : D.superDir[4 * sIdx + 2]'hsd2 = r1GlobalShortSuperIdx S c g := by
      rw [hsd_val 2 (by omega) hsd2]; simp [r1SuperDirEntry_eq, hshort]
    have hp2_eq : D.superDir[4 * sIdx + 3]'hsd3 = r1GlobalLongMiniOff A S c g := by
      rw [hsd_val 3 (by omega) hsd3]; simp [r1SuperDirEntry_eq, hshort]
    simp only [eq_false hfg, ↓reduceIte] at hlook
    set vStartG := D.superDir[4 * sIdx]'hsd0
    set vPtr1G := D.superDir[4 * sIdx + 2]'hsd2
    set vPtr2G := D.superDir[4 * sIdx + 3]'hsd3
    set m := rem1 / S2; set rem := rem1 % S2
    have hmr : m * S2 + rem = rem1 := by dsimp only [m, rem]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hrem_lt : rem < S2 := Nat.mod_lt rem1 (by omega)
    have hm_lt : m < L := by
      apply Nat.div_lt_of_lt_mul; simpa [S1, r1SelS1_eq, Nat.mul_comm] using hrem1_lt
    set mIdx := vPtr1G * L + m
    have hmd_len_g : ∀ c' g', (r1SuperMiniDirChunk A S c' g').length =
        if r1IsLongSuper S c' g' then 0 else 3 * L := by
      intro c' g'; rw [r1SuperMiniDirChunk_eq]; dsimp only; split_ifs
      · rfl
      · rw [List.length_flatMap]
        have h3 : ∀ m', (let k0 := g' * r1SelS1 S.length + m' * r1SelS2 S.length
            let relStart := if k0 < S.count c' then
              strSelect S c' k0 - strSelect S c' (g' * r1SelS1 S.length) else 0
            if r1IsLongMini A S c' g' m' = true then
              [relStart, 1, r1LocalLongMiniOff A S c' g' m']
            else [relStart, 0, 0]).length = 3 := by intro m'; dsimp only; split_ifs <;> rfl
        simp only [h3, List.map_const', sum_replicate_nat, List.length_range]
        dsimp only [L, N]; ring
    have hsum_short : ∀ c' (l : List ℕ),
        (l.map fun g' ↦ if r1IsLongSuper S c' g' = true then 0 else 3 * L).sum =
          3 * (l.countP (fun g' ↦ !r1IsLongSuper S c' g') * L) := by
      intro c' l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases r1IsLongSuper S c' a
        · simp; ring
        · simp
    have hmd_len_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
        (fun g' ↦ r1SuperMiniDirChunk A S c' g')).length = 3 * (r1SymShortSuperCount S c' * L) := by
      intro c'; rw [List.length_flatMap]; simp only [hmd_len_g]
      exact hsum_short c' (List.range (r1NumSelSuper S c'))
    let mdEntry : ℕ → List ℕ := fun m' ↦
      let k0 := g * S1 + m' * S2
      let relStart := if k0 < S.count c then strSelect S c k0 - strSelect S c (g * S1) else 0
      if r1IsLongMini A S c g m' then [relStart, 1, r1LocalLongMiniOff A S c g m']
      else [relStart, 0, 0]
    have hmd_chunk_eq : r1SuperMiniDirChunk A S c g = (List.range L).flatMap mdEntry := by
      rw [r1SuperMiniDirChunk_eq]; dsimp only [mdEntry, L, S1, S2, N]
      simp only [hshort, Bool.false_eq_true, ↓reduceIte]
    have hmd_info : ∀ j (hj : j < 3),
        ∃ h : 3 * mIdx + j < D.miniDir.length,
          D.miniDir[3 * mIdx + j]'h = (mdEntry m).getD j 0 := by
      intro j hj
      have hj' : j < (mdEntry m).length := by dsimp only [mdEntry]; split_ifs <;> simpa using hj
      have h3 : ∀ m', (mdEntry m').length = 3 := fun m' ↦ by dsimp only [mdEntry]; split_ifs <;> rfl
      have hoff0 : ((List.range m).map fun m' ↦ (mdEntry m').length).sum = 3 * m := by
        simp only [h3, List.map_const', sum_replicate_nat, List.length_range, Nat.mul_comm]
      have hin0 := getElem_flatMap_range mdEntry hm_lt hj'
      have hin0_lt : 3 * m + j < (r1SuperMiniDirChunk A S c g).length := by
        rw [hmd_chunk_eq]; simpa [hoff0] using hin0.1
      have hoff1 : ((List.range g).map fun j' ↦ (r1SuperMiniDirChunk A S c j').length).sum =
          3 * ((List.range g).countP (fun j' ↦ !r1IsLongSuper S c j') * L) := by
        simp only [hmd_len_g]; exact hsum_short c (List.range g)
      have hin1 := getElem_flatMap_range (fun g' ↦ r1SuperMiniDirChunk A S c g') hg_lt hin0_lt
      have hoff2 : ((List.range c).map fun c' ↦ ((List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperMiniDirChunk A S c' g')).length).sum =
          3 * (((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum * L) := by
        simp only [hmd_len_c]; clear * -
        induction (List.range c) with
        | nil => simp
        | cons a as ih => simp [ih]; ring
      have hin2 := getElem_flatMap_range
        (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
          (fun g' ↦ r1SuperMiniDirChunk A S c' g')) hc hin1.1
      have hidx : 3 * mIdx + j =
          3 * (((List.range c).map fun c' ↦ r1SymShortSuperCount S c').sum * L) +
          (3 * ((List.range g).countP (fun j' ↦ !r1IsLongSuper S c j') * L) + (3 * m + j)) := by
        dsimp only [mIdx]; rw [hp1_eq, r1GlobalShortSuperIdx_eq]; ring
      have hmd_eq := (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.1
      have hlt : 3 * mIdx + j < D.miniDir.length := by
        rw [hmd_eq, hidx]
        have h2' := hin2.1
        rw [hoff2, hoff1] at h2'
        exact h2'
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      have heq0 := hin0.2; simp only [hoff0] at heq0
      have heq1 := hin1.2; simp only [hoff1] at heq1
      have heq2 := hin2.2; simp only [hoff2, hoff1] at heq2
      have hsub : (r1SuperMiniDirChunk A S c g)[3 * m + j]'hin0_lt = (mdEntry m)[j]'hj' := by
        simpa [hmd_chunk_eq] using heq0
      have hge : D.miniDir[3 * mIdx + j]'hlt =
          ((List.range A).flatMap fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
            (fun g' ↦ r1SuperMiniDirChunk A S c' g'))[3 * (((List.range c).map fun c' ↦
              r1SymShortSuperCount S c').sum * L) +
            (3 * ((List.range g).countP (fun j' ↦ !r1IsLongSuper S c j') * L) + (3 * m + j))]'(by
              rw [← hmd_eq, ← hidx]; exact hlt) := by
        congr 1
      rw [hge, heq2, heq1, hsub]; rfl
    obtain ⟨hmd0, hmd0_eq⟩ := hmd_info 0 (by omega); simp only [Nat.add_zero] at hmd0 hmd0_eq
    obtain ⟨hmd1, hmd1_eq⟩ := hmd_info 1 (by omega)
    obtain ⟨hmd2, hmd2_eq⟩ := hmd_info 2 (by omega)
    have hget_md : ∀ idx (h : idx < D.miniDir.length), D.miniDir.getD idx 0 = D.miniDir[idx]'h := by
      intro idx h; simp [List.getD_eq_getElem?_getD, h]
    rw [hget_md (3 * mIdx) hmd0, hget_md (3 * mIdx + 1) hmd1, hget_md (3 * mIdx + 2) hmd2] at hlook
    have hrem1_le_bits : rem1 ≤ D.bits.length := (Nat.mod_le k S1).trans hk_le_bits
    rcases r1SelMiniDir_exec hA hS hw hbits_fit hwT1_lt hrem1_le_bits (h1m ▸ hlayout)
        h1b h1off h1blk h1p1 h1p2 h1sB hmd0 hmd1 hmd2 with
      ⟨x2, hx2, h2b, h2a1, h2a2, h2blk, h2p2, h2rem, h2off, h2fl, h2p1, h2t, h2W, h2sB, h2sL, h2m⟩
    rw [h1a1] at h2a1; rw [h1a2] at h2a2
    have hm2' : x2.mem = x.mem := h2m.trans h1m
    by_cases hfm : D.miniDir[3 * mIdx + 1]'hmd1 = 1
    · -- Long mini-block branch
      have hlm : r1IsLongMini A S c g m = true := by
        rw [hmd1_eq] at hfm; dsimp only [mdEntry] at hfm
        cases h : r1IsLongMini A S c g m <;> simp [h] at hfm ⊢
      have hpM_eq : D.miniDir[3 * mIdx + 2]'hmd2 = r1LocalLongMiniOff A S c g m := by
        rw [hmd2_eq]; simp [mdEntry, hlm]
      have hlm_lt : vPtr2G + D.miniDir[3 * mIdx + 2]'hmd2 + rem < D.longMiniArr.length := by
        rw [show vPtr2G = r1GlobalLongMiniOff A S c g from hp2_eq, hpM_eq,
          (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.1]
        let lmE : ℕ → List ℕ := fun m' ↦
          (List.range (r1LongMiniLen A S c g m')).map fun r ↦
            strSelect S c (g * S1 + m' * S2 + r) - strSelect S c (g * S1)
        have hrem_in : rem < (lmE m).length := by
          simp only [lmE, List.length_map, List.length_range, r1LongMiniLen_eq, hlm, ↓reduceIte]
          change rem < min (S.count c - (g * S1 + m * S2)) S2; omega
        have hin0 := getElem_flatMap_range lmE hm_lt hrem_in
        have hchunk : r1SuperLongMiniChunk A S c g = (List.range L).flatMap lmE := by
          rw [r1SuperLongMiniChunk_eq]; dsimp only [lmE, L, S1, S2, N]
          simp only [hshort, Bool.false_eq_true, ↓reduceIte]
        have hin0' : r1LocalLongMiniOff A S c g m + rem <
            (r1SuperLongMiniChunk A S c g).length := by
          rw [hchunk]; simpa [lmE, r1LocalLongMiniOff_eq] using hin0.1
        have hin1 := getElem_flatMap_range (fun g' ↦ r1SuperLongMiniChunk A S c g') hg_lt hin0'
        have hin2 := getElem_flatMap_range
          (fun c' ↦ (List.range (r1NumSelSuper S c')).flatMap
            (fun g' ↦ r1SuperLongMiniChunk A S c' g')) hc hin1.1
        have hlen_g : ∀ c' g', (r1SuperLongMiniChunk A S c' g').length =
            r1SuperLongMiniLen A S c' g' := by
          intro c' g'; rw [r1SuperLongMiniChunk_eq, r1SuperLongMiniLen_eq]; dsimp only
          split_ifs
          · rfl
          · simp [List.length_flatMap]
        have hlen_c : ∀ c', ((List.range (r1NumSelSuper S c')).flatMap
            (fun g' ↦ r1SuperLongMiniChunk A S c' g')).length = r1SymLongMiniLen A S c' := by
          intro c'; simp [List.length_flatMap, hlen_g, r1SymLongMiniLen_eq]
        simpa [r1GlobalLongMiniOff_eq, hlen_g, hlen_c, Nat.add_assoc] using hin2.1
      have hlm_r := hread_lm (vPtr2G + D.miniDir[3 * mIdx + 2]'hmd2 + rem) hlm_lt
      simp only [eq_true hfm, ↓reduceIte] at hlook
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlm_lt] at hlook
      have hlook' : vStartG + D.longMiniArr[vPtr2G + D.miniDir[3 * mIdx + 2]'hmd2 + rem]'hlm_lt =
          strSelect S c k := hlook
      have hlm_le : r1OffLM A S + (vPtr2G + D.miniDir[3 * mIdx + 2]'hmd2 + rem) *
          bitWidth (r1SelT1 N) ≤ bound := by
        have h : r1OffLM A S + (vPtr2G + D.miniDir[3 * mIdx + 2]'hmd2 + rem) *
            bitWidth (r1SelT1 N) + bitWidth (r1SelT1 N) ≤ D.bits.length := hlm_r.1
        omega
      have hsel_le : strSelect S c k ≤ N := le_of_lt (strSelect_lt hk)
      rcases r1SelLongMiniPrep_exec hbound (by omega) (one_le_bitWidth _) hlm_le
          h2b h2p2 h2p1 h2rem h2W (hm2' ▸ hm26) with
        ⟨x3, hx3, h3b, h3a1, h3a2, h3blk, h3sB, h3sL, h3sP, h3m⟩
      rw [h2a1] at h3a1; rw [h2a2] at h3a2; rw [h2blk] at h3blk
      rw [h2sB] at h3sB; rw [h2sL] at h3sL
      rcases r1CallRead_exec hw hbits_fit (h3m ▸ hm2' ▸ hbitsAt) (one_le_bitWidth _) hwT1_lt
          hlm_r.1 h3sB h3sP h3sL with ⟨x4, hx4, h4out, _, _, _, h4k, h4m⟩
      rw [hlm_r.2] at h4out
      rcases r1SelLongMiniFin_exec hbound (by rw [hlook']; omega)
          ((h4k _ (by decide)).trans h3blk) h4out with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
      rw [(h4k _ (by decide)).trans h3b] at hyb; rw [(h4k _ (by decide)).trans h3a1] at hya1
      rw [(h4k _ (by decide)).trans h3a2] at hya2
      have hlm_exec : ExecWithin w r1SelLongMiniCode x2 y 26 :=
        (hx3.seq (hx4.seq hy)).mono (by decide)
      have hsh_exec : ExecWithin w r1SelShortSuperCode x1 y 110 :=
        (hx2.seq (hlm_exec.branch_pos (cond := .eq R1Reg.rFlag R1Reg.rTmp)
          (by change x2.regs R1Reg.rFlag = x2.regs R1Reg.rTmp; rw [h2fl, h2t]; exact hfm))).mono
          (by decide)
      have hbr : ExecWithin w
          (.branch (.eq R1Reg.rFlag R1Reg.rTmp) r1SelLongSuperCode r1SelShortSuperCode) x1 y 112 :=
        (hsh_exec.branch_neg (cond := .eq R1Reg.rFlag R1Reg.rTmp)
          (by change x1.regs R1Reg.rFlag ≠ x1.regs R1Reg.rTmp; rw [h1fl, h1t]; exact hfg)).mono
          (by decide)
      exact ⟨y, (hx1.seq hbr).mono (by decide), hyo.trans hlook', hyb, hya1, hya2,
        hym.trans (h4m.trans (h3m.trans hm2'))⟩
    · -- Short mini-block branch (delegated to `r1SelShortMini_exec`)
      have hlm_f : r1IsLongMini A S c g m = false := by
        rw [hmd1_eq] at hfm; dsimp only [mdEntry] at hfm
        cases h : r1IsLongMini A S c g m <;> simp [h] at hfm ⊢
      simp only [eq_false hfm, ↓reduceIte] at hlook
      have hstartM_eq : vStartG + D.miniDir[3 * mIdx]'hmd0 = strSelect S c (g * S1 + m * S2) := by
        rw [hstartG_eq, hmd0_eq]
        have hk0 : g * S1 + m * S2 < S.count c := by omega
        have hle : strSelect S c (g * S1) ≤ strSelect S c (g * S1 + m * S2) :=
          strSelect_mono (by omega) hk0
        dsimp only [mdEntry]; simp only [eq_true hk0, ↓reduceIte, hlm_f, Bool.false_eq_true]
        change strSelect S c (g * S1) + (strSelect S c (g * S1 + m * S2) -
          strSelect S c (g * S1)) = strSelect S c (g * S1 + m * S2)
        omega
      rcases r1SelShortMini_exec hA hS hw hbits_fit hwBlk_lt hwB_lt hc hk
          (by change g * S1 + (m * S2 + rem) = k; rw [hmr, hkg]) hrem_lt
          hlm_f hstartM_eq (hm2' ▸ hlayout) h2b h2a1 h2a2 h2blk h2off h2rem h2sB hlook with
        ⟨y, hsm_exec, hyo, hyb, hya1, hya2, hym⟩
      have hss_exec : ExecWithin w r1SelShortSuperCode x1 y 228 :=
        (hx2.seq (hsm_exec.branch_neg (cond := .eq R1Reg.rFlag R1Reg.rTmp)
          (by change x2.regs R1Reg.rFlag ≠ x2.regs R1Reg.rTmp; rw [h2fl, h2t]; exact hfm))).mono
          (by decide)
      have htop : ExecWithin w
          (.branch (.eq R1Reg.rFlag R1Reg.rTmp) r1SelLongSuperCode r1SelShortSuperCode)
          x1 y 230 :=
        (hss_exec.branch_neg (cond := .eq R1Reg.rFlag R1Reg.rTmp)
          (by change x1.regs R1Reg.rFlag ≠ x1.regs R1Reg.rTmp; rw [h1fl, h1t]; exact hfg)).mono
          (by decide)
      exact ⟨y, (hx1.seq htop).mono (by decide), hyo, hyb, hya1, hya2, hym.trans hm2'⟩

end

end Papers.arxiv_2311_02427
