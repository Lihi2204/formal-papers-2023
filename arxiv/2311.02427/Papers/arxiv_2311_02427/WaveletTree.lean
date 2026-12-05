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

public import Papers.arxiv_2311_02427.WaveletTreeData
public import Papers.arxiv_2311_02427.SmallRankSelectSel
import Mathlib.Tactic.Ring

/-!
# Medium-Alphabet `B`-ary Wavelet Tree Word-RAM Operations (Lemma 8, Regime 2)

This module proves worst-case `O(h)` = `O(1)` Word-RAM execution bounds for `access`, `rank`,
and `select` on the level-concatenated `B`-ary wavelet tree `R2At` (`WaveletTreeData.lean`).
-/

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

public section

/-! ### Word-RAM Programs for Regime 2 (`r2AccessCode`, `r2RankCode`, `r2SelectCode`) -/

-- Named register indices (`Fin 40`) for Regime 2 Word-RAM programs (`0..13` outer, `14..39` R1).
namespace R2Reg
/-- Base address register. -/ @[expose] def base : Fin 40 := 0
/-- First query argument register. -/ @[expose] def arg1 : Fin 40 := 1
/-- Second query argument register. -/ @[expose] def arg2 : Fin 40 := 2
/-- Output register. -/ @[expose] def out : Fin 40 := 3
/-- Branching factor register. -/ @[expose] def rB : Fin 40 := 4
/-- Height register. -/ @[expose] def rH : Fin 40 := 5
/-- Current level register. -/ @[expose] def rL : Fin 40 := 6
/-- Current node index register. -/ @[expose] def rP : Fin 40 := 7
/-- Current position register. -/ @[expose] def rPos : Fin 40 := 8
/-- Current node start offset register. -/ @[expose] def rSt : Fin 40 := 9
/-- Current digit register. -/ @[expose] def rDig : Fin 40 := 10
/-- First temporary register. -/ @[expose] def rTmp : Fin 40 := 11
/-- Second temporary register. -/ @[expose] def rTmp2 : Fin 40 := 12
/-- Saved rank scratch register. -/ @[expose] def rSave : Fin 40 := 13
/-- Callee Regime 1 base address register. -/ @[expose] def cBase : Fin 40 := 14
/-- Callee Regime 1 first argument register. -/ @[expose] def cArg1 : Fin 40 := 15
/-- Callee Regime 1 second argument register. -/ @[expose] def cArg2 : Fin 40 := 16
/-- Callee Regime 1 output register. -/ @[expose] def cOut : Fin 40 := 17
end R2Reg

/-- Injective map embedding Regime 1's 26 registers into slots `14 .. 39`. -/
@[expose] def r2ToR1Map : Fin 26 → Fin 40 := fun i ↦ ⟨14 + i.val, by omega⟩

theorem r2ToR1Map_injective : Function.Injective r2ToR1Map := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r2ToR1Map] at this; omega

private lemma r2_extend_lt14 (w1 : Data 26) (u : Data 40) (r : Fin 40) (hr : r.val < 14) :
    (w1.extend r2ToR1Map u).regs r = u.regs r := by
  dsimp [Data.extend]
  rw [Function.extend_apply']
  intro ⟨i, hi⟩
  have := congrArg Fin.val hi; dsimp [r2ToR1Map] at this; omega

/-- Embedded Regime 1 `access` subroutine inside `Fin 40`. -/
@[expose] def r2CallR1Access : Code .standard 40 := r1AccessCode.rename r2ToR1Map
/-- Embedded Regime 1 `rank` subroutine inside `Fin 40`. -/
@[expose] def r2CallR1Rank : Code .standard 40 := r1RankCode.rename r2ToR1Map
/-- Embedded Regime 1 `select` subroutine inside `Fin 40`. -/
@[expose] def r2CallR1Select : Code .standard 40 := r1SelectCode.rename r2ToR1Map

/-! #### `r2AccessCode`: `O(h)` = `O(1)` Word-RAM `access(i)` -/

private def r2AccInit : Code .standard 40 :=
  open R2Reg in ram[
    rB ← *base; rTmp ← #1; rTmp ← base + rTmp; rH ← *rTmp;
    rL ← #0; rP ← #0; rPos ← arg1]

private def r2AccBody1 : Code .standard 40 :=
  open R2Reg in ram[
    rTmp ← #2; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; cBase ← *rTmp;
    rTmp ← #3; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; rTmp ← *rTmp;
    rTmp ← rTmp + rP; rSt ← *rTmp; cArg1 ← rSt + rPos]

private def r2AccBody2 : Code .standard 40 :=
  open R2Reg in ram[rDig ← cOut; cArg1 ← rDig; cArg2 ← rSt + rPos]

private def r2AccBody3 : Code .standard 40 :=
  open R2Reg in ram[rSave ← cOut; cArg2 ← rSt]

private def r2AccBody4 : Code .standard 40 :=
  open R2Reg in ram[
    rPos ← rSave - cOut; rP ← rP * rB; rP ← rP + rDig;
    rTmp ← #1; rL ← rL + rTmp]

private def r2AccBody : Code .standard 40 :=
  r2AccBody1.seq <| r2CallR1Access.seq <|
  r2AccBody2.seq <| r2CallR1Rank.seq <|
  r2AccBody3.seq <| r2CallR1Rank.seq r2AccBody4

private def r2CopyPOut : Code .standard 40 :=
  open R2Reg in ram[out ← rP]

private def r2CopyPosOut : Code .standard 40 :=
  open R2Reg in ram[out ← rPos]

/-- Word-RAM `access(i)` program for Regime 2 (`≤ 10 + 365 * h` instructions). -/
def r2AccessCode : Code .standard 40 :=
  r2AccInit.seq <| (Code.loop (.lt R2Reg.rL R2Reg.rH) r2AccBody).seq r2CopyPOut

/-! #### `r2RankCode`: `O(h)` = `O(1)` Word-RAM `rank(c, i)` -/

private def r2RankInit : Code .standard 40 :=
  open R2Reg in ram[
    rB ← *base; rTmp ← #1; rTmp ← base + rTmp; rH ← *rTmp;
    rL ← #0; rP ← #0; rPos ← arg2]

private def r2RankBody1 : Code .standard 40 :=
  open R2Reg in ram[
    rTmp ← #2; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; cBase ← *rTmp;
    rTmp ← #3; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; rTmp ← *rTmp;
    rTmp ← rTmp + rP; rSt ← *rTmp;
    rTmp ← #4; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL;
    rTmp2 ← #1; rTmp ← rTmp + rTmp2; rTmp ← *rTmp;
    rDig ← arg1 / rTmp; rDig ← rDig % rB; cArg1 ← rDig; cArg2 ← rSt + rPos]

private def r2RankBody : Code .standard 40 :=
  r2RankBody1.seq <| r2CallR1Rank.seq <| r2AccBody3.seq <| r2CallR1Rank.seq r2AccBody4

/-- Word-RAM `rank(c, i)` program for Regime 2 (`≤ 10 + 310 * h` instructions). -/
def r2RankCode : Code .standard 40 :=
  r2RankInit.seq <| (Code.loop (.lt R2Reg.rL R2Reg.rH) r2RankBody).seq r2CopyPosOut

/-! #### `r2SelectCode`: `O(h)` = `O(1)` Word-RAM `select(c, k)` -/

private def r2SelInit : Code .standard 40 :=
  open R2Reg in ram[
    rB ← *base; rTmp ← #1; rTmp ← base + rTmp; rL ← *rTmp;
    rH ← #0; rPos ← arg2]

private def r2SelBody1 : Code .standard 40 :=
  open R2Reg in ram[
    rTmp ← #1; rL ← rL - rTmp;
    rTmp ← #2; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; cBase ← *rTmp;
    rTmp ← #4; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp2 ← rTmp + rL;
    rTmp ← *rTmp2; rP ← arg1 / rTmp;
    rTmp ← #1; rTmp2 ← rTmp2 + rTmp; rTmp ← *rTmp2;
    rDig ← arg1 / rTmp; rDig ← rDig % rB;
    rTmp ← #3; rTmp ← base + rTmp; rTmp ← *rTmp; rTmp ← rTmp + rL; rTmp ← *rTmp;
    rTmp ← rTmp + rP; rSt ← *rTmp; cArg1 ← rDig; cArg2 ← rSt]

private def r2SelBody2 : Code .standard 40 :=
  open R2Reg in ram[cArg2 ← cOut + rPos]

private def r2SelBody3 : Code .standard 40 :=
  open R2Reg in ram[rPos ← cOut - rSt]

private def r2SelBody : Code .standard 40 :=
  r2SelBody1.seq <| r2CallR1Rank.seq <| r2SelBody2.seq <| r2CallR1Select.seq r2SelBody3

/-- Word-RAM `select(c, k)` program for Regime 2 (`≤ 10 + 555 * h` instructions). -/
def r2SelectCode : Code .standard 40 :=
  r2SelInit.seq <| (Code.loop (.lt R2Reg.rH R2Reg.rL) r2SelBody).seq r2CopyPosOut

/-! ### Word-RAM Correctness Proofs for `r2AccessCode`, `r2RankCode`, `r2SelectCode` -/

/-- Convenience hypothesis bundle ensuring all `R1` widths & addresses for every level `ℓ < h`
fit inside `w`-bit words. -/
@[expose] def R2Fits (addr w A : ℕ) (S : List ℕ) : Prop :=
  let N := S.length
  let h := r2Height A N
  5 ≤ w ∧
  Fits w (addr + r2Words w A S + 64) ∧
  Fits w (r2PowPrefix A N 0 + 64) ∧
  (∀ ℓ < h,
    let Aℓ := r2LevelAlpha A N ℓ
    let Wℓ := r2LevelString A N S ℓ
    Fits w (r2R1Addr addr w A S ℓ + (buildR1Data Aℓ Wℓ).bits.length + 64) ∧
    r1BlockWidth Aℓ N < w ∧
    bitWidth Aℓ < w ∧
    bitWidth (r1BlockSize Aℓ N) < w ∧
    bitWidth N < w ∧
    bitWidth (r1RankSuperSize Aℓ N) < w ∧
    r1PtrWidth Aℓ N < w ∧
    bitWidth (r1SelT1 N) < w)

private lemma r2_level_bits_fit {addr w A ℓ : ℕ} {S : List ℕ} (hA : 2 ≤ A)
    (hS : ∀ x ∈ S, x < A) (hfits : R2Fits addr w A S) (hℓ : ℓ < r2Height A S.length) :
    let Aℓ := r2LevelAlpha A S.length ℓ
    let Wℓ := r2LevelString A S.length S ℓ
    2 ≤ Aℓ ∧ (∀ v ∈ Wℓ, v < Aℓ) ∧ Wℓ.length = S.length ∧
    Fits w (r2R1Addr addr w A S ℓ + (buildR1Data Aℓ Wℓ).bits.length + 64) ∧
    r1BlockWidth Aℓ Wℓ.length < w ∧ bitWidth Aℓ < w ∧
    bitWidth (r1BlockSize Aℓ Wℓ.length) < w ∧ bitWidth Wℓ.length < w ∧
    bitWidth (r1RankSuperSize Aℓ Wℓ.length) < w ∧ r1PtrWidth Aℓ Wℓ.length < w ∧
    bitWidth (r1SelT1 Wℓ.length) < w := by
  have hlen : (r2LevelString A S.length S ℓ).length = S.length := r2LevelString_length hA hS hℓ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfits.2.2.2 ℓ hℓ
  exact ⟨(r2LevelAlpha_bounds hA).1, r2LevelString_lt hA hS hℓ, hlen, h1, hlen.symm ▸ h2, h3,
    hlen.symm ▸ h4, hlen.symm ▸ h5, hlen.symm ▸ h6, hlen.symm ▸ h7, hlen.symm ▸ h8⟩

private lemma r2_c_lt_pow0 {A N c : ℕ} (hA : 2 ≤ A) (hc : c < A) :
    c < r2PowPrefix A N 0 := by
  have hB2 := two_le_r2Branch N
  have htop := r2TopAlpha_bounds (N := N) hA
  rw [r2PowPrefix_eq, Nat.sub_zero]
  calc c < A := hc
    _ ≤ r2TopAlpha A N * r2Branch N ^ r2HeightBig A N := htop.2.2.1
    _ ≤ r2Branch N * r2Branch N ^ r2HeightBig A N := Nat.mul_le_mul_right _ htop.2.1
    _ = r2Branch N ^ r2Height A N := by rw [r2Height_eq, pow_succ, Nat.mul_comm]

private lemma r2AccBody3_exec {w v1 cB cA1 st : ℕ} {u : Data 40}
    (ho : u.regs R2Reg.cOut = v1) (hcB : u.regs R2Reg.cBase = cB)
    (hcA1 : u.regs R2Reg.cArg1 = cA1) (hSt : u.regs R2Reg.rSt = st) :
    ∃ z, ExecWithin w r2AccBody3 u z 2 ∧
      z.regs R2Reg.rSave = v1 ∧ z.regs R2Reg.cBase = cB ∧
      z.regs R2Reg.cArg1 = cA1 ∧ z.regs R2Reg.cArg2 = st ∧
      (∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rSave → z.regs r = u.regs r) ∧
      z.mem = u.mem := by
  refine WP.exists_execWithin ?_
  unfold r2AccBody3
  wram_exec [ho, hcB, hcA1, hSt]
  refine ⟨by wram_simp [ho], by wram_simp [hcB], by wram_simp [hcA1], by wram_simp [hSt],
    fun r hr h1 ↦ by
      have h3 : r ≠ R2Reg.cArg2 := fun he ↦ by subst he; simp [R2Reg.cArg2] at hr
      rw [Data.set_regs_of_ne h3, Data.set_regs_of_ne h1], rfl⟩

private lemma r2AccBody4_exec {w sav out p B d ℓ bound : ℕ} {u : Data 40}
    (hbound : bound < 2 ^ w) (hsav_fit : Fits w (sav - out))
    (hpNext_fit : Fits w (p * B + d)) (hℓ1 : ℓ + 1 ≤ bound)
    (hSav : u.regs R2Reg.rSave = sav) (ho : u.regs R2Reg.cOut = out)
    (hP : u.regs R2Reg.rP = p) (hB : u.regs R2Reg.rB = B)
    (hDig : u.regs R2Reg.rDig = d) (hL : u.regs R2Reg.rL = ℓ) :
    ∃ z, ExecWithin w r2AccBody4 u z 5 ∧
      z.regs R2Reg.base = u.regs R2Reg.base ∧ z.regs R2Reg.arg1 = u.regs R2Reg.arg1 ∧
      z.regs R2Reg.arg2 = u.regs R2Reg.arg2 ∧ z.regs R2Reg.rB = B ∧
      z.regs R2Reg.rH = u.regs R2Reg.rH ∧ z.regs R2Reg.rL = ℓ + 1 ∧
      z.regs R2Reg.rP = p * B + d ∧ z.regs R2Reg.rPos = sav - out ∧ z.mem = u.mem := by
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega) hbound
  have hfpB : Fits w (p * B) := lt_of_le_of_lt (Nat.le_add_right _ _) hpNext_fit
  have hfL : Fits w (ℓ + 1) := lt_of_le_of_lt hℓ1 hbound
  refine WP.exists_execWithin ?_
  unfold r2AccBody4
  wram_exec [hSav, ho, hP, hB, hDig, hL, hsav_fit, hfpB, hpNext_fit, hf1, hfL]
  wram_simp [hSav, ho, hP, hB, hDig, hL]

private lemma r2CopyPOut_exec {w p : ℕ} {u : Data 40} (hP : u.regs R2Reg.rP = p) :
    ∃ y, ExecWithin w r2CopyPOut u y 1 ∧
      y.regs R2Reg.out = p ∧ y.regs R2Reg.base = u.regs R2Reg.base ∧
      y.regs R2Reg.arg1 = u.regs R2Reg.arg1 ∧ y.mem = u.mem := by
  refine WP.exists_execWithin ?_
  unfold r2CopyPOut
  wram_exec [hP]
  wram_simp [hP]

private lemma r2CopyPosOut_exec {w pos : ℕ} {u : Data 40} (hPos : u.regs R2Reg.rPos = pos) :
    ∃ y, ExecWithin w r2CopyPosOut u y 1 ∧
      y.regs R2Reg.out = pos ∧ y.regs R2Reg.base = u.regs R2Reg.base ∧
      y.regs R2Reg.arg1 = u.regs R2Reg.arg1 ∧ y.regs R2Reg.arg2 = u.regs R2Reg.arg2 ∧
      y.mem = u.mem := by
  refine WP.exists_execWithin ?_
  unfold r2CopyPosOut
  wram_exec [hPos]
  wram_simp [hPos]

private lemma r2_layout_bounds {w addr A N h bound : ℕ} {S : List ℕ} (hfits : R2Fits addr w A S)
    (hN : N = S.length) (hh : h = r2Height A N) (hb : bound = addr + r2Words w A S + 64) :
    bound < 2 ^ w ∧
    (∀ v, v ≤ bound → Fits w v) ∧
    2 ≤ r2Branch N ∧
    addr + r2Words w A S = r2NSAddr addr w A S h ∧
    addr + 5 + 3 * h + 1 ≤ addr + r2Words w A S ∧
    addr + r2Words w A S + 64 = bound ∧
    N < 2 ^ w ∧
    Fits w 0 ∧ Fits w 1 ∧ Fits w (addr + 1) := by
  subst hN hh hb
  have hbound : addr + r2Words w A S + 64 < 2 ^ w := hfits.2.1
  have hfit : ∀ v, v ≤ addr + r2Words w A S + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hshift : addr + r2Words w A S = r2NSAddr addr w A S (r2Height A S.length) := by
    rw [r2Words_eq]; exact (r2NSAddr_shift addr w A S _).symm
  have hR10 := r2R1Addr_zero addr w A S
  have hns0 := r2NSAddr_zero addr w A S
  have htot_ge : addr + 5 + 3 * r2Height A S.length + 1 ≤ addr + r2Words w A S := by
    rw [hshift]
    have h1 := r2R1Addr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    have h2 := r2NSAddr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    omega
  have hN_le_fit : S.length < 2 ^ w := by
    have h0 : 0 < r2Height A S.length := by rw [r2Height_eq]; omega
    have h1 : bitWidth S.length < w := (hfits.2.2.2 0 h0).2.2.2.2.1
    exact lt_trans (lt_two_pow_bitWidth le_rfl) (Nat.pow_lt_pow_right (by omega) h1)
  exact ⟨hbound, hfit, two_le_r2Branch S.length, hshift, htot_ge, rfl, hN_le_fit,
    hfit 0 (by omega), hfit 1 (by omega), hfit (addr + 1) (by omega)⟩

/-- **`r2AccessCode` correctness**: returns `S[i]` in at most `10 + 365 * r2Height A S.length`
Word-RAM instructions (`≤ 47,095` for `A ≤ L ^ 4`, i.e., worst-case `O(1)`). -/
theorem r2AccessCode_exec {w addr A i : ℕ} {S : List ℕ} {x : Data 40}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hfits : R2Fits addr w A S)
    (hi : i < S.length) (hlayout : R2At addr w A S x.mem)
    (hbase : x.regs R2Reg.base = addr) (harg1 : x.regs R2Reg.arg1 = i) :
    ∃ y, ExecWithin w r2AccessCode x y (10 + 365 * r2Height A S.length) ∧
      y.regs R2Reg.out = S[i]'hi ∧
      y.regs R2Reg.base = addr ∧ y.regs R2Reg.arg1 = i ∧ y.mem = x.mem := by
  let N := S.length; let B := r2Branch N; let h := r2Height A N
  let bound := addr + r2Words w A S + 64
  have ⟨hm0, hm1, hm2, hm3, _, hmR1A, hmNSA, _, hmNS, hmR1⟩ := hlayout
  obtain ⟨hbound, hfit, hB2, hshift, htot_ge, hbeq, hN_le_fit, hf0, hf1, hfa1⟩ :=
    r2_layout_bounds (N := N) (h := h) (bound := bound) hfits rfl rfl rfl
  -- Step 1: `r2AccInit`
  have hinit : ∃ u0, ExecWithin w r2AccInit x u0 7 ∧
      u0.regs R2Reg.base = addr ∧ u0.regs R2Reg.arg1 = i ∧ u0.regs R2Reg.rB = B ∧
      u0.regs R2Reg.rH = h ∧ u0.regs R2Reg.rL = 0 ∧ u0.regs R2Reg.rP = 0 ∧
      u0.regs R2Reg.rPos = i ∧ u0.mem = x.mem := by
    have hm0' : x.mem addr = B := by simpa using hm0
    have hm1' : x.mem (addr + 1) = h := hm1
    refine WP.exists_execWithin ?_
    unfold r2AccInit
    wram_exec [hbase, harg1, hm0', hm1', hf0, hf1, hfa1]
    wram_simp [hbase, harg1, hm0', hm1']
  rcases hinit with ⟨u0, hu0, h0b, h0a1, h0B, h0H, h0L, h0P, h0Pos, h0m⟩
  -- Step 2: loop invariant for `rem = h - ℓ` iterations
  set c := S[i]'hi
  have hc_lt : c < A := hS c (List.getElem_mem hi)
  have hloop : ∀ rem ℓ (u : Data 40), ℓ + rem = h → u.mem = x.mem →
      u.regs R2Reg.base = addr → u.regs R2Reg.arg1 = i → u.regs R2Reg.rB = B →
      u.regs R2Reg.rH = h → u.regs R2Reg.rL = ℓ → u.regs R2Reg.rP = r2Prefix A N ℓ c →
      u.regs R2Reg.rPos = r2PrefixCount A N ℓ (r2Prefix A N ℓ c) S i →
      ∃ v, ExecWithin w (.loop (.lt R2Reg.rL R2Reg.rH) r2AccBody) u v (2 + 365 * rem) ∧
        v.regs R2Reg.base = addr ∧ v.regs R2Reg.arg1 = i ∧ v.regs R2Reg.rP = c ∧
        v.mem = x.mem := by
    intro rem; induction rem with
    | zero =>
      intro ℓ u hℓh hum hub hua1 _ huH huL huP _
      have hℓeq : ℓ = h := by omega
      subst hℓeq
      refine ⟨u, (ExecWithin.loop_exit (w := w) (cond := .lt R2Reg.rL R2Reg.rH) (body := r2AccBody)
        (by change ¬ u.regs R2Reg.rL < u.regs R2Reg.rH; rw [huL, huH]; omega)).mono (by omega),
        hub, hua1, ?_, hum⟩
      rw [huP, r2Prefix_height]
    | succ rem ih =>
      intro ℓ u hℓh hum hub hua1 huB huH huL huP huPos
      have hℓ_lt : ℓ < h := by omega
      have hfl := r2_level_bits_fit hA hS hfits hℓ_lt
      let Aℓ := r2LevelAlpha A N ℓ; let Wℓ := r2LevelString A N S ℓ
      let p := r2Prefix A N ℓ c; let d := r2Digit A N ℓ c
      let st := r2NodeStart A N S ℓ p; let pos := r2PrefixCount A N ℓ p S i
      have hp_lt : p < r2NumNodes A N ℓ := r2Prefix_lt_numNodes hA hℓ_lt hc_lt
      have hd_lt : d < Aℓ := r2Digit_lt_levelAlpha hA hℓ_lt hc_lt
      obtain ⟨hst_pos_lt, hW_get⟩ := r2_access_step (N := N) hA hS hℓ_lt hi
      have hst_pos_ltN : st + pos < N := by rwa [hfl.2.2.1] at hst_pos_lt
      have hrk_s := r2_rank_step (A := A) (N := N) (S := S) (i := i) (d := d) hA hℓ_lt hp_lt
        (Nat.mod_lt _ (by omega : 0 < r2Branch N))
      have hns_bound : r2NSAddr addr w A S ℓ + p ≤ bound := by
        have h1 := r2NSAddr_succ addr w A S ℓ
        have h2 := r2NSAddr_mono addr w A S (show ℓ + 1 ≤ h from hℓ_lt)
        have hp_lt' : p < r2NumNodes A S.length ℓ := hp_lt
        omega
      -- Sub-step B1
      have hB1 : ∃ u1, ExecWithin w r2AccBody1 u u1 13 ∧
          u1.regs R2Reg.cBase = r2R1Addr addr w A S ℓ ∧ u1.regs R2Reg.cArg1 = st + pos ∧
          u1.regs R2Reg.rSt = st ∧
          (∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rSt → r ≠ R2Reg.rTmp → u1.regs r = u.regs r) ∧
          u1.mem = x.mem := by
        have hm2' : u.mem (addr + 2) = addr + 5 := hum ▸ hm2
        have hm3' : u.mem (addr + 3) = addr + 5 + h := hum ▸ hm3
        have hmR1' : u.mem (addr + 5 + ℓ) = r2R1Addr addr w A S ℓ := hum ▸ hmR1A ℓ hℓ_lt
        have hmNS' : u.mem (addr + 5 + h + ℓ) = r2NSAddr addr w A S ℓ := hum ▸ hmNSA ℓ hℓ_lt
        have hmSt' : u.mem (r2NSAddr addr w A S ℓ + r2Prefix A N ℓ c) = st :=
          hum ▸ hmNS ℓ hℓ_lt p hp_lt
        have hf2 := hfit 2 (by omega); have hf3 := hfit 3 (by omega)
        have hfa2 := hfit (addr + 2) (by omega); have hfa3 := hfit (addr + 3) (by omega)
        have hfa5 := hfit (addr + 5 + ℓ) (by omega)
        have hfa5h := hfit (addr + 5 + h + ℓ) (by omega)
        have hfns : Fits w (r2NSAddr addr w A S ℓ + r2Prefix A N ℓ c) := hfit _ hns_bound
        have hfstp : Fits w (st + pos) := lt_trans hst_pos_ltN hN_le_fit
        refine WP.exists_execWithin ?_
        unfold r2AccBody1
        wram_exec [hub, huL, huP, huPos, hm2', hm3', hmR1', hmNS', hmSt',
          hf2, hf3, hfa2, hfa3, hfa5, hfa5h, hfns, hfstp]
        refine ⟨by wram_simp [hub, huL, hm2', hmR1'],
          by wram_simp [hub, huL, huP, huPos, hm3', hmNS', hmSt']; rfl,
          by wram_simp [hub, huL, huP, hm3', hmNS', hmSt'],
          fun r hr h1 h2 ↦ by
            have h3 : r ≠ R2Reg.cBase := fun he ↦ by subst he; simp [R2Reg.cBase] at hr
            have h4 : r ≠ R2Reg.cArg1 := fun he ↦ by subst he; simp [R2Reg.cArg1] at hr
            wram_simp [h1, h2, h3, h4], hum⟩
      rcases hB1 with ⟨u1, hu1, h1cB, h1cA1, h1St, h1k, h1m⟩
      -- Call `r1AccessCode`
      rcases r1AccessCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1 hfl.2.2.2.2.2.1
          hst_pos_lt (h1m ▸ hmR1 ℓ hℓ_lt) (x := u1.comap r2ToR1Map) h1cB h1cA1 with
        ⟨w2, hw2, hw2o, hw2b, _, hw2m⟩
      set u2 := w2.extend r2ToR1Map u1
      have hu2 : ExecWithin w r2CallR1Access u1 u2 60 := hw2.rename r2ToR1Map_injective
      have h2o : u2.regs R2Reg.cOut = d := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.out) = d
        rw [r2ToR1Map_injective.extend_apply, hw2o, hW_get]
      have h2cB : u2.regs R2Reg.cBase = r2R1Addr addr w A S ℓ := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.base) = _
        rw [r2ToR1Map_injective.extend_apply, hw2b]
      have h2k : ∀ r : Fin 40, r.val < 14 → u2.regs r = u1.regs r := r2_extend_lt14 w2 u1
      have h2m : u2.mem = x.mem := hw2m.trans h1m
      -- Sub-step B2
      have h2St : u2.regs R2Reg.rSt = st := (h2k _ (by decide)).trans h1St
      have h2Pos : u2.regs R2Reg.rPos = pos :=
        (h2k _ (by decide)).trans ((h1k _ (by decide) (by decide) (by decide)).trans huPos)
      have hB2 : ∃ u3, ExecWithin w r2AccBody2 u2 u3 3 ∧
          u3.regs R2Reg.rDig = d ∧ u3.regs R2Reg.cBase = r2R1Addr addr w A S ℓ ∧
          u3.regs R2Reg.cArg1 = d ∧ u3.regs R2Reg.cArg2 = st + pos ∧
          (∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rDig → u3.regs r = u2.regs r) ∧
          u3.mem = x.mem := by
        have hfstp : Fits w (st + pos) := lt_trans hst_pos_ltN hN_le_fit
        refine WP.exists_execWithin ?_
        unfold r2AccBody2
        wram_exec [h2o, h2cB, h2St, h2Pos, hfstp]
        refine ⟨by wram_simp [h2o], by wram_simp [h2cB], by wram_simp [h2o],
          by wram_simp [h2St, h2Pos], fun r hr h1 ↦ by
            have h3 : r ≠ R2Reg.cArg1 := fun he ↦ by subst he; simp [R2Reg.cArg1] at hr
            have h4 : r ≠ R2Reg.cArg2 := fun he ↦ by subst he; simp [R2Reg.cArg2] at hr
            wram_simp [h1, h3, h4], h2m⟩
      rcases hB2 with ⟨u3, hu3, h3Dig, h3cB, h3cA1, h3cA2, h3k, h3m⟩
      -- First `r1RankCode` call: `strRank Wℓ d (st + pos)`
      rcases r1RankCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hd_lt (le_of_lt hst_pos_lt)
          (h3m ▸ hmR1 ℓ hℓ_lt) (x := u3.comap r2ToR1Map) h3cB h3cA1 h3cA2 with
        ⟨w4, hw4, hw4o, hw4b, hw4a1, _, hw4m⟩
      set u4 := w4.extend r2ToR1Map u3
      have hu4 : ExecWithin w r2CallR1Rank u3 u4 135 := hw4.rename r2ToR1Map_injective
      have h4o : u4.regs R2Reg.cOut = strRank Wℓ d (st + pos) := by
        change Function.extend r2ToR1Map w4.regs u3.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw4o]
      have h4cB : u4.regs R2Reg.cBase = r2R1Addr addr w A S ℓ := by
        change Function.extend r2ToR1Map w4.regs u3.regs (r2ToR1Map R1Reg.base) = _
        rw [r2ToR1Map_injective.extend_apply, hw4b]
      have h4cA1 : u4.regs R2Reg.cArg1 = d := by
        change Function.extend r2ToR1Map w4.regs u3.regs (r2ToR1Map R1Reg.arg1) = _
        rw [r2ToR1Map_injective.extend_apply, hw4a1]
      have h4k : ∀ r : Fin 40, r.val < 14 → u4.regs r = u3.regs r := r2_extend_lt14 w4 u3
      have h4m : u4.mem = x.mem := hw4m.trans h3m
      -- Sub-step B3
      have h4St : u4.regs R2Reg.rSt = st :=
        (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2St)
      rcases r2AccBody3_exec h4o h4cB h4cA1 h4St with
        ⟨u5, hu5, h5Sav, h5cB, h5cA1, h5cA2, h5k, h5m⟩
      rw [h4m] at h5m
      -- Second `r1RankCode` call: `strRank Wℓ d st`
      rcases r1RankCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hd_lt (by omega)
          (h5m ▸ hmR1 ℓ hℓ_lt) (x := u5.comap r2ToR1Map) h5cB h5cA1 h5cA2 with
        ⟨w6, hw6, hw6o, _, _, _, hw6m⟩
      set u6 := w6.extend r2ToR1Map u5
      have hu6 : ExecWithin w r2CallR1Rank u5 u6 135 := hw6.rename r2ToR1Map_injective
      have h6o : u6.regs R2Reg.cOut = strRank Wℓ d st := by
        change Function.extend r2ToR1Map w6.regs u5.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw6o]
      have h6k : ∀ r : Fin 40, r.val < 14 → u6.regs r = u5.regs r := r2_extend_lt14 w6 u5
      have h6m : u6.mem = x.mem := hw6m.trans h5m
      -- Sub-step B4
      have h6keep : ∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rSt → r ≠ R2Reg.rTmp →
          r ≠ R2Reg.rDig → r ≠ R2Reg.rSave → u6.regs r = u.regs r :=
        fun r hr h1 h2 h3 h4 ↦
          (h6k r hr).trans ((h5k r hr h4).trans ((h4k r hr).trans
            ((h3k r hr h3).trans ((h2k r hr).trans (h1k r hr h1 h2)))))
      have h6Sav : u6.regs R2Reg.rSave = strRank Wℓ d (st + pos) := (h6k _ (by decide)).trans h5Sav
      have h6Dig : u6.regs R2Reg.rDig = d :=
        (h6k _ (by decide)).trans ((h5k _ (by decide) (by decide)).trans
          ((h4k _ (by decide)).trans h3Dig))
      have h6P : u6.regs R2Reg.rP = p :=
        (h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans huP
      have h6B : u6.regs R2Reg.rB = B :=
        (h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans huB
      have h6L : u6.regs R2Reg.rL = ℓ :=
        (h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans huL
      have hsucc := (r2Prefix_succ (A := A) (N := N) (x := c) hℓ_lt).symm
      have hpNext_lt : Fits w (p * B + d) := by
        have h1 : p * B + d = r2Prefix A N (ℓ + 1) c := hsucc
        have h2 : r2Prefix A N (ℓ + 1) c ≤ c := Nat.div_le_self _ _
        have h3 : c < r2PowPrefix A N 0 := r2_c_lt_pow0 (N := N) hA hc_lt
        have h4 : r2PowPrefix A N 0 + 64 < 2 ^ w := hfits.2.2.1
        change p * B + d < 2 ^ w; omega
      have hsav_fit : Fits w (strRank Wℓ d (st + pos) - strRank Wℓ d st) := by
        have h1 : strRank Wℓ d (st + pos) ≤ st + pos := strRank_le_length Wℓ d _
        exact lt_of_le_of_lt (by omega) hN_le_fit
      rcases r2AccBody4_exec hbound hsav_fit hpNext_lt (by omega) h6Sav h6o h6P h6B h6Dig h6L with
        ⟨u7, hu7, h7b, h7a1, _, h7B, h7H, h7L, h7P, h7Pos, h7m⟩
      rw [(h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hub] at h7b
      rw [(h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hua1] at h7a1
      rw [(h6keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans huH] at h7H
      rw [hsucc] at h7P; rw [hrk_s, hsucc] at h7Pos; rw [h6m] at h7m
      have hbody : ExecWithin w r2AccBody u u7 353 :=
        (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq hu7)))))).mono (by decide)
      rcases ih (ℓ + 1) u7 (by omega) h7m h7b h7a1 h7B h7H h7L h7P h7Pos with
        ⟨v, hv, hvb, hva1, hvP, hvm⟩
      have hiter := ExecWithin.loop_iter (cond := .lt R2Reg.rL R2Reg.rH)
        (by change u.regs R2Reg.rL < u.regs R2Reg.rH; rw [huL, huH]; exact hℓ_lt) hbody hv
      exact ⟨v, hiter.mono (by omega), hvb, hva1, hvP, hvm⟩
  have hpos0 : r2PrefixCount A N 0 (r2Prefix A N 0 c) S i = i := by
    rw [r2Prefix_zero hA hc_lt, r2PrefixCount_eq]
    have hfilt : ((S.take i).filter fun x ↦ r2Prefix A N 0 x == 0) = S.take i := by
      rw [List.filter_eq_self]
      intro v hv
      simp [r2Prefix_zero hA (hS v (List.mem_of_mem_take hv))]
    rw [hfilt, List.length_take, Nat.min_eq_left (le_of_lt hi)]
  rcases hloop h 0 u0 (Nat.zero_add h) h0m h0b h0a1 h0B h0H h0L (by rw [h0P,
    r2Prefix_zero hA hc_lt])
      (by rw [h0Pos, hpos0]) with ⟨v, hv, hvb, hva1, hvP, hvm⟩
  rcases r2CopyPOut_exec hvP with ⟨y, hy, hyo, hyb, hya1, hym⟩
  rw [hvb] at hyb; rw [hva1] at hya1
  exact ⟨y, (hu0.seq (hv.seq hy)).mono (by change 7 + (2 + 365 * h + 1) ≤ 10 + 365 * h; omega),
    hyo, hyb, hya1, hym.trans hvm⟩

/-- **`r2RankCode` correctness**: returns `strRank S c i` in at most
`10 + 310 * r2Height A S.length` Word-RAM instructions (`≤ 40,000` for `A ≤ L ^ 4`, `O(1)`). -/
theorem r2RankCode_exec {w addr A c i : ℕ} {S : List ℕ} {x : Data 40}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hfits : R2Fits addr w A S)
    (hc : c < A) (hi : i ≤ S.length) (hlayout : R2At addr w A S x.mem)
    (hbase : x.regs R2Reg.base = addr) (harg1 : x.regs R2Reg.arg1 = c)
    (harg2 : x.regs R2Reg.arg2 = i) :
    ∃ y, ExecWithin w r2RankCode x y (10 + 310 * r2Height A S.length) ∧
      y.regs R2Reg.out = strRank S c i ∧
      y.regs R2Reg.base = addr ∧ y.regs R2Reg.arg1 = c ∧ y.regs R2Reg.arg2 = i ∧
      y.mem = x.mem := by
  let N := S.length; let B := r2Branch N; let h := r2Height A N
  let bound := addr + r2Words w A S + 64
  have ⟨hm0, hm1, hm2, hm3, hm4, hmR1A, hmNSA, hmPow, hmNS, hmR1⟩ := hlayout
  obtain ⟨hbound, hfit, hB2, hshift, htot_ge, hbeq, hN_le_fit, hf0, hf1, hfa1⟩ :=
    r2_layout_bounds (N := N) (h := h) (bound := bound) hfits rfl rfl rfl
  have hinit : ∃ u0, ExecWithin w r2RankInit x u0 7 ∧
      u0.regs R2Reg.base = addr ∧ u0.regs R2Reg.arg1 = c ∧ u0.regs R2Reg.arg2 = i ∧
      u0.regs R2Reg.rB = B ∧ u0.regs R2Reg.rH = h ∧ u0.regs R2Reg.rL = 0 ∧
      u0.regs R2Reg.rP = 0 ∧ u0.regs R2Reg.rPos = i ∧ u0.mem = x.mem := by
    have hm0' : x.mem addr = B := by simpa using hm0
    have hm1' : x.mem (addr + 1) = h := hm1
    refine WP.exists_execWithin ?_
    unfold r2RankInit
    wram_exec [hbase, harg1, harg2, hm0', hm1', hf0, hf1, hfa1]
    wram_simp [hbase, harg1, harg2, hm0', hm1']
  rcases hinit with ⟨u0, hu0, h0b, h0a1, h0a2, h0B, h0H, h0L, h0P, h0Pos, h0m⟩
  have hloop : ∀ rem ℓ (u : Data 40), ℓ + rem = h → u.mem = x.mem →
      u.regs R2Reg.base = addr → u.regs R2Reg.arg1 = c → u.regs R2Reg.arg2 = i →
      u.regs R2Reg.rB = B → u.regs R2Reg.rH = h → u.regs R2Reg.rL = ℓ →
      u.regs R2Reg.rP = r2Prefix A N ℓ c →
      u.regs R2Reg.rPos = r2PrefixCount A N ℓ (r2Prefix A N ℓ c) S i →
      ∃ v, ExecWithin w (.loop (.lt R2Reg.rL R2Reg.rH) r2RankBody) u v (2 + 310 * rem) ∧
        v.regs R2Reg.base = addr ∧ v.regs R2Reg.arg1 = c ∧ v.regs R2Reg.arg2 = i ∧
        v.regs R2Reg.rPos = strRank S c i ∧ v.mem = x.mem := by
    intro rem; induction rem with
    | zero =>
      intro ℓ u hℓh hum hub hua1 hua2 _ huH huL huP huPos
      have hℓeq : ℓ = h := by omega
      subst hℓeq
      refine ⟨u, (ExecWithin.loop_exit (w := w) (cond := .lt R2Reg.rL R2Reg.rH) (body := r2RankBody)
        (by change ¬ u.regs R2Reg.rL < u.regs R2Reg.rH; rw [huL, huH]; omega)).mono (by omega),
        hub, hua1, hua2, ?_, hum⟩
      rw [huPos, r2PrefixCount_eq, strRank_eq]
      have hfn : (fun x ↦ r2Prefix A N h x == r2Prefix A N h c) = (fun x ↦ x == c) := by
        funext x; simp [h, r2Prefix_height]
      rw [hfn, List.count_eq_length_filter]
    | succ rem ih =>
      intro ℓ u hℓh hum hub hua1 hua2 huB huH huL huP huPos
      have hℓ_lt : ℓ < h := by omega
      have hfl := r2_level_bits_fit hA hS hfits hℓ_lt
      let Aℓ := r2LevelAlpha A N ℓ; let Wℓ := r2LevelString A N S ℓ
      let p := r2Prefix A N ℓ c; let d := r2Digit A N ℓ c
      let st := r2NodeStart A N S ℓ p; let pos := r2PrefixCount A N ℓ p S i
      have hp_lt : p < r2NumNodes A N ℓ := r2Prefix_lt_numNodes hA hℓ_lt hc
      have hd_lt : d < Aℓ := r2Digit_lt_levelAlpha hA hℓ_lt hc
      have hslice := r2LevelString_node_slice (A := A) (N := N) (S := S) hp_lt
      have hpos_le : pos ≤ (r2NodeSeq A N S ℓ p).length := by
        dsimp only [pos]; rw [r2PrefixCount_eq, r2NodeSeq_eq, List.length_map]
        conv_rhs => rw [← List.take_append_drop i S, List.filter_append, List.length_append]
        omega
      have hst_pos_le : st + pos ≤ Wℓ.length := by
        have h1 : st + (r2NodeSeq A N S ℓ p).length ≤ Wℓ.length := hslice.1; omega
      have hst_pos_leN : st + pos ≤ N := by rwa [hfl.2.2.1] at hst_pos_le
      have hrk_s := r2_rank_step (A := A) (N := N) (S := S) (i := i) (d := d) hA hℓ_lt hp_lt
        (Nat.mod_lt _ (by omega : 0 < r2Branch N))
      have hns_bound : r2NSAddr addr w A S ℓ + p ≤ bound := by
        have h1 := r2NSAddr_succ addr w A S ℓ
        have h2 := r2NSAddr_mono addr w A S (show ℓ + 1 ≤ h from hℓ_lt)
        have hp_lt' : p < r2NumNodes A S.length ℓ := hp_lt
        omega
      have hB1 : ∃ u1, ExecWithin w r2RankBody1 u u1 23 ∧
          u1.regs R2Reg.cBase = r2R1Addr addr w A S ℓ ∧ u1.regs R2Reg.cArg1 = d ∧
          u1.regs R2Reg.cArg2 = st + pos ∧ u1.regs R2Reg.rSt = st ∧ u1.regs R2Reg.rDig = d ∧
          (∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rSt → r ≠ R2Reg.rDig → r ≠ R2Reg.rTmp →
            r ≠ R2Reg.rTmp2 → u1.regs r = u.regs r) ∧ u1.mem = x.mem := by
        have hm2' : u.mem (addr + 2) = addr + 5 := hum ▸ hm2
        have hm3' : u.mem (addr + 3) = addr + 5 + h := hum ▸ hm3
        have hm4' : u.mem (addr + 4) = addr + 5 + 2 * h := hum ▸ hm4
        have hmR1' : u.mem (addr + 5 + ℓ) = r2R1Addr addr w A S ℓ := hum ▸ hmR1A ℓ hℓ_lt
        have hmNS' : u.mem (addr + 5 + h + ℓ) = r2NSAddr addr w A S ℓ := hum ▸ hmNSA ℓ hℓ_lt
        have hmSt' : u.mem (r2NSAddr addr w A S ℓ + r2Prefix A N ℓ c) = st :=
          hum ▸ hmNS ℓ hℓ_lt p hp_lt
        have hmP' : u.mem (addr + 5 + 2 * h + ℓ + 1) = r2PowPrefix A N (ℓ + 1) := by
          rw [Nat.add_assoc]; exact hum ▸ hmPow (ℓ + 1) hℓ_lt
        have hf1 := hfit 1 (by omega); have hf2 := hfit 2 (by omega)
        have hf3 := hfit 3 (by omega); have hf4 := hfit 4 (by omega)
        have hfa2 := hfit (addr + 2) (by omega); have hfa3 := hfit (addr + 3) (by omega)
        have hfa4 := hfit (addr + 4) (by omega); have hfa5 := hfit (addr + 5 + ℓ) (by omega)
        have hfa5h := hfit (addr + 5 + h + ℓ) (by omega)
        have hfa52h := hfit (addr + 5 + 2 * h + ℓ) (by omega)
        have hfa52h1 := hfit (addr + 5 + 2 * h + ℓ + 1) (by omega)
        have hfns : Fits w (r2NSAddr addr w A S ℓ + r2Prefix A N ℓ c) := hfit _ hns_bound
        have hc_fit : Fits w (c / r2PowPrefix A N (ℓ + 1)) := by
          have h1 : c / r2PowPrefix A N (ℓ + 1) ≤ c := Nat.div_le_self _ _
          have h2 : c < r2PowPrefix A N 0 := r2_c_lt_pow0 (N := N) hA hc
          have h3 : r2PowPrefix A N 0 + 64 < 2 ^ w := hfits.2.2.1
          change c / r2PowPrefix A N (ℓ + 1) < 2 ^ w; omega
        have hd_fit : Fits w ((c / r2PowPrefix A N (ℓ + 1)) % B) :=
          lt_of_le_of_lt (Nat.mod_le _ _) hc_fit
        have hfstp : Fits w (st + pos) := lt_of_le_of_lt hst_pos_leN hN_le_fit
        refine WP.exists_execWithin ?_
        unfold r2RankBody1
        wram_exec [hub, hua1, huB, huL, huP, huPos, hm2', hm3', hm4', hmR1', hmNS', hmSt', hmP',
          hf1, hf2, hf3, hf4, hfa2, hfa3, hfa4, hfa5, hfa5h, hfa52h, hfa52h1, hfns,
          hc_fit, hd_fit, hfstp]
        refine ⟨by wram_simp [hub, huL, hm2', hmR1'],
          by wram_simp [hub, hua1, huB, huL, hm4', hmP']; rfl,
          by wram_simp [hub, huL, huP, huPos, hm3', hmNS', hmSt']; rfl,
          by wram_simp [hub, huL, huP, hm3', hmNS', hmSt'],
          by wram_simp [hub, hua1, huB, huL, hm4', hmP']; rfl,
          fun r hr h1 h2 h3 h4 ↦ by
            have h5 : r ≠ R2Reg.cBase := fun he ↦ by subst he; simp [R2Reg.cBase] at hr
            have h6 : r ≠ R2Reg.cArg1 := fun he ↦ by subst he; simp [R2Reg.cArg1] at hr
            have h7 : r ≠ R2Reg.cArg2 := fun he ↦ by subst he; simp [R2Reg.cArg2] at hr
            wram_simp [h1, h2, h3, h4, h5, h6, h7], hum⟩
      rcases hB1 with ⟨u1, hu1, h1cB, h1cA1, h1cA2, h1St, h1Dig, h1k, h1m⟩
      rcases r1RankCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hd_lt hst_pos_le
          (h1m ▸ hmR1 ℓ hℓ_lt) (x := u1.comap r2ToR1Map) h1cB h1cA1 h1cA2 with
        ⟨w2, hw2, hw2o, hw2b, hw2a1, _, hw2m⟩
      set u2 := w2.extend r2ToR1Map u1
      have hu2 : ExecWithin w r2CallR1Rank u1 u2 135 := hw2.rename r2ToR1Map_injective
      have h2o : u2.regs R2Reg.cOut = strRank Wℓ d (st + pos) := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw2o]
      have h2cB : u2.regs R2Reg.cBase = r2R1Addr addr w A S ℓ := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.base) = _
        rw [r2ToR1Map_injective.extend_apply, hw2b]
      have h2cA1 : u2.regs R2Reg.cArg1 = d := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.arg1) = _
        rw [r2ToR1Map_injective.extend_apply, hw2a1]
      have h2k : ∀ r : Fin 40, r.val < 14 → u2.regs r = u1.regs r := r2_extend_lt14 w2 u1
      have h2m : u2.mem = x.mem := hw2m.trans h1m
      have h2St : u2.regs R2Reg.rSt = st := (h2k _ (by decide)).trans h1St
      rcases r2AccBody3_exec h2o h2cB h2cA1 h2St with
        ⟨u3, hu3, h3Sav, h3cB, h3cA1, h3cA2, h3k, h3m⟩
      rw [h2m] at h3m
      rcases r1RankCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hd_lt (by omega)
          (h3m ▸ hmR1 ℓ hℓ_lt) (x := u3.comap r2ToR1Map) h3cB h3cA1 h3cA2 with
        ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
      set u4 := w4.extend r2ToR1Map u3
      have hu4 : ExecWithin w r2CallR1Rank u3 u4 135 := hw4.rename r2ToR1Map_injective
      have h4o : u4.regs R2Reg.cOut = strRank Wℓ d st := by
        change Function.extend r2ToR1Map w4.regs u3.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw4o]
      have h4k : ∀ r : Fin 40, r.val < 14 → u4.regs r = u3.regs r := r2_extend_lt14 w4 u3
      have h4m : u4.mem = x.mem := hw4m.trans h3m
      have h4keep : ∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rSt → r ≠ R2Reg.rDig →
          r ≠ R2Reg.rTmp → r ≠ R2Reg.rTmp2 → r ≠ R2Reg.rSave → u4.regs r = u.regs r :=
        fun r hr h1 h2 h3 h4 h5 ↦
          (h4k r hr).trans ((h3k r hr h5).trans ((h2k r hr).trans (h1k r hr h1 h2 h3 h4)))
      have h4Sav : u4.regs R2Reg.rSave = strRank Wℓ d (st + pos) := (h4k _ (by decide)).trans h3Sav
      have h4Dig : u4.regs R2Reg.rDig = d :=
        (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide)).trans h1Dig))
      have h4P : u4.regs R2Reg.rP = p :=
        (h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans huP
      have h4B : u4.regs R2Reg.rB = B :=
        (h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans huB
      have h4L : u4.regs R2Reg.rL = ℓ :=
        (h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans huL
      have hsucc := (r2Prefix_succ (A := A) (N := N) (x := c) hℓ_lt).symm
      have hpNext_lt : Fits w (p * B + d) := by
        have h1 : p * B + d = r2Prefix A N (ℓ + 1) c := hsucc
        have h2 : r2Prefix A N (ℓ + 1) c ≤ c := Nat.div_le_self _ _
        have h3 : c < r2PowPrefix A N 0 := r2_c_lt_pow0 (N := N) hA hc
        have h4 : r2PowPrefix A N 0 + 64 < 2 ^ w := hfits.2.2.1
        change p * B + d < 2 ^ w; omega
      have hsav_fit : Fits w (strRank Wℓ d (st + pos) - strRank Wℓ d st) := by
        have h1 : strRank Wℓ d (st + pos) ≤ st + pos := strRank_le_length Wℓ d _
        exact lt_of_le_of_lt (by omega) hN_le_fit
      rcases r2AccBody4_exec hbound hsav_fit hpNext_lt (by omega) h4Sav h4o h4P h4B h4Dig h4L with
        ⟨u5, hu5, h5b, h5a1, h5a2, h5B, h5H, h5L, h5P, h5Pos, h5m⟩
      rw [(h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hub] at h5b
      rw [(h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hua1] at h5a1
      rw [(h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hua2] at h5a2
      rw [(h4keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans huH] at h5H
      rw [hsucc] at h5P; rw [hrk_s, hsucc] at h5Pos; rw [h4m] at h5m
      have hbody : ExecWithin w r2RankBody u u5 300 :=
        (hu1.seq (hu2.seq (hu3.seq (hu4.seq hu5)))).mono (by decide)
      rcases ih (ℓ + 1) u5 (by omega) h5m h5b h5a1 h5a2 h5B h5H h5L h5P h5Pos with
        ⟨v, hv, hvb, hva1, hva2, hvPos, hvm⟩
      have hiter := ExecWithin.loop_iter (cond := .lt R2Reg.rL R2Reg.rH)
        (by change u.regs R2Reg.rL < u.regs R2Reg.rH; rw [huL, huH]; exact hℓ_lt) hbody hv
      exact ⟨v, hiter.mono (by omega), hvb, hva1, hva2, hvPos, hvm⟩
  have hpos0 : r2PrefixCount A N 0 (r2Prefix A N 0 c) S i = i := by
    rw [r2Prefix_zero hA hc, r2PrefixCount_eq]
    have hfilt : ((S.take i).filter fun x ↦ r2Prefix A N 0 x == 0) = S.take i := by
      rw [List.filter_eq_self]
      intro v hv; simp [r2Prefix_zero hA (hS v (List.mem_of_mem_take hv))]
    rw [hfilt, List.length_take, Nat.min_eq_left hi]
  rcases hloop h 0 u0 (Nat.zero_add h) h0m h0b h0a1 h0a2 h0B h0H h0L
      (by rw [h0P, r2Prefix_zero hA hc]) (by rw [h0Pos, hpos0]) with
    ⟨v, hv, hvb, hva1, hva2, hvPos, hvm⟩
  rcases r2CopyPosOut_exec hvPos with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
  rw [hvb] at hyb; rw [hva1] at hya1; rw [hva2] at hya2
  exact ⟨y, (hu0.seq (hv.seq hy)).mono (by change 7 + (2 + 310 * h + 1) ≤ 10 + 310 * h; omega),
    hyo, hyb, hya1, hya2, hym.trans hvm⟩

/-- **`r2SelectCode` correctness**: returns `strSelect S c k` in at most
`10 + 555 * r2Height A S.length` Word-RAM instructions (`≤ 71,605` for `A ≤ L ^ 4`, i.e.,
worst-case `O(1)`). -/
theorem r2SelectCode_exec {w addr A c k : ℕ} {S : List ℕ} {x : Data 40}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hfits : R2Fits addr w A S)
    (hc : c < A) (hk : k < S.count c) (hlayout : R2At addr w A S x.mem)
    (hbase : x.regs R2Reg.base = addr) (harg1 : x.regs R2Reg.arg1 = c)
    (harg2 : x.regs R2Reg.arg2 = k) :
    ∃ y, ExecWithin w r2SelectCode x y (10 + 555 * r2Height A S.length) ∧
      y.regs R2Reg.out = strSelect S c k ∧
      y.regs R2Reg.base = addr ∧ y.regs R2Reg.arg1 = c ∧ y.regs R2Reg.arg2 = k ∧
      y.mem = x.mem := by
  let N := S.length; let B := r2Branch N; let h := r2Height A N
  let bound := addr + r2Words w A S + 64
  have ⟨hm0, hm1, hm2, hm3, hm4, hmR1A, hmNSA, hmPow, hmNS, hmR1⟩ := hlayout
  obtain ⟨hbound, hfit, hB2, hshift, htot_ge, hbeq, hN_le_fit, hf0, hf1, hfa1⟩ :=
    r2_layout_bounds (N := N) (h := h) (bound := bound) hfits rfl rfl rfl
  let target := strSelect S c k
  have htarget_lt : target < N := strSelect_lt hk
  have hinit : ∃ u0, ExecWithin w r2SelInit x u0 6 ∧
      u0.regs R2Reg.base = addr ∧ u0.regs R2Reg.arg1 = c ∧ u0.regs R2Reg.arg2 = k ∧
      u0.regs R2Reg.rB = B ∧ u0.regs R2Reg.rL = h ∧ u0.regs R2Reg.rH = 0 ∧
      u0.regs R2Reg.rPos = k ∧ u0.mem = x.mem := by
    have hm0' : x.mem addr = B := by simpa using hm0
    have hm1' : x.mem (addr + 1) = h := hm1
    refine WP.exists_execWithin ?_
    unfold r2SelInit
    wram_exec [hbase, harg1, harg2, hm0', hm1', hf0, hf1, hfa1]
    wram_simp [hbase, harg1, harg2, hm0', hm1']
  rcases hinit with ⟨u0, hu0, h0b, h0a1, h0a2, h0B, h0L, h0H, h0Pos, h0m⟩
  have hloop : ∀ ℓ (u : Data 40), ℓ ≤ h → u.mem = x.mem →
      u.regs R2Reg.base = addr → u.regs R2Reg.arg1 = c → u.regs R2Reg.arg2 = k →
      u.regs R2Reg.rB = B → u.regs R2Reg.rL = ℓ → u.regs R2Reg.rH = 0 →
      u.regs R2Reg.rPos = r2PrefixCount A N ℓ (r2Prefix A N ℓ c) S target →
      ∃ v, ExecWithin w (.loop (.lt R2Reg.rH R2Reg.rL) r2SelBody) u v (2 + 555 * ℓ) ∧
        v.regs R2Reg.base = addr ∧ v.regs R2Reg.arg1 = c ∧ v.regs R2Reg.arg2 = k ∧
        v.regs R2Reg.rPos = target ∧ v.mem = x.mem := by
    intro ℓ; induction ℓ with
    | zero =>
      intro u _ hum hub hua1 hua2 _ huL huH huPos
      refine ⟨u, (ExecWithin.loop_exit (w := w) (cond := .lt R2Reg.rH R2Reg.rL) (body := r2SelBody)
        (by change ¬ u.regs R2Reg.rH < u.regs R2Reg.rL; rw [huH, huL]; omega)).mono (by omega),
        hub, hua1, hua2, ?_, hum⟩
      rw [huPos, r2Prefix_zero hA hc, r2PrefixCount_eq]
      have hfilt : ((S.take target).filter fun x ↦ r2Prefix A N 0 x == 0) = S.take target := by
        rw [List.filter_eq_self]
        intro v hv; simp [r2Prefix_zero hA (hS v (List.mem_of_mem_take hv))]
      rw [hfilt, List.length_take, Nat.min_eq_left (le_of_lt htarget_lt)]
    | succ ℓ ih =>
      intro u hℓ_le hum hub hua1 hua2 huB huL huH huPos
      have hℓ_lt : ℓ < h := by omega
      have hfl := r2_level_bits_fit hA hS hfits hℓ_lt
      let Aℓ := r2LevelAlpha A N ℓ; let Wℓ := r2LevelString A N S ℓ
      let p := r2Prefix A N ℓ c; let d := r2Digit A N ℓ c
      let st := r2NodeStart A N S ℓ p
      let posNext := r2PrefixCount A N (ℓ + 1) (p * B + d) S target
      let posCur := r2PrefixCount A N ℓ p S target
      have hp_lt : p < r2NumNodes A N ℓ := r2Prefix_lt_numNodes hA hℓ_lt hc
      have hd_lt : d < Aℓ := r2Digit_lt_levelAlpha hA hℓ_lt hc
      have hslice := r2LevelString_node_slice (A := A) (N := N) (S := S) hp_lt
      have hst_le : st ≤ Wℓ.length := by
        have h1 : st + (r2NodeSeq A N S ℓ p).length ≤ Wℓ.length := hslice.1; omega
      have hsel_s := r2_select_step (A := A) (N := N) (S := S) hA hS hℓ_lt hc hk
      have hposNext_eq : u.regs R2Reg.rPos = posNext := by
        rw [huPos, r2Prefix_succ hℓ_lt]
      have hns_bound : r2NSAddr addr w A S ℓ + p ≤ bound := by
        have h1 := r2NSAddr_succ addr w A S ℓ
        have h2 := r2NSAddr_mono addr w A S (show ℓ + 1 ≤ h from hℓ_lt)
        have hp_lt' : p < r2NumNodes A S.length ℓ := hp_lt
        omega
      have hB1 : ∃ u1, ExecWithin w r2SelBody1 u u1 27 ∧
          u1.regs R2Reg.rL = ℓ ∧ u1.regs R2Reg.rSt = st ∧
          u1.regs R2Reg.cBase = r2R1Addr addr w A S ℓ ∧
          u1.regs R2Reg.cArg1 = d ∧ u1.regs R2Reg.cArg2 = st ∧
          (∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rL → r ≠ R2Reg.rP → r ≠ R2Reg.rDig →
            r ≠ R2Reg.rSt → r ≠ R2Reg.rTmp → r ≠ R2Reg.rTmp2 → u1.regs r = u.regs r) ∧
          u1.mem = x.mem := by
        have hm2' : u.mem (addr + 2) = addr + 5 := hum ▸ hm2
        have hm3' : u.mem (addr + 3) = addr + 5 + h := hum ▸ hm3
        have hm4' : u.mem (addr + 4) = addr + 5 + 2 * h := hum ▸ hm4
        have hmR1' : u.mem (addr + 5 + ℓ) = r2R1Addr addr w A S ℓ := hum ▸ hmR1A ℓ hℓ_lt
        have hmNS' : u.mem (addr + 5 + h + ℓ) = r2NSAddr addr w A S ℓ := hum ▸ hmNSA ℓ hℓ_lt
        have hmSt' : u.mem (r2NSAddr addr w A S ℓ + c / r2PowPrefix A N ℓ) = st :=
          hum ▸ hmNS ℓ hℓ_lt p hp_lt
        have hmP0' : u.mem (addr + 5 + 2 * h + ℓ) = r2PowPrefix A N ℓ :=
          hum ▸ hmPow ℓ (le_of_lt hℓ_lt)
        have hmP1' : u.mem (addr + 5 + 2 * h + ℓ + 1) = r2PowPrefix A N (ℓ + 1) := by
          rw [Nat.add_assoc]; exact hum ▸ hmPow (ℓ + 1) hℓ_lt
        have hf1 := hfit 1 (by omega); have hf2 := hfit 2 (by omega)
        have hf3 := hfit 3 (by omega); have hf4 := hfit 4 (by omega)
        have hfℓ := hfit ℓ (by omega)
        have hfa2 := hfit (addr + 2) (by omega); have hfa3 := hfit (addr + 3) (by omega)
        have hfa4 := hfit (addr + 4) (by omega); have hfa5 := hfit (addr + 5 + ℓ) (by omega)
        have hfa5h := hfit (addr + 5 + h + ℓ) (by omega)
        have hfa52h := hfit (addr + 5 + 2 * h + ℓ) (by omega)
        have hfa52h1 := hfit (addr + 5 + 2 * h + ℓ + 1) (by omega)
        have hfns : Fits w (r2NSAddr addr w A S ℓ + c / r2PowPrefix A N ℓ) := hfit _ hns_bound
        have hc0_fit : Fits w (c / r2PowPrefix A N ℓ) := by
          have h1 : c / r2PowPrefix A N ℓ ≤ c := Nat.div_le_self _ _
          have h2 : c < r2PowPrefix A N 0 := r2_c_lt_pow0 (N := N) hA hc
          have h3 : r2PowPrefix A N 0 + 64 < 2 ^ w := hfits.2.2.1
          change c / r2PowPrefix A N ℓ < 2 ^ w; omega
        have hc1_fit : Fits w (c / r2PowPrefix A N (ℓ + 1)) := by
          have h1 : c / r2PowPrefix A N (ℓ + 1) ≤ c := Nat.div_le_self _ _
          have h2 : c < r2PowPrefix A N 0 := r2_c_lt_pow0 (N := N) hA hc
          have h3 : r2PowPrefix A N 0 + 64 < 2 ^ w := hfits.2.2.1
          change c / r2PowPrefix A N (ℓ + 1) < 2 ^ w; omega
        have hd_fit : Fits w ((c / r2PowPrefix A N (ℓ + 1)) % B) :=
          lt_of_le_of_lt (Nat.mod_le _ _) hc1_fit
        refine WP.exists_execWithin ?_
        unfold r2SelBody1
        wram_exec [hub, hua1, huB, huL, hm2', hm3', hm4', hmR1', hmNS', hmSt', hmP0', hmP1',
          hf1, hf2, hf3, hf4, hfℓ, hfa2, hfa3, hfa4, hfa5, hfa5h, hfa52h, hfa52h1, hfns,
          hc0_fit, hc1_fit, hd_fit]
        refine ⟨by wram_simp [huL],
          by wram_simp [hub, hua1, huL, hm3', hm4', hmNS', hmP0', hmSt'],
          by wram_simp [hub, huL, hm2', hmR1'],
          by wram_simp [hub, hua1, huB, huL, hm4', hmP1']; rfl,
          by wram_simp [hub, hua1, huL, hm3', hm4', hmNS', hmP0', hmSt'],
          fun r hr h1 h2 h3 h4 h5 h6 ↦ by
            have h7 : r ≠ R2Reg.cBase := fun he ↦ by subst he; simp [R2Reg.cBase] at hr
            have h8 : r ≠ R2Reg.cArg1 := fun he ↦ by subst he; simp [R2Reg.cArg1] at hr
            have h9 : r ≠ R2Reg.cArg2 := fun he ↦ by subst he; simp [R2Reg.cArg2] at hr
            wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9], hum⟩
      rcases hB1 with ⟨u1, hu1, h1L, h1St, h1cB, h1cA1, h1cA2, h1k, h1m⟩
      rcases r1RankCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 hd_lt hst_le
          (h1m ▸ hmR1 ℓ hℓ_lt) (x := u1.comap r2ToR1Map) h1cB h1cA1 h1cA2 with
        ⟨w2, hw2, hw2o, hw2b, hw2a1, _, hw2m⟩
      set u2 := w2.extend r2ToR1Map u1
      have hu2 : ExecWithin w r2CallR1Rank u1 u2 135 := hw2.rename r2ToR1Map_injective
      have h2o : u2.regs R2Reg.cOut = strRank Wℓ d st := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw2o]
      have h2cB : u2.regs R2Reg.cBase = r2R1Addr addr w A S ℓ := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.base) = _
        rw [r2ToR1Map_injective.extend_apply, hw2b]
      have h2cA1 : u2.regs R2Reg.cArg1 = d := by
        change Function.extend r2ToR1Map w2.regs u1.regs (r2ToR1Map R1Reg.arg1) = _
        rw [r2ToR1Map_injective.extend_apply, hw2a1]
      have h2k : ∀ r : Fin 40, r.val < 14 → u2.regs r = u1.regs r := r2_extend_lt14 w2 u1
      have h2m : u2.mem = x.mem := hw2m.trans h1m
      have h2Pos : u2.regs R2Reg.rPos = posNext :=
        (h2k _ (by decide)).trans ((h1k _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hposNext_eq)
      have hsum_lt_N : strRank Wℓ d st + posNext < N := by
        have h1 : strRank Wℓ d st + posNext < Wℓ.count d := hsel_s.1
        have h2 : Wℓ.count d ≤ Wℓ.length := List.count_le_length
        rw [hfl.2.2.1] at h2; omega
      have hB2 : ∃ u3, ExecWithin w r2SelBody2 u2 u3 1 ∧
          u3.regs R2Reg.cBase = r2R1Addr addr w A S ℓ ∧ u3.regs R2Reg.cArg1 = d ∧
          u3.regs R2Reg.cArg2 = strRank Wℓ d st + posNext ∧
          (∀ r : Fin 40, r.val < 14 → u3.regs r = u2.regs r) ∧ u3.mem = x.mem := by
        have hfsum : Fits w (strRank Wℓ d st + posNext) := lt_trans hsum_lt_N hN_le_fit
        refine WP.exists_execWithin ?_
        unfold r2SelBody2
        wram_exec [h2o, h2Pos, hfsum]
        refine ⟨by wram_simp [h2cB], by wram_simp [h2cA1], by wram_simp [h2o, h2Pos],
          fun r hr ↦ by
            have h1 : r ≠ R2Reg.cArg2 := fun he ↦ by subst he; simp [R2Reg.cArg2] at hr
            rw [Data.set_regs_of_ne h1], h2m⟩
      rcases hB2 with ⟨u3, hu3, h3cB, h3cA1, h3cA2, h3k, h3m⟩
      rcases r1SelectCode_exec hfl.1 hfl.2.1 hfits.1 hfl.2.2.2.1 hfl.2.2.2.2.1
          hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.2.2
          hd_lt hsel_s.1 (h3m ▸ hmR1 ℓ hℓ_lt) (x := u3.comap r2ToR1Map) h3cB h3cA1 h3cA2 with
        ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
      set u4 := w4.extend r2ToR1Map u3
      have hu4 : ExecWithin w r2CallR1Select u3 u4 380 := hw4.rename r2ToR1Map_injective
      have h4o : u4.regs R2Reg.cOut = st + posCur := by
        change Function.extend r2ToR1Map w4.regs u3.regs (r2ToR1Map R1Reg.out) = _
        rw [r2ToR1Map_injective.extend_apply, hw4o, hsel_s.2]
      have h4k : ∀ r : Fin 40, r.val < 14 → u4.regs r = u3.regs r := r2_extend_lt14 w4 u3
      have h4m : u4.mem = x.mem := hw4m.trans h3m
      have h4St : u4.regs R2Reg.rSt = st :=
        (h4k _ (by decide)).trans ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1St))
      have h4L : u4.regs R2Reg.rL = ℓ :=
        (h4k _ (by decide)).trans ((h3k _ (by decide)).trans ((h2k _ (by decide)).trans h1L))
      have h4keep : ∀ r : Fin 40, r.val < 14 → r ≠ R2Reg.rL → r ≠ R2Reg.rP → r ≠ R2Reg.rDig →
          r ≠ R2Reg.rSt → r ≠ R2Reg.rTmp → r ≠ R2Reg.rTmp2 → u4.regs r = u.regs r :=
        fun r hr h1 h2 h3 h4 h5 h6 ↦
          (h4k r hr).trans ((h3k r hr).trans ((h2k r hr).trans (h1k r hr h1 h2 h3 h4 h5 h6)))
      have hB3 : ∃ u5, ExecWithin w r2SelBody3 u4 u5 1 ∧
          u5.regs R2Reg.base = addr ∧ u5.regs R2Reg.arg1 = c ∧ u5.regs R2Reg.arg2 = k ∧
          u5.regs R2Reg.rB = B ∧ u5.regs R2Reg.rL = ℓ ∧ u5.regs R2Reg.rH = 0 ∧
          u5.regs R2Reg.rPos = posCur ∧ u5.mem = x.mem := by
        have hposCur_lt : posCur < N := by
          have h1 : posCur ≤ target := by
            dsimp only [posCur]; rw [r2PrefixCount_eq]
            exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
          omega
        have hfsub : Fits w (st + posCur - st) := by
          rw [Nat.add_sub_cancel_left]; exact lt_trans hposCur_lt hN_le_fit
        refine WP.exists_execWithin ?_
        unfold r2SelBody3
        wram_exec [h4o, h4St, hfsub]
        refine ⟨by wram_simp [(h4keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hub],
          by wram_simp [(h4keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hua1],
          by wram_simp [(h4keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hua2],
          by wram_simp [(h4keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans huB],
          by wram_simp [h4L],
          by wram_simp [(h4keep _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans huH],
          by wram_simp [h4o, h4St], h4m⟩
      rcases hB3 with ⟨u5, hu5, h5b, h5a1, h5a2, h5B, h5L, h5H, h5Pos, h5m⟩
      have hbody : ExecWithin w r2SelBody u u5 544 :=
        (hu1.seq (hu2.seq (hu3.seq (hu4.seq hu5)))).mono (by decide)
      rcases ih u5 (by omega) h5m h5b h5a1 h5a2 h5B h5L h5H h5Pos with
        ⟨v, hv, hvb, hva1, hva2, hvPos, hvm⟩
      have hiter := ExecWithin.loop_iter (cond := .lt R2Reg.rH R2Reg.rL)
        (by change u.regs R2Reg.rH < u.regs R2Reg.rL; rw [huH, huL]; omega) hbody hv
      exact ⟨v, hiter.mono (by omega), hvb, hva1, hva2, hvPos, hvm⟩
  have hposH : r2PrefixCount A N h (r2Prefix A N h c) S target = k := by
    rw [r2PrefixCount_eq]
    have hfn : (fun x ↦ r2Prefix A N h x == r2Prefix A N h c) = (fun x ↦ x == c) := by
      funext x; simp [h, r2Prefix_height]
    rw [hfn, ← List.count_eq_length_filter]
    exact strRank_strSelect hk
  rcases hloop h u0 le_rfl h0m h0b h0a1 h0a2 h0B h0L h0H (by rw [h0Pos, hposH]) with
    ⟨v, hv, hvb, hva1, hva2, hvPos, hvm⟩
  rcases r2CopyPosOut_exec hvPos with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
  rw [hvb] at hyb; rw [hva1] at hya1; rw [hva2] at hya2
  exact ⟨y, (hu0.seq (hv.seq hy)).mono (by change 6 + (2 + 555 * h + 1) ≤ 10 + 555 * h; omega),
    hyo, hyb, hya1, hya2, hym.trans hvm⟩

end

end Papers.arxiv_2311_02427
