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

public import Papers.arxiv_2311_02427.SuccinctData

import Mathlib.Tactic.Ring

/-!
# Word-RAM Interval Decoding and `O(t * d)` Sweep Adjacency (Theorem 3)

This module implements the foundational Word-RAM query subroutines on `SuccinctGraphAt addr w f R`
(`SuccinctData`) for Theorem 3 (`thm:tdintervalub`, `main.tex:157-164, 373-388`):

1. **`decodeIntervalCode` (`O(1)`, `≤ 145,000` instructions)**: decodes `[l^v_{p,j}, r^v_{p,j}]` via
   `permFwdCode` (omitted when `(p, j) = (0, 0)`) and `rsSelectCode`.
2. **`checkBoxCode` (`O(d)` instructions)**: tests `R.boxIntersects u p v q` across all `d` axes.
3. **`adjSweepCode` (`O(t * d)` instructions)**: 2-pointer axis-1 sweep with **right-endpoint
   advance** (`r^u_{p,1} < r^v_{q,1}`), sound for every `R.IsAxis1Separated` (`d = 1` or `t = 1`
   automatically).

## Main definitions

* `Papers.arxiv_2311_02427.SuccinctGraphFits`: Word-RAM word-size fit predicate.
* `Papers.arxiv_2311_02427.decodeIntervalCode`, `checkBoxCode`, `adjSweepCode`: Word-RAM query
  programs.

## Main results

* `Papers.arxiv_2311_02427.decodeIntervalCode_exec`: `O(1)` interval decoding.
* `Papers.arxiv_2311_02427.checkBoxCode_exec`: `O(d)` box intersection test.
* `Papers.arxiv_2311_02427.adjSweepCode_exec`: `O(t * d)` adjacency test for axis-1-separated
  representations.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

private def noopCode {r : ℕ} (reg : Fin r) : Code .standard r := .op (.copy reg reg)

private lemma execWithin_noop {r w : ℕ} {reg : Fin r} {x : Data r} :
    ExecWithin w (noopCode reg) x x 1 := by
  have h : x.set reg (x.regs reg) = x := by
    cases x; simp [Data.set, Function.update_eq_self]
  simpa [noopCode, h] using
    (ExecWithin.copy (B := .standard) (w := w) (d := reg) (s := reg) (x := x))

/-! ### Word-Size Fit Predicate `SuccinctGraphFits` -/

/-- Word-size fit predicate ensuring all addresses, indices, `RankSelectFits`, and `PermAt` fields
inside `SuccinctGraphAt addr w f R` fit in `w`-bit Word-RAM words. -/
@[expose] def SuccinctGraphFits {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) : Prop :=
  5 ≤ w ∧
  Fits w (addr + succinctGraphWords w f R + 64) ∧
  Fits w (2 * t * n + 64) ∧
  Fits w (d * t + 64) ∧
  Fits w (2 * t + 64) ∧
  Fits w (n + 64) ∧
  Fits w (d + 64) ∧
  bitWidth n < w ∧
  rankBlockSize n < w ∧
  bitWidth (rankSuperSize n) < w ∧
  bitWidth (rankBlockSize n) < w ∧
  (∀ j : Fin d, RankSelectFits (sgSAddr addr w R j.val) w (2 * t) (tdString R j)
    (tdString_lt R j)) ∧
  (∀ (j : Fin d) (p : Fin t),
    let idx := j.val * t + p.val
    idx ≠ 0 →
      Fits w (sgPiAddr addr w f R idx + permRankOffset w (tdLeftPerm R p j) f +
        (buildBinRankData (permShortcutBits (tdLeftPerm R p j) f)).bits.length +
        (buildPermData (tdLeftPerm R p j) f).arrBits.length + 32)) ∧
  (∀ (j : Fin d) (p : Fin t),
    let idx := j.val * t + p.val
    Fits w (sgRhoAddr addr w f R idx + permRankOffset w (tdRightPerm R p j) f +
      (buildBinRankData (permShortcutBits (tdRightPerm R p j) f)).bits.length +
      (buildPermData (tdRightPerm R p j) f).arrBits.length + 32))

private lemma extend_lt {m k K : ℕ} {f : Fin m → Fin k} (hf : ∀ i, K ≤ (f i).val)
    (w1 : Data m) (u : Data k) (r : Fin k) (hr : r.val < K) :
    (w1.extend f u).regs r = u.regs r := by
  dsimp [Data.extend]
  rw [Function.extend_apply']
  rintro ⟨i, hi⟩
  have := hf i; rw [hi] at this; omega

private lemma sgPayload_le_total {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) :
    sgPayloadAddr addr t d ≤ addr + succinctGraphWords w f R := by
  have htot : addr + succinctGraphWords w f R = sgRMQAddr addr w f R (if d = 1 then t else 0) :=
    (sgRMQAddr_eq_add addr w f R _).symm
  rw [htot, sgRMQAddr_eq, sgRhoAddr_eq, sgPiAddr_eq, sgSAddr_eq]
  omega

private lemma sg_idx_lt_dt {t d : ℕ} (j : Fin d) (p : Fin t) : j.val * t + p.val < d * t := by
  have h1 : (j.val + 1) * t ≤ d * t := Nat.mul_le_mul_right t j.isLt
  have h2 : (j.val + 1) * t = j.val * t + t := by ring
  omega

/-! ### `O(1)` Interval Decoding Program `decodeIntervalCode` -/

namespace DecReg
/-- Base address register. -/ @[expose] def base : Fin 76 := 0
/-- Vertex index register. -/ @[expose] def rV : Fin 76 := 1
/-- Interval index register. -/ @[expose] def rP : Fin 76 := 2
/-- Axis index register. -/ @[expose] def rJ : Fin 76 := 3
/-- Decoded left endpoint output register. -/ @[expose] def outL : Fin 76 := 4
/-- Decoded right endpoint output register. -/ @[expose] def outR : Fin 76 := 5
/-- Interval count `t` register. -/ @[expose] def rT : Fin 76 := 6
/-- Axis `RankSelectAt` base register. -/ @[expose] def rSAddr : Fin 76 := 7
/-- Linear slot index register. -/ @[expose] def rIdx : Fin 76 := 8
/-- Permutation pointer scratch register. -/ @[expose] def rPAddr : Fin 76 := 9
/-- Decoded rank scratch register. -/ @[expose] def rRank : Fin 76 := 10
/-- Symbol code scratch register. -/ @[expose] def rSym : Fin 76 := 11
/-- First temporary register. -/ @[expose] def t1 : Fin 76 := 12
/-- Second temporary register. -/ @[expose] def t2 : Fin 76 := 13
/-- Constant zero register. -/ @[expose] def rZero : Fin 76 := 14
/-- Constant one register. -/ @[expose] def rOne : Fin 76 := 15
/-- `RankSelect` register embedding. -/
@[expose] def rsMap : Fin 58 → Fin 76 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- `PermFwd` register embedding. -/
@[expose] def permMap : Fin 16 → Fin 76 := fun k ↦ ⟨16 + k.val, by omega⟩
theorem rsMap_inj : Function.Injective rsMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rsMap] at this; omega
theorem permMap_inj : Function.Injective permMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [permMap] at this; omega
/-- `RankSelect` base register. -/ @[expose] def rsBase : Fin 76 := rsMap RSReg.base
/-- `RankSelect` first arg register. -/ @[expose] def rsArg1 : Fin 76 := rsMap RSReg.arg1
/-- `RankSelect` second arg register. -/ @[expose] def rsArg2 : Fin 76 := rsMap RSReg.arg2
/-- `RankSelect` output register. -/ @[expose] def rsOut : Fin 76 := rsMap RSReg.out
/-- `PermFwd` base register. -/ @[expose] def pfBase : Fin 76 := permMap PermFwdReg.base
/-- `PermFwd` index register. -/ @[expose] def pfIdx : Fin 76 := permMap PermFwdReg.idx
/-- `PermFwd` output register. -/ @[expose] def pfOut : Fin 76 := permMap PermFwdReg.out
end DecReg

/-- Fixed `O(1)`-time (`≤ 145,000` instructions) Word-RAM program decoding `[l^v_{p,j}, r^v_{p,j}]`
from `SuccinctGraphAt addr w f R`. -/
def decodeIntervalCode : Code .standard 76 :=
  open DecReg in
  let init : Code .standard 76 := ram[
    rZero ← #0; rOne ← #1;
    t1 ← base + rOne; rT ← *t1;
    t1 ← #3; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rJ; rSAddr ← *t1;
    rIdx ← rJ * rT; rIdx ← rIdx + rP]
  let leftNonZero : Code .standard 76 :=
    (ram[t1 ← #4; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rIdx;
      pfBase ← *t1; pfIdx ← rV]).seq <|
    (permFwdCode.rename permMap).seq (ram[rRank ← pfOut])
  let leftRank : Code .standard 76 :=
    .branch (.eq rIdx rZero) (ram[rRank ← rV]) leftNonZero
  let leftSel : Code .standard 76 :=
    (ram[rSym ← rP + rP; rsBase ← rSAddr; rsArg1 ← rSym; rsArg2 ← rRank]).seq <|
    (rsSelectCode.rename rsMap).seq (ram[outL ← rsOut])
  let rightRank : Code .standard 76 :=
    (ram[t1 ← #5; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rIdx;
      pfBase ← *t1; pfIdx ← rV]).seq <|
    (permFwdCode.rename permMap).seq (ram[rRank ← pfOut])
  let rightSel : Code .standard 76 :=
    (ram[rSym ← rP + rP; rSym ← rSym + rOne; rsBase ← rSAddr; rsArg1 ← rSym; rsArg2 ← rRank]).seq <|
    (rsSelectCode.rename rsMap).seq (ram[outR ← rsOut])
  init.seq <| leftRank.seq <| leftSel.seq <| rightRank.seq rightSel

/-- `decodeIntervalCode` decodes `(R.left v p j).val` into `outL` and `(R.right v p j).val` into
`outR` within `145,000` (`O(1)`) Word-RAM instructions without modifying memory or inputs. -/
theorem decodeIntervalCode_exec {n t d addr w f : ℕ} {R : IntTDRep n t d} {x : Data 76}
    (v : Fin n) (p : Fin t) (j : Fin d)
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs DecReg.base = addr) (hv : x.regs DecReg.rV = v.val)
    (hp : x.regs DecReg.rP = p.val) (hj : x.regs DecReg.rJ = j.val) :
    ∃ y, ExecWithin w decodeIntervalCode x y 145000 ∧
      y.regs DecReg.outL = (R.left v p j).val ∧
      y.regs DecReg.outR = (R.right v p j).val ∧
      y.regs DecReg.base = addr ∧ y.regs DecReg.rV = v.val ∧
      y.regs DecReg.rP = p.val ∧ y.regs DecReg.rJ = j.val ∧
      y.mem = x.mem := by
  obtain ⟨hw5, hfitTot, _, hfitDT, hfit2T, _, _, hbwN, _, _, _, hRSFit, hPiFit, hRhoFit⟩ := hfits
  obtain ⟨_, hmT, _, hmSPT, hmPiPT, hmRhoPT, _, hS, hPi, hRho, _⟩ := hlayout
  have hpay := sgPayload_le_total addr w f R
  have hidx_lt : j.val * t + p.val < d * t := sg_idx_lt_dt j p
  have hjt_le : j.val * t ≤ d * t := by omega
  have hSPT_lt : sgSPTAddr addr + j.val < sgPayloadAddr addr t d := by
    have := j.isLt
    rw [sgPayloadAddr_eq, sgRMQPTAddr_eq, sgRhoPTAddr_eq, sgPiPTAddr_eq]; omega
  have hPiPT_lt : sgPiPTAddr addr d + (j.val * t + p.val) < sgPayloadAddr addr t d := by
    rw [sgPayloadAddr_eq, sgRMQPTAddr_eq, sgRhoPTAddr_eq]; omega
  have hRhoPT_lt : sgRhoPTAddr addr t d + (j.val * t + p.val) < sgPayloadAddr addr t d := by
    rw [sgPayloadAddr_eq, sgRMQPTAddr_eq]; omega
  have hfit_le : ∀ z, z ≤ addr + succinctGraphWords w f R + 64 → Fits w z := fun z hz ↦
    lt_of_le_of_lt hz hfitTot
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := hfit_le 1 (by omega)
  have hf3 : Fits w 3 := hfit_le 3 (by omega)
  have hf4 : Fits w 4 := hfit_le 4 (by omega)
  have hf5 : Fits w 5 := hfit_le 5 (by omega)
  have hfa1 : Fits w (addr + 1) := hfit_le _ (by omega)
  have hfa3 : Fits w (addr + 3) := hfit_le _ (by omega)
  have hfa4 : Fits w (addr + 4) := hfit_le _ (by omega)
  have hfa5 : Fits w (addr + 5) := hfit_le _ (by omega)
  have hfSPTj : Fits w (sgSPTAddr addr + j.val) := hfit_le _ (by omega)
  have hfPiPTi : Fits w (sgPiPTAddr addr d + (j.val * t + p.val)) := hfit_le _ (by omega)
  have hfRhoPTi : Fits w (sgRhoPTAddr addr t d + (j.val * t + p.val)) := hfit_le _ (by omega)
  have hfjt : Fits w (j.val * t) := lt_of_le_of_lt (by omega) hfitDT
  have hfidx : Fits w (j.val * t + p.val) := lt_of_le_of_lt (by omega) hfitDT
  have hf2p : Fits w (p.val + p.val) := lt_of_le_of_lt (by have := p.isLt; omega) hfit2T
  have hf2p1 : Fits w (p.val + p.val + 1) := lt_of_le_of_lt (by have := p.isLt; omega) hfit2T
  obtain ⟨hmSAddr, hSAt⟩ := hS j
  obtain ⟨hmPiAddr, hPiAt⟩ := hPi j p
  obtain ⟨hmRhoAddr, hRhoAt⟩ := hRho j p
  let idx := j.val * t + p.val
  let sAddr := sgSAddr addr w R j.val
  unfold decodeIntervalCode
  -- Step 1: `init`
  have hinit : ∃ u1, ExecWithin w (open DecReg in ram[
      rZero ← #0; rOne ← #1;
      t1 ← base + rOne; rT ← *t1;
      t1 ← #3; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rJ; rSAddr ← *t1;
      rIdx ← rJ * rT; rIdx ← rIdx + rP]) x u1 11 ∧
      u1.regs DecReg.base = addr ∧ u1.regs DecReg.rV = v.val ∧
      u1.regs DecReg.rP = p.val ∧ u1.regs DecReg.rJ = j.val ∧
      u1.regs DecReg.rZero = 0 ∧ u1.regs DecReg.rOne = 1 ∧
      u1.regs DecReg.rSAddr = sAddr ∧ u1.regs DecReg.rIdx = idx ∧ u1.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hbase, hv, hp, hj, hmT, hmSPT, hmSAddr, hf0, hf1, hf3, hfa1, hfa3,
      hfSPTj, hfjt, hfidx]
    wram_simp [hbase, hv, hp, hj, hmT, hmSPT, hmSAddr, idx, sAddr]
  rcases hinit with ⟨u1, hu1, h1b, h1v, h1p, h1j, h1z, h1o, h1s, h1i, h1m⟩
  -- Step 2: `leftRank` (`rRank = (tdLeftPerm R p j v).val`)
  have hleftRank : ∃ u2, ExecWithin w (open DecReg in
      .branch (.eq rIdx rZero) (ram[rRank ← rV])
        ((ram[t1 ← #4; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rIdx;
          pfBase ← *t1; pfIdx ← rV]).seq <|
        (permFwdCode.rename permMap).seq (ram[rRank ← pfOut]))) u1 u2 40 ∧
      u2.regs DecReg.base = addr ∧ u2.regs DecReg.rV = v.val ∧
      u2.regs DecReg.rP = p.val ∧ u2.regs DecReg.rJ = j.val ∧
      u2.regs DecReg.rOne = 1 ∧ u2.regs DecReg.rSAddr = sAddr ∧
      u2.regs DecReg.rIdx = idx ∧ u2.regs DecReg.rRank = (tdLeftPerm R p j v).val ∧
      u2.mem = x.mem := by
    by_cases h0 : idx = 0
    · have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
      have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 p)
      have h0' : j.val * t + p.val = 0 := h0
      have hp0_val : p.val = 0 := by omega
      have hj0_val : j.val = 0 := by
        have hmul : j.val * t = 0 := by omega
        rcases Nat.mul_eq_zero.mp hmul with h | h
        · exact h
        · omega
      have hj0 : j = ⟨0, hd0⟩ := Fin.ext hj0_val
      have hp0 : p = ⟨0, ht0⟩ := Fin.ext hp0_val
      have hperm_id : (tdLeftPerm R p j v).val = v.val := by
        have hpeq : tdLeftPerm R p j = tdLeftPerm R ⟨0, ht0⟩ ⟨0, hd0⟩ := by rw [hp0, hj0]
        rw [hpeq, tdLeftPerm_zero_zero]; rfl
      have hcopy : ∃ u2,
          ExecWithin w (open DecReg in (ram[rRank ← rV] : Code .standard 76)) u1 u2 1 ∧
          u2.regs DecReg.base = addr ∧ u2.regs DecReg.rV = v.val ∧
          u2.regs DecReg.rP = p.val ∧ u2.regs DecReg.rJ = j.val ∧
          u2.regs DecReg.rOne = 1 ∧ u2.regs DecReg.rSAddr = sAddr ∧
          u2.regs DecReg.rIdx = idx ∧ u2.regs DecReg.rRank = v.val ∧ u2.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h1v]
        wram_simp [h1b, h1v, h1p, h1j, h1o, h1s, h1i, h1m]
      rcases hcopy with ⟨u2, hu2, h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r, h2m⟩
      exact ⟨u2, (hu2.branch_pos (cond := .eq DecReg.rIdx DecReg.rZero)
          (by change u1.regs DecReg.rIdx = u1.regs DecReg.rZero; rw [h1i, h1z, h0])).mono
          (by omega), h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r.trans hperm_id.symm, h2m⟩
    · have hprep : ∃ u1a, ExecWithin w (open DecReg in (ram[
          t1 ← #4; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rIdx;
          pfBase ← *t1; pfIdx ← rV] : Code .standard 76)) u1 u1a 6 ∧
          u1a.regs DecReg.base = addr ∧ u1a.regs DecReg.rV = v.val ∧
          u1a.regs DecReg.rP = p.val ∧ u1a.regs DecReg.rJ = j.val ∧
          u1a.regs DecReg.rOne = 1 ∧ u1a.regs DecReg.rSAddr = sAddr ∧
          u1a.regs DecReg.rIdx = idx ∧ u1a.regs DecReg.pfBase = sgPiAddr addr w f R idx ∧
          u1a.regs DecReg.pfIdx = v.val ∧ u1a.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [h1b, h1v, h1i, h1m, hmPiPT, hmPiAddr, hf4, hfa4, hfPiPTi]
        wram_simp [h1b, h1v, h1p, h1j, h1o, h1s, h1i, h1m, hmPiPT, hmPiAddr, idx]
      rcases hprep with ⟨u1a, hu1a, hab, hav, hap, haj, hao, has, hai, hapb, hapi, ham⟩
      have hfitPi := hPiFit j p h0
      have hfitFwd : Fits w (sgPiAddr addr w f R idx +
          (buildPermData (tdLeftPerm R p j) f).arrBits.length + 16) := by
        dsimp only [idx] at hfitPi ⊢
        exact lt_of_le_of_lt (by clear * -; omega) hfitPi
      rcases permFwdCode_exec (by omega) hfitFwd hbwN v.isLt (ham ▸ hPiAt h0)
          (x := u1a.comap DecReg.permMap) hapb hapi with ⟨w1, hw1, hw1o, _, _, hw1m⟩
      set u1b := w1.extend DecReg.permMap u1a
      have hu1b : ExecWithin w (permFwdCode.rename DecReg.permMap) u1a u1b 30 :=
        hw1.rename DecReg.permMap_inj
      have hk : ∀ r : Fin 76, r.val < 16 → u1b.regs r = u1a.regs r :=
        extend_lt (fun _ ↦ by dsimp [DecReg.permMap]; omega) w1 u1a
      have hb_out : u1b.regs DecReg.pfOut = (tdLeftPerm R p j v).val := by
        change Function.extend DecReg.permMap w1.regs u1a.regs (DecReg.permMap PermFwdReg.out) = _
        rw [DecReg.permMap_inj.extend_apply, hw1o]
      have hb_m : u1b.mem = x.mem := hw1m.trans ham
      have hfin : ∃ u2, ExecWithin w (open DecReg in (ram[rRank ← pfOut] : Code .standard 76))
          u1b u2 1 ∧ u2.regs DecReg.base = addr ∧ u2.regs DecReg.rV = v.val ∧
          u2.regs DecReg.rP = p.val ∧ u2.regs DecReg.rJ = j.val ∧
          u2.regs DecReg.rOne = 1 ∧ u2.regs DecReg.rSAddr = sAddr ∧
          u2.regs DecReg.rIdx = idx ∧ u2.regs DecReg.rRank = (tdLeftPerm R p j v).val ∧
          u2.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [hb_out]
        wram_simp [hb_out, (hk _ (by decide)).trans hab, (hk _ (by decide)).trans hav,
          (hk _ (by decide)).trans hap, (hk _ (by decide)).trans haj,
          (hk _ (by decide)).trans hao, (hk _ (by decide)).trans has,
          (hk _ (by decide)).trans hai, hb_m]
      rcases hfin with ⟨u2, hu2, h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r, h2m⟩
      exact ⟨u2, ((hu1a.seq (hu1b.seq hu2)).branch_neg (cond := .eq DecReg.rIdx DecReg.rZero)
          (by change u1.regs DecReg.rIdx ≠ u1.regs DecReg.rZero; rw [h1i, h1z]; exact h0)).mono
          (by omega), h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r, h2m⟩
  rcases hleftRank with ⟨u2, hu2, h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r, h2m⟩
  -- Step 3: `leftSel` (`outL = (R.left v p j).val`)
  have hleftPrep : ∃ u2a, ExecWithin w (open DecReg in (ram[
      rSym ← rP + rP; rsBase ← rSAddr; rsArg1 ← rSym; rsArg2 ← rRank] : Code .standard 76))
      u2 u2a 4 ∧ u2a.regs DecReg.base = addr ∧ u2a.regs DecReg.rV = v.val ∧
      u2a.regs DecReg.rP = p.val ∧ u2a.regs DecReg.rJ = j.val ∧ u2a.regs DecReg.rOne = 1 ∧
      u2a.regs DecReg.rSAddr = sAddr ∧ u2a.regs DecReg.rIdx = idx ∧
      u2a.regs DecReg.rsBase = sAddr ∧ u2a.regs DecReg.rsArg1 = 2 * p.val ∧
      u2a.regs DecReg.rsArg2 = (tdLeftPerm R p j v).val ∧ u2a.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h2p, h2s, h2r, hf2p]
    have hpp : p.val + p.val = 2 * p.val := by omega
    wram_simp [h2b, h2v, h2p, h2j, h2o, h2s, h2i, h2r, h2m, hpp]
  rcases hleftPrep with ⟨u2a, hu2a, h2ab, h2av, h2ap, h2aj, h2ao, h2as, h2ai, h2arsb, h2ars1,
    h2ars2, h2am⟩
  rcases rsSelectCode_exec (hRSFit j) (by have := p.isLt; omega)
      (by rw [tdString_count_even]; exact (tdLeftPerm R p j v).isLt) (h2am ▸ hSAt)
      (x := u2a.comap DecReg.rsMap) h2arsb h2ars1 h2ars2 with ⟨w2, hw2, hw2o, _, _, _, hw2m⟩
  set u2b := w2.extend DecReg.rsMap u2a
  have hu2b : ExecWithin w (rsSelectCode.rename DecReg.rsMap) u2a u2b 72000 :=
    hw2.rename DecReg.rsMap_inj
  have hk2 : ∀ r : Fin 76, r.val < 16 → u2b.regs r = u2a.regs r :=
    extend_lt (fun _ ↦ by dsimp [DecReg.rsMap]; omega) w2 u2a
  have h2bo : u2b.regs DecReg.rsOut = (R.left v p j).val := by
    change Function.extend DecReg.rsMap w2.regs u2a.regs (DecReg.rsMap RSReg.out) = _
    rw [DecReg.rsMap_inj.extend_apply, hw2o, strSelect_tdLeftPerm]
  have h2bm : u2b.mem = x.mem := hw2m.trans h2am
  have hleftFin : ∃ u3, ExecWithin w (open DecReg in (ram[outL ← rsOut] : Code .standard 76))
      u2b u3 1 ∧ u3.regs DecReg.outL = (R.left v p j).val ∧
      u3.regs DecReg.base = addr ∧ u3.regs DecReg.rV = v.val ∧
      u3.regs DecReg.rP = p.val ∧ u3.regs DecReg.rJ = j.val ∧
      u3.regs DecReg.rOne = 1 ∧ u3.regs DecReg.rSAddr = sAddr ∧
      u3.regs DecReg.rIdx = idx ∧ u3.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h2bo]
    wram_simp [h2bo, (hk2 _ (by decide)).trans h2ab, (hk2 _ (by decide)).trans h2av,
      (hk2 _ (by decide)).trans h2ap, (hk2 _ (by decide)).trans h2aj,
      (hk2 _ (by decide)).trans h2ao, (hk2 _ (by decide)).trans h2as,
      (hk2 _ (by decide)).trans h2ai, h2bm]
  rcases hleftFin with ⟨u3, hu3, h3L, h3b, h3v, h3p, h3j, h3o, h3s, h3i, h3m⟩
  -- Step 4: `rightRank` (`rRank = (tdRightPerm R p j v).val`)
  have hrightPrep : ∃ u3a, ExecWithin w (open DecReg in (ram[
      t1 ← #5; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rIdx;
      pfBase ← *t1; pfIdx ← rV] : Code .standard 76)) u3 u3a 6 ∧
      u3a.regs DecReg.outL = (R.left v p j).val ∧ u3a.regs DecReg.base = addr ∧
      u3a.regs DecReg.rV = v.val ∧ u3a.regs DecReg.rP = p.val ∧ u3a.regs DecReg.rJ = j.val ∧
      u3a.regs DecReg.rOne = 1 ∧ u3a.regs DecReg.rSAddr = sAddr ∧
      u3a.regs DecReg.pfBase = sgRhoAddr addr w f R idx ∧ u3a.regs DecReg.pfIdx = v.val ∧
      u3a.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h3b, h3v, h3i, h3m, hmRhoPT, hmRhoAddr, hf5, hfa5, hfRhoPTi]
    wram_simp [h3L, h3b, h3v, h3p, h3j, h3o, h3s, h3m, hmRhoPT, hmRhoAddr, idx]
  rcases hrightPrep with ⟨u3a, hu3a, h3aL, h3ab, h3av, h3ap, h3aj, h3ao, h3as, h3apb, h3api, h3am⟩
  have hfitRho : Fits w (sgRhoAddr addr w f R idx +
      (buildPermData (tdRightPerm R p j) f).arrBits.length + 16) := by
    have hR := hRhoFit j p
    dsimp only [idx] at hR ⊢
    exact lt_of_le_of_lt (by clear * -; omega) hR
  rcases permFwdCode_exec (by omega) hfitRho hbwN v.isLt (h3am ▸ hRhoAt)
      (x := u3a.comap DecReg.permMap) h3apb h3api with ⟨w3, hw3, hw3o, _, _, hw3m⟩
  set u3b := w3.extend DecReg.permMap u3a
  have hu3b : ExecWithin w (permFwdCode.rename DecReg.permMap) u3a u3b 30 :=
    hw3.rename DecReg.permMap_inj
  have hk3 : ∀ r : Fin 76, r.val < 16 → u3b.regs r = u3a.regs r :=
    extend_lt (fun _ ↦ by dsimp [DecReg.permMap]; omega) w3 u3a
  have h3bo : u3b.regs DecReg.pfOut = (tdRightPerm R p j v).val := by
    change Function.extend DecReg.permMap w3.regs u3a.regs (DecReg.permMap PermFwdReg.out) = _
    rw [DecReg.permMap_inj.extend_apply, hw3o]
  have h3bm : u3b.mem = x.mem := hw3m.trans h3am
  have hrightRankFin : ∃ u4, ExecWithin w (open DecReg in (ram[rRank ← pfOut] : Code .standard 76))
      u3b u4 1 ∧ u4.regs DecReg.outL = (R.left v p j).val ∧
      u4.regs DecReg.base = addr ∧ u4.regs DecReg.rV = v.val ∧
      u4.regs DecReg.rP = p.val ∧ u4.regs DecReg.rJ = j.val ∧
      u4.regs DecReg.rOne = 1 ∧ u4.regs DecReg.rSAddr = sAddr ∧
      u4.regs DecReg.rRank = (tdRightPerm R p j v).val ∧ u4.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h3bo]
    wram_simp [h3bo, (hk3 _ (by decide)).trans h3aL, (hk3 _ (by decide)).trans h3ab,
      (hk3 _ (by decide)).trans h3av, (hk3 _ (by decide)).trans h3ap,
      (hk3 _ (by decide)).trans h3aj, (hk3 _ (by decide)).trans h3ao,
      (hk3 _ (by decide)).trans h3as, h3bm]
  rcases hrightRankFin with ⟨u4, hu4, h4L, h4b, h4v, h4p, h4j, h4o, h4s, h4r, h4m⟩
  -- Step 5: `rightSel` (`outR = (R.right v p j).val`)
  have hrightSelPrep : ∃ u4a, ExecWithin w (open DecReg in (ram[
      rSym ← rP + rP; rSym ← rSym + rOne; rsBase ← rSAddr; rsArg1 ← rSym;
      rsArg2 ← rRank] : Code .standard 76)) u4 u4a 5 ∧
      u4a.regs DecReg.outL = (R.left v p j).val ∧ u4a.regs DecReg.base = addr ∧
      u4a.regs DecReg.rV = v.val ∧ u4a.regs DecReg.rP = p.val ∧ u4a.regs DecReg.rJ = j.val ∧
      u4a.regs DecReg.rsBase = sAddr ∧ u4a.regs DecReg.rsArg1 = 2 * p.val + 1 ∧
      u4a.regs DecReg.rsArg2 = (tdRightPerm R p j v).val ∧ u4a.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h4p, h4o, h4s, h4r, hf2p, hf2p1]
    have hpp : p.val + p.val + 1 = 2 * p.val + 1 := by omega
    wram_simp [h4L, h4b, h4v, h4p, h4j, h4s, h4r, h4m, hpp]
  rcases hrightSelPrep with ⟨u4a, hu4a, h4aL, h4ab, h4av, h4ap, h4aj, h4arsb, h4ars1, h4ars2, h4am⟩
  rcases rsSelectCode_exec (hRSFit j) (by have := p.isLt; omega)
      (by rw [tdString_count_odd]; exact (tdRightPerm R p j v).isLt) (h4am ▸ hSAt)
      (x := u4a.comap DecReg.rsMap) h4arsb h4ars1 h4ars2 with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
  set u4b := w4.extend DecReg.rsMap u4a
  have hu4b : ExecWithin w (rsSelectCode.rename DecReg.rsMap) u4a u4b 72000 :=
    hw4.rename DecReg.rsMap_inj
  have hk4 : ∀ r : Fin 76, r.val < 16 → u4b.regs r = u4a.regs r :=
    extend_lt (fun _ ↦ by dsimp [DecReg.rsMap]; omega) w4 u4a
  have h4bo : u4b.regs DecReg.rsOut = (R.right v p j).val := by
    change Function.extend DecReg.rsMap w4.regs u4a.regs (DecReg.rsMap RSReg.out) = _
    rw [DecReg.rsMap_inj.extend_apply, hw4o, strSelect_tdRightPerm]
  have h4bm : u4b.mem = x.mem := hw4m.trans h4am
  have hfin : ∃ y, ExecWithin w (open DecReg in (ram[outR ← rsOut] : Code .standard 76)) u4b y 1 ∧
      y.regs DecReg.outL = (R.left v p j).val ∧ y.regs DecReg.outR = (R.right v p j).val ∧
      y.regs DecReg.base = addr ∧ y.regs DecReg.rV = v.val ∧
      y.regs DecReg.rP = p.val ∧ y.regs DecReg.rJ = j.val ∧ y.mem = x.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h4bo]
    wram_simp [h4bo, (hk4 _ (by decide)).trans h4aL, (hk4 _ (by decide)).trans h4ab,
      (hk4 _ (by decide)).trans h4av, (hk4 _ (by decide)).trans h4ap,
      (hk4 _ (by decide)).trans h4aj, h4bm]
  rcases hfin with ⟨y, hy, hyL, hyR, hyb, hyv, hyp, hyj, hym⟩
  exact ⟨y, (hu1.seq (hu2.seq ((hu2a.seq (hu2b.seq hu3)).seq
      ((hu3a.seq (hu3b.seq hu4)).seq (hu4a.seq (hu4b.seq hy)))))).mono (by omega),
    hyL, hyR, hyb, hyv, hyp, hyj, hym⟩

/-! ### `O(d)` Box Intersection Test `checkBoxCode` -/

namespace CheckReg
/-- Base address register. -/ @[expose] def base : Fin 96 := 0
/-- First vertex input register. -/ @[expose] def rUIn : Fin 96 := 1
/-- Second vertex input register. -/ @[expose] def rVIn : Fin 96 := 2
/-- First box index register. -/ @[expose] def rP : Fin 96 := 3
/-- Second box index register. -/ @[expose] def rQ : Fin 96 := 4
/-- Intersection flag output register. -/ @[expose] def out : Fin 96 := 5
/-- Dimension `d` register. -/ @[expose] def rD : Fin 96 := 6
/-- Axis loop counter register. -/ @[expose] def rJ : Fin 96 := 7
/-- Left endpoint of `u` register. -/ @[expose] def lU : Fin 96 := 8
/-- Right endpoint of `u` register. -/ @[expose] def rU : Fin 96 := 9
/-- Left endpoint of `v` register. -/ @[expose] def lV : Fin 96 := 10
/-- Right endpoint of `v` register. -/ @[expose] def rV : Fin 96 := 11
/-- Constant one register. -/ @[expose] def rOne : Fin 96 := 12
/-- Temporary scratch register. -/ @[expose] def t1 : Fin 96 := 13
/-- `decodeInterval` register map. -/
@[expose] def decMap : Fin 76 → Fin 96 := fun k ↦ ⟨20 + k.val, by omega⟩
theorem decMap_inj : Function.Injective decMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [decMap] at this; omega
/-- Callee decode base register. -/ @[expose] def dBase : Fin 96 := decMap DecReg.base
/-- Callee decode vertex register. -/ @[expose] def dV : Fin 96 := decMap DecReg.rV
/-- Callee decode box register. -/ @[expose] def dP : Fin 96 := decMap DecReg.rP
/-- Callee decode axis register. -/ @[expose] def dJ : Fin 96 := decMap DecReg.rJ
/-- Callee decode left output register. -/ @[expose] def dOutL : Fin 96 := decMap DecReg.outL
/-- Callee decode right output register. -/ @[expose] def dOutR : Fin 96 := decMap DecReg.outR
end CheckReg

/-- Fixed `O(d)`-time (`≤ 291,000 * d + 20` instructions) Word-RAM program testing
`R.boxIntersects u p v q`. -/
def checkBoxCode : Code .standard 96 :=
  open CheckReg in
  let init : Code .standard 96 := ram[
    t1 ← #2; t1 ← base + t1; rD ← *t1;
    rJ ← #0; rOne ← #1; out ← #1]
  let body : Code .standard 96 :=
    (ram[dBase ← base; dV ← rUIn; dP ← rP; dJ ← rJ]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn; dP ← rQ; dJ ← rJ]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lV ← dOutL; rV ← dOutR]).seq <|
    (Code.branch (.lt rU lV) (ram[out ← #0]) (noopCode out)).seq <|
    (Code.branch (.lt rV lU) (ram[out ← #0]) (noopCode out)).seq <|
    (ram[rJ ← rJ + rOne])
  init.seq (.loop (.lt rJ rD) body)

/-- `checkBoxCode` decides `R.boxIntersects u p v q` in at most `291,000 * d + 20` (`O(d)`)
Word-RAM instructions without modifying memory or input registers. -/
theorem checkBoxCode_exec {n t d addr w f : ℕ} {R : IntTDRep n t d} {x : Data 96}
    (u v : Fin n) (p q : Fin t)
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs CheckReg.base = addr) (hu : x.regs CheckReg.rUIn = u.val)
    (hv : x.regs CheckReg.rVIn = v.val) (hp : x.regs CheckReg.rP = p.val)
    (hq : x.regs CheckReg.rQ = q.val) :
    ∃ y, ExecWithin w checkBoxCode x y (291000 * d + 20) ∧
      (y.regs CheckReg.out = 1 ↔ R.boxIntersects u p v q) ∧
      (y.regs CheckReg.out = 0 ∨ y.regs CheckReg.out = 1) ∧
      y.regs CheckReg.base = addr ∧ y.regs CheckReg.rUIn = u.val ∧
      y.regs CheckReg.rVIn = v.val ∧ y.regs CheckReg.rP = p.val ∧
      y.regs CheckReg.rQ = q.val ∧ y.mem = x.mem := by
  classical
  have ⟨hw5, hfitTot, _, _, _, _, hfitD, _, _, _, _, _, _, _⟩ := hfits
  have ⟨_, _, hmD, _, _, _, _, _, _, _, _⟩ := hlayout
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega) hfitTot
  have hf2 : Fits w 2 := lt_of_le_of_lt (by omega) hfitTot
  have hfa2 : Fits w (addr + 2) := lt_of_le_of_lt (by omega) hfitTot
  unfold checkBoxCode
  set body : Code .standard 96 := open CheckReg in
    (ram[dBase ← base; dV ← rUIn; dP ← rP; dJ ← rJ]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn; dP ← rQ; dJ ← rJ]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lV ← dOutL; rV ← dOutR]).seq <|
    (Code.branch (.lt rU lV) (ram[out ← #0]) (noopCode out)).seq <|
    (Code.branch (.lt rV lU) (ram[out ← #0]) (noopCode out)).seq <|
    (ram[rJ ← rJ + rOne])
  have hinit : ∃ s0, ExecWithin w (open CheckReg in (ram[
      t1 ← #2; t1 ← base + t1; rD ← *t1;
      rJ ← #0; rOne ← #1; out ← #1] : Code .standard 96)) x s0 6 ∧
      s0.regs CheckReg.base = addr ∧ s0.regs CheckReg.rUIn = u.val ∧
      s0.regs CheckReg.rVIn = v.val ∧ s0.regs CheckReg.rP = p.val ∧
      s0.regs CheckReg.rQ = q.val ∧ s0.regs CheckReg.rD = d ∧
      s0.regs CheckReg.rJ = 0 ∧ s0.regs CheckReg.rOne = 1 ∧
      s0.regs CheckReg.out = 1 ∧ s0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hbase, hmD, hf0, hf1, hf2, hfa2]
    wram_simp [hbase, hu, hv, hp, hq, hmD]
  rcases hinit with ⟨s0, hs0, h0b, h0u, h0v, h0p, h0q, h0D, h0J, h0o, h0out, h0m⟩
  have hstep : ∀ (j : Fin d) (cur : Data 96) (acc : Bool),
      cur.regs CheckReg.base = addr → cur.regs CheckReg.rUIn = u.val →
      cur.regs CheckReg.rVIn = v.val → cur.regs CheckReg.rP = p.val →
      cur.regs CheckReg.rQ = q.val → cur.regs CheckReg.rD = d →
      cur.regs CheckReg.rJ = j.val → cur.regs CheckReg.rOne = 1 →
      cur.regs CheckReg.out = (if acc then 1 else 0) → cur.mem = x.mem →
      ∃ nxt, ExecWithin w body cur nxt 290500 ∧
        nxt.regs CheckReg.base = addr ∧ nxt.regs CheckReg.rUIn = u.val ∧
        nxt.regs CheckReg.rVIn = v.val ∧ nxt.regs CheckReg.rP = p.val ∧
        nxt.regs CheckReg.rQ = q.val ∧ nxt.regs CheckReg.rD = d ∧
        nxt.regs CheckReg.rJ = j.val + 1 ∧ nxt.regs CheckReg.rOne = 1 ∧
        nxt.regs CheckReg.out = (if (acc && decide (R.axisIntersects u p v q j)) then 1 else 0) ∧
        nxt.mem = x.mem := by
    intro j cur acc hcb hcu hcv hcp hcq hcD hcJ hco hcout hcm
    have hfJ1 : Fits w (j.val + 1) := lt_of_le_of_lt (by have := j.isLt; omega) hfitD
    have hp1 : ∃ z1, ExecWithin w (open CheckReg in (ram[
        dBase ← base; dV ← rUIn; dP ← rP; dJ ← rJ] : Code .standard 96)) cur z1 4 ∧
        z1.regs CheckReg.base = addr ∧ z1.regs CheckReg.rUIn = u.val ∧
        z1.regs CheckReg.rVIn = v.val ∧ z1.regs CheckReg.rP = p.val ∧
        z1.regs CheckReg.rQ = q.val ∧ z1.regs CheckReg.rD = d ∧
        z1.regs CheckReg.rJ = j.val ∧ z1.regs CheckReg.rOne = 1 ∧
        z1.regs CheckReg.out = (if acc then 1 else 0) ∧
        z1.regs CheckReg.dBase = addr ∧ z1.regs CheckReg.dV = u.val ∧
        z1.regs CheckReg.dP = p.val ∧ z1.regs CheckReg.dJ = j.val ∧ z1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hcb, hcu, hcp, hcJ]
      wram_simp [hcb, hcu, hcv, hcp, hcq, hcD, hcJ, hco, hcout, hcm]
    rcases hp1 with ⟨z1, hz1, h1b, h1u, h1v, h1p, h1q, h1D, h1J, h1o, h1out,
      h1db, h1dv, h1dp, h1dj, h1m⟩
    rcases decodeIntervalCode_exec u p j hfits (h1m ▸ hlayout)
        (x := z1.comap CheckReg.decMap) h1db h1dv h1dp h1dj with
      ⟨w1, hw1, hw1L, hw1R, _, _, _, _, hw1m⟩
    set z2 := w1.extend CheckReg.decMap z1
    have hz2 : ExecWithin w (decodeIntervalCode.rename CheckReg.decMap) z1 z2 145000 :=
      hw1.rename CheckReg.decMap_inj
    have hk1 : ∀ r : Fin 96, r.val < 20 → z2.regs r = z1.regs r :=
      extend_lt (fun _ ↦ by dsimp [CheckReg.decMap]; omega) w1 z1
    have h2L : z2.regs CheckReg.dOutL = (R.left u p j).val := by
      change Function.extend CheckReg.decMap w1.regs z1.regs (CheckReg.decMap DecReg.outL) = _
      rw [CheckReg.decMap_inj.extend_apply, hw1L]
    have h2R : z2.regs CheckReg.dOutR = (R.right u p j).val := by
      change Function.extend CheckReg.decMap w1.regs z1.regs (CheckReg.decMap DecReg.outR) = _
      rw [CheckReg.decMap_inj.extend_apply, hw1R]
    have h2m : z2.mem = x.mem := hw1m.trans h1m
    have hp2 : ∃ z3, ExecWithin w (open CheckReg in (ram[
        lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn; dP ← rQ; dJ ← rJ] : Code .standard 96))
        z2 z3 6 ∧ z3.regs CheckReg.base = addr ∧ z3.regs CheckReg.rUIn = u.val ∧
        z3.regs CheckReg.rVIn = v.val ∧ z3.regs CheckReg.rP = p.val ∧
        z3.regs CheckReg.rQ = q.val ∧ z3.regs CheckReg.rD = d ∧
        z3.regs CheckReg.rJ = j.val ∧ z3.regs CheckReg.rOne = 1 ∧
        z3.regs CheckReg.out = (if acc then 1 else 0) ∧
        z3.regs CheckReg.lU = (R.left u p j).val ∧ z3.regs CheckReg.rU = (R.right u p j).val ∧
        z3.regs CheckReg.dBase = addr ∧ z3.regs CheckReg.dV = v.val ∧
        z3.regs CheckReg.dP = q.val ∧ z3.regs CheckReg.dJ = j.val ∧ z3.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [h2L, h2R, (hk1 _ (by decide)).trans h1b, (hk1 _ (by decide)).trans h1v,
        (hk1 _ (by decide)).trans h1q, (hk1 _ (by decide)).trans h1J]
      wram_simp [h2L, h2R, (hk1 _ (by decide)).trans h1b, (hk1 _ (by decide)).trans h1u,
        (hk1 _ (by decide)).trans h1v, (hk1 _ (by decide)).trans h1p,
        (hk1 _ (by decide)).trans h1q, (hk1 _ (by decide)).trans h1D,
        (hk1 _ (by decide)).trans h1J, (hk1 _ (by decide)).trans h1o,
        (hk1 _ (by decide)).trans h1out, h2m]
    rcases hp2 with ⟨z3, hz3, h3b, h3u, h3v, h3p, h3q, h3D, h3J, h3o, h3out,
      h3lU, h3rU, h3db, h3dv, h3dp, h3dj, h3m⟩
    rcases decodeIntervalCode_exec v q j hfits (h3m ▸ hlayout)
        (x := z3.comap CheckReg.decMap) h3db h3dv h3dp h3dj with
      ⟨w2, hw2, hw2L, hw2R, _, _, _, _, hw2m⟩
    set z4 := w2.extend CheckReg.decMap z3
    have hz4 : ExecWithin w (decodeIntervalCode.rename CheckReg.decMap) z3 z4 145000 :=
      hw2.rename CheckReg.decMap_inj
    have hk2 : ∀ r : Fin 96, r.val < 20 → z4.regs r = z3.regs r :=
      extend_lt (fun _ ↦ by dsimp [CheckReg.decMap]; omega) w2 z3
    have h4L : z4.regs CheckReg.dOutL = (R.left v q j).val := by
      change Function.extend CheckReg.decMap w2.regs z3.regs (CheckReg.decMap DecReg.outL) = _
      rw [CheckReg.decMap_inj.extend_apply, hw2L]
    have h4R : z4.regs CheckReg.dOutR = (R.right v q j).val := by
      change Function.extend CheckReg.decMap w2.regs z3.regs (CheckReg.decMap DecReg.outR) = _
      rw [CheckReg.decMap_inj.extend_apply, hw2R]
    have h4m : z4.mem = x.mem := hw2m.trans h3m
    have hp3 : ∃ z5,
        ExecWithin w (open CheckReg in (ram[lV ← dOutL; rV ← dOutR] : Code .standard 96))
        z4 z5 2 ∧ z5.regs CheckReg.base = addr ∧ z5.regs CheckReg.rUIn = u.val ∧
        z5.regs CheckReg.rVIn = v.val ∧ z5.regs CheckReg.rP = p.val ∧
        z5.regs CheckReg.rQ = q.val ∧ z5.regs CheckReg.rD = d ∧
        z5.regs CheckReg.rJ = j.val ∧ z5.regs CheckReg.rOne = 1 ∧
        z5.regs CheckReg.out = (if acc then 1 else 0) ∧
        z5.regs CheckReg.lU = (R.left u p j).val ∧ z5.regs CheckReg.rU = (R.right u p j).val ∧
        z5.regs CheckReg.lV = (R.left v q j).val ∧ z5.regs CheckReg.rV = (R.right v q j).val ∧
        z5.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h4L, h4R]
      wram_simp [h4L, h4R, (hk2 _ (by decide)).trans h3b, (hk2 _ (by decide)).trans h3u,
        (hk2 _ (by decide)).trans h3v, (hk2 _ (by decide)).trans h3p,
        (hk2 _ (by decide)).trans h3q, (hk2 _ (by decide)).trans h3D,
        (hk2 _ (by decide)).trans h3J, (hk2 _ (by decide)).trans h3o,
        (hk2 _ (by decide)).trans h3out, (hk2 _ (by decide)).trans h3lU,
        (hk2 _ (by decide)).trans h3rU, h4m]
    rcases hp3 with ⟨z5, hz5, h5b, h5u, h5v, h5p, h5q, h5D, h5J, h5o, h5out,
      h5lU, h5rU, h5lV, h5rV, h5m⟩
    have hbr1 : ∃ z6, ExecWithin w (open CheckReg in
        (Code.branch (.lt rU lV) (ram[out ← #0]) (noopCode out) : Code .standard 96)) z5 z6 3 ∧
        z6.regs CheckReg.base = addr ∧ z6.regs CheckReg.rUIn = u.val ∧
        z6.regs CheckReg.rVIn = v.val ∧ z6.regs CheckReg.rP = p.val ∧
        z6.regs CheckReg.rQ = q.val ∧ z6.regs CheckReg.rD = d ∧
        z6.regs CheckReg.rJ = j.val ∧ z6.regs CheckReg.rOne = 1 ∧
        z6.regs CheckReg.lU = (R.left u p j).val ∧ z6.regs CheckReg.rV = (R.right v q j).val ∧
        z6.regs CheckReg.out =
          (if (acc && decide ((R.left v q j).val ≤ (R.right u p j).val)) then 1 else 0) ∧
        z6.mem = x.mem := by
      by_cases hc : (R.right u p j).val < (R.left v q j).val
      · have hset : ∃ z6, ExecWithin w (open CheckReg in (ram[out ← #0] : Code .standard 96))
            z5 z6 1 ∧ z6.regs CheckReg.base = addr ∧ z6.regs CheckReg.rUIn = u.val ∧
            z6.regs CheckReg.rVIn = v.val ∧ z6.regs CheckReg.rP = p.val ∧
            z6.regs CheckReg.rQ = q.val ∧ z6.regs CheckReg.rD = d ∧
            z6.regs CheckReg.rJ = j.val ∧ z6.regs CheckReg.rOne = 1 ∧
            z6.regs CheckReg.lU = (R.left u p j).val ∧ z6.regs CheckReg.rV = (R.right v q j).val ∧
            z6.regs CheckReg.out = 0 ∧ z6.mem = x.mem := by
          refine WP.exists_execWithin ?_; wram_exec [hf0]
          wram_simp [h5b, h5u, h5v, h5p, h5q, h5D, h5J, h5o, h5lU, h5rV, h5m]
        rcases hset with ⟨z6, hz6, h6b, h6u, h6v, h6p, h6q, h6D, h6J, h6o, h6lU, h6rV, h6out, h6m⟩
        refine ⟨z6, (hz6.branch_pos (cond := .lt CheckReg.rU CheckReg.lV)
          (by change z5.regs _ < z5.regs _; rw [h5rU, h5lV]; exact hc)).mono (by omega),
          h6b, h6u, h6v, h6p, h6q, h6D, h6J, h6o, h6lU, h6rV, ?_, h6m⟩
        have hnot : ¬ (R.left v q j).val ≤ (R.right u p j).val := by omega
        simp [hnot, h6out]
      · refine ⟨z5, (execWithin_noop.branch_neg (cond := .lt CheckReg.rU CheckReg.lV)
          (by change ¬ z5.regs _ < z5.regs _; rw [h5rU, h5lV]; exact hc)).mono (by omega),
          h5b, h5u, h5v, h5p, h5q, h5D, h5J, h5o, h5lU, h5rV, ?_, h5m⟩
        have hle : (R.left v q j).val ≤ (R.right u p j).val := by omega
        simp [hle, h5out]
    rcases hbr1 with ⟨z6, hz6, h6b, h6u, h6v, h6p, h6q, h6D, h6J, h6o, h6lU, h6rV, h6out, h6m⟩
    have hbr2 : ∃ z7, ExecWithin w (open CheckReg in
        (Code.branch (.lt rV lU) (ram[out ← #0]) (noopCode out) : Code .standard 96)) z6 z7 3 ∧
        z7.regs CheckReg.base = addr ∧ z7.regs CheckReg.rUIn = u.val ∧
        z7.regs CheckReg.rVIn = v.val ∧ z7.regs CheckReg.rP = p.val ∧
        z7.regs CheckReg.rQ = q.val ∧ z7.regs CheckReg.rD = d ∧
        z7.regs CheckReg.rJ = j.val ∧ z7.regs CheckReg.rOne = 1 ∧
        z7.regs CheckReg.out =
          (if (acc && decide (R.axisIntersects u p v q j)) then 1 else 0) ∧
        z7.mem = x.mem := by
      by_cases hc : (R.right v q j).val < (R.left u p j).val
      · have hset : ∃ z7, ExecWithin w (open CheckReg in (ram[out ← #0] : Code .standard 96))
            z6 z7 1 ∧ z7.regs CheckReg.base = addr ∧ z7.regs CheckReg.rUIn = u.val ∧
            z7.regs CheckReg.rVIn = v.val ∧ z7.regs CheckReg.rP = p.val ∧
            z7.regs CheckReg.rQ = q.val ∧ z7.regs CheckReg.rD = d ∧
            z7.regs CheckReg.rJ = j.val ∧ z7.regs CheckReg.rOne = 1 ∧
            z7.regs CheckReg.out = 0 ∧ z7.mem = x.mem := by
          refine WP.exists_execWithin ?_; wram_exec [hf0]
          wram_simp [h6b, h6u, h6v, h6p, h6q, h6D, h6J, h6o, h6m]
        rcases hset with ⟨z7, hz7, h7b, h7u, h7v, h7p, h7q, h7D, h7J, h7o, h7out, h7m⟩
        refine ⟨z7, (hz7.branch_pos (cond := .lt CheckReg.rV CheckReg.lU)
          (by change z6.regs _ < z6.regs _; rw [h6rV, h6lU]; exact hc)).mono (by omega),
          h7b, h7u, h7v, h7p, h7q, h7D, h7J, h7o, ?_, h7m⟩
        have hnot : ¬ R.axisIntersects u p v q j := by rw [R.axisIntersects_iff]; omega
        simp [hnot, h7out]
      · refine ⟨z6, (execWithin_noop.branch_neg (cond := .lt CheckReg.rV CheckReg.lU)
          (by change ¬ z6.regs _ < z6.regs _; rw [h6rV, h6lU]; exact hc)).mono (by omega),
          h6b, h6u, h6v, h6p, h6q, h6D, h6J, h6o, ?_, h6m⟩
        have hle : (R.left u p j).val ≤ (R.right v q j).val := by omega
        have heq_dec : decide (R.axisIntersects u p v q j) =
            decide ((R.left v q j).val ≤ (R.right u p j).val) := by
          by_cases h2 : (R.left v q j).val ≤ (R.right u p j).val
          · simp [R.axisIntersects_iff, hle, h2]
          · simp [R.axisIntersects_iff, h2]
        rw [heq_dec]; exact h6out
    rcases hbr2 with ⟨z7, hz7, h7b, h7u, h7v, h7p, h7q, h7D, h7J, h7o, h7out, h7m⟩
    have hinc : ∃ nxt, ExecWithin w (open CheckReg in (ram[rJ ← rJ + rOne] : Code .standard 96))
        z7 nxt 1 ∧ nxt.regs CheckReg.base = addr ∧ nxt.regs CheckReg.rUIn = u.val ∧
        nxt.regs CheckReg.rVIn = v.val ∧ nxt.regs CheckReg.rP = p.val ∧
        nxt.regs CheckReg.rQ = q.val ∧ nxt.regs CheckReg.rD = d ∧
        nxt.regs CheckReg.rJ = j.val + 1 ∧ nxt.regs CheckReg.rOne = 1 ∧
        nxt.regs CheckReg.out =
          (if (acc && decide (R.axisIntersects u p v q j)) then 1 else 0) ∧ nxt.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h7J, h7o, hfJ1]
      wram_simp [h7b, h7u, h7v, h7p, h7q, h7D, h7J, h7o, h7out, h7m]
    rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnv, hnp, hnq, hnD, hnJ, hno, hnout, hnm⟩
    exact ⟨nxt, (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (hz6.seq (hz7.seq hnxt))))))).mono
        (by omega), hnb, hnu, hnv, hnp, hnq, hnD, hnJ, hno, hnout, hnm⟩
  -- Loop induction on remaining axes `m = d - j0`.
  have hloop : ∀ (m j0 : ℕ) (cur : Data 96), m + j0 = d →
      cur.regs CheckReg.base = addr → cur.regs CheckReg.rUIn = u.val →
      cur.regs CheckReg.rVIn = v.val → cur.regs CheckReg.rP = p.val →
      cur.regs CheckReg.rQ = q.val → cur.regs CheckReg.rD = d →
      cur.regs CheckReg.rJ = j0 → cur.regs CheckReg.rOne = 1 →
      cur.regs CheckReg.out =
        (if (∀ j : Fin d, j.val < j0 → R.axisIntersects u p v q j) then 1 else 0) →
      cur.mem = x.mem →
      ∃ y, ExecWithin w (.loop (.lt CheckReg.rJ CheckReg.rD) body) cur y (291000 * m + 2) ∧
        y.regs CheckReg.out = (if R.boxIntersects u p v q then 1 else 0) ∧
        y.regs CheckReg.base = addr ∧ y.regs CheckReg.rUIn = u.val ∧
        y.regs CheckReg.rVIn = v.val ∧ y.regs CheckReg.rP = p.val ∧
        y.regs CheckReg.rQ = q.val ∧ y.mem = x.mem := by
    intro m
    induction m with
    | zero =>
      intro j0 cur hmj hcb hcu hcv hcp hcq hcD hcJ _ hcout hcm
      have hjd : j0 = d := by omega
      have hexit := ExecWithin.loop_exit (w := w) (cond := .lt CheckReg.rJ CheckReg.rD)
        (body := body) (by change ¬ cur.regs _ < cur.regs _; rw [hcJ, hcD]; omega)
      refine ⟨cur, hexit.mono (by omega), ?_, hcb, hcu, hcv, hcp, hcq, hcm⟩
      rw [hcout]; congr 1; apply propext
      rw [R.boxIntersects_iff]
      exact ⟨fun h j ↦ h j (by omega), fun h j _ ↦ h j⟩
    | succ m ih =>
      intro j0 cur hmj hcb hcu hcv hcp hcq hcD hcJ hco hcout hcm
      have hj0_lt : j0 < d := by omega
      set acc : Bool := decide (∀ j : Fin d, j.val < j0 → R.axisIntersects u p v q j)
      have hcout' : cur.regs CheckReg.out = (if acc then 1 else 0) := by
        rw [hcout]; by_cases h : ∀ j : Fin d, j.val < j0 → R.axisIntersects u p v q j <;>
          simp [acc, h]
      rcases hstep ⟨j0, hj0_lt⟩ cur acc hcb hcu hcv hcp hcq hcD hcJ hco hcout' hcm with
        ⟨nxt, hnxt, hnb, hnu, hnv, hnp, hnq, hnD, hnJ, hno, hnout, hnm⟩
      have hnout' : nxt.regs CheckReg.out =
          (if (∀ j : Fin d, j.val < j0 + 1 → R.axisIntersects u p v q j) then 1 else 0) := by
        rw [hnout]
        by_cases h1 : ∀ j : Fin d, j.val < j0 → R.axisIntersects u p v q j
        · by_cases h2 : R.axisIntersects u p v q ⟨j0, hj0_lt⟩
          · have hall : ∀ j : Fin d, j.val < j0 + 1 → R.axisIntersects u p v q j := fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact h1 j hlt
              · exact (Fin.ext heq : j = ⟨j0, hj0_lt⟩) ▸ h2
            have ha : acc = true := decide_eq_true h1
            have hb : decide (R.axisIntersects u p v q ⟨j0, hj0_lt⟩) = true := decide_eq_true h2
            simp only [ha, hb, Bool.and_self, ↓reduceIte]
            exact (ite_eq_left_iff.mpr fun h ↦ (h hall).elim).symm
          · have hnot : ¬ ∀ j : Fin d, j.val < j0 + 1 → R.axisIntersects u p v q j := fun h ↦
              h2 (h ⟨j0, hj0_lt⟩ (Nat.lt_succ_self j0))
            have hb : decide (R.axisIntersects u p v q ⟨j0, hj0_lt⟩) = false := decide_eq_false h2
            simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).symm
        · have hnot : ¬ ∀ j : Fin d, j.val < j0 + 1 → R.axisIntersects u p v q j := fun h ↦
            h1 (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
          have ha : acc = false := decide_eq_false h1
          simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).symm
      rcases ih (j0 + 1) nxt (by omega) hnb hnu hnv hnp hnq hnD hnJ hno hnout' hnm with
        ⟨y, hy, hyo, hyb, hyu, hyv, hyp, hyq, hym⟩
      have hiter := ExecWithin.loop_iter
        (by change cur.regs _ < cur.regs _; rw [hcJ, hcD]; omega) hnxt hy
      exact ⟨y, hiter.mono (by omega), hyo, hyb, hyu, hyv, hyp, hyq, hym⟩
  rcases hloop d 0 s0 (by omega) h0b h0u h0v h0p h0q h0D h0J h0o (by simp [h0out]) h0m with
    ⟨y, hy, hyo, hyb, hyu, hyv, hyp, hyq, hym⟩
  refine ⟨y, (hs0.seq hy).mono (by omega), ?_, ?_, hyb, hyu, hyv, hyp, hyq, hym⟩
  · rw [hyo]; split_ifs with h <;> simp [h]
  · rw [hyo]; split_ifs <;> simp

/-! ### `O(t * d)` Axis-1 Sweep Adjacency Program `adjSweepCode` -/

namespace AdjReg
/-- Base address register. -/ @[expose] def base : Fin 116 := 0
/-- First vertex input register. -/ @[expose] def rUIn : Fin 116 := 1
/-- Second vertex input register. -/ @[expose] def rVIn : Fin 116 := 2
/-- Adjacency flag output register. -/ @[expose] def out : Fin 116 := 3
/-- Box count `t` register. -/ @[expose] def rT : Fin 116 := 4
/-- Pointer `p` for `u` register. -/ @[expose] def rP : Fin 116 := 5
/-- Pointer `q` for `v` register. -/ @[expose] def rQ : Fin 116 := 6
/-- Loop active flag register. -/ @[expose] def run : Fin 116 := 7
/-- Constant zero register. -/ @[expose] def rZero : Fin 116 := 8
/-- Constant one register. -/ @[expose] def rOne : Fin 116 := 9
/-- Axis-1 left endpoint of `u`. -/ @[expose] def lU : Fin 116 := 10
/-- Axis-1 right endpoint of `u`. -/ @[expose] def rU : Fin 116 := 11
/-- Axis-1 left endpoint of `v`. -/ @[expose] def lV : Fin 116 := 12
/-- Axis-1 right endpoint of `v`. -/ @[expose] def rV : Fin 116 := 13
/-- Temporary scratch register. -/ @[expose] def t1 : Fin 116 := 14
/-- Current box-hit flag register. -/ @[expose] def hit : Fin 116 := 15
/-- `decodeInterval` register map. -/
@[expose] def decMap : Fin 76 → Fin 116 := fun k ↦ ⟨20 + k.val, by omega⟩
/-- `checkBox` register map. -/
@[expose] def chkMap : Fin 96 → Fin 116 := fun k ↦ ⟨20 + k.val, by omega⟩
theorem decMap_inj : Function.Injective decMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [decMap] at this; omega
theorem chkMap_inj : Function.Injective chkMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [chkMap] at this; omega
theorem chkMap_val (k : Fin 96) : (chkMap k).val = 20 + k.val := rfl
theorem base_ne_rUIn : base ≠ rUIn := by decide
theorem base_ne_rVIn : base ≠ rVIn := by decide
/-- Callee decode base register. -/ @[expose] def dBase : Fin 116 := decMap DecReg.base
/-- Callee decode vertex register. -/ @[expose] def dV : Fin 116 := decMap DecReg.rV
/-- Callee decode box register. -/ @[expose] def dP : Fin 116 := decMap DecReg.rP
/-- Callee decode axis register. -/ @[expose] def dJ : Fin 116 := decMap DecReg.rJ
/-- Callee decode left output. -/ @[expose] def dOutL : Fin 116 := decMap DecReg.outL
/-- Callee decode right output. -/ @[expose] def dOutR : Fin 116 := decMap DecReg.outR
/-- Callee checkBox base register. -/ @[expose] def cBase : Fin 116 := chkMap CheckReg.base
/-- Callee checkBox `u` register. -/ @[expose] def cU : Fin 116 := chkMap CheckReg.rUIn
/-- Callee checkBox `v` register. -/ @[expose] def cV : Fin 116 := chkMap CheckReg.rVIn
/-- Callee checkBox `p` register. -/ @[expose] def cP : Fin 116 := chkMap CheckReg.rP
/-- Callee checkBox `q` register. -/ @[expose] def cQ : Fin 116 := chkMap CheckReg.rQ
/-- Callee checkBox output register. -/ @[expose] def cOut : Fin 116 := chkMap CheckReg.out
end AdjReg

/-- Fixed `O(t * d)`-time Word-RAM `adj(u, v)` sweep program using right-endpoint advance
(`r^u_{p,1} < r^v_{q,1}`), sound for every axis-1-separated representation (`R.IsAxis1Separated`,
which holds automatically when `d = 1` or `t = 1`). -/
def adjSweepCode : Code .standard 116 :=
  open AdjReg in
  let init : Code .standard 116 := ram[
    rZero ← #0; rOne ← #1;
    t1 ← base + rOne; rT ← *t1;
    rP ← #0; rQ ← #0; out ← #0; run ← #1]
  let checkBoxBranch : Code .standard 116 :=
    (ram[cBase ← base; cU ← rUIn; cV ← rVIn; cP ← rP; cQ ← rQ]).seq <|
    (checkBoxCode.rename chkMap).seq <|
    (ram[hit ← cOut]).seq <|
    Code.branch (.lt rZero hit) (ram[out ← #1; run ← #0]) (noopCode out)
  let stepInner : Code .standard 116 :=
    (ram[dBase ← base; dV ← rUIn; dP ← rP; dJ ← rZero]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn; dP ← rQ; dJ ← rZero]).seq <|
    (decodeIntervalCode.rename decMap).seq <|
    (ram[lV ← dOutL; rV ← dOutR; hit ← #1]).seq <|
    ((Code.branch (.lt rU lV) (ram[hit ← #0]) (noopCode out)).seq
      (Code.branch (.lt rV lU) (ram[hit ← #0]) (noopCode out))).seq <|
    (Code.branch (.lt rZero hit) checkBoxBranch (noopCode out)).seq <|
    Code.branch (.lt rZero run)
      (Code.branch (.lt rU rV) (ram[rP ← rP + rOne]) (ram[rQ ← rQ + rOne])) (noopCode out)
  let loopBody : Code .standard 116 :=
    .branch (.lt rP rT) (.branch (.lt rQ rT) stepInner (ram[run ← #0])) (ram[run ← #0])
  .branch (.eq rUIn rVIn) (ram[out ← #0]) (init.seq (.loop (.lt rZero run) loopBody))

/-- **Theorem 3 (`thm:tdintervalub`) `adj(u, v)` query for `IsAxis1Separated`**:
`adjSweepCode` decides `R.toGraph.Adj u v` in at most `(2 * t + 2) * (291,000 * d + 291,000) + 50`
(`O(t * d)`) Word-RAM instructions for every `R.IsAxis1Separated hd` (including all `d = 1` and
`t = 1` representations). -/
theorem adjSweepCode_exec {n t d addr w f : ℕ} {R : IntTDRep n t d} {x : Data 116}
    (hd : 0 < d) (hsep : R.IsAxis1Separated hd) (u v : Fin n)
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs AdjReg.base = addr) (hu : x.regs AdjReg.rUIn = u.val)
    (hv : x.regs AdjReg.rVIn = v.val) :
    ∃ y, ExecWithin w adjSweepCode x y ((2 * t + 2) * (291000 * d + 291000) + 50) ∧
      (y.regs AdjReg.out = 1 ↔ R.toGraph.Adj u v) ∧
      (y.regs AdjReg.out = 0 ∨ y.regs AdjReg.out = 1) ∧
      y.regs AdjReg.base = addr ∧ y.regs AdjReg.rUIn = u.val ∧
      y.regs AdjReg.rVIn = v.val ∧ y.mem = x.mem := by
  classical
  have ⟨hw5, hfitTot, _, _, hfit2T, _, _, _, _, _, _, _, _, _⟩ := hfits
  have ⟨_, hmT, _, _, _, _, _, _, _, _, _⟩ := hlayout
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega) hfitTot
  have hfa1 : Fits w (addr + 1) := lt_of_le_of_lt (by omega) hfitTot
  unfold adjSweepCode
  by_cases huv : u = v
  · subst huv
    have hret : ∃ y, ExecWithin w (open AdjReg in (ram[out ← #0] : Code .standard 116)) x y 1 ∧
        y.regs AdjReg.out = 0 ∧ y.regs AdjReg.base = addr ∧
        y.regs AdjReg.rUIn = u.val ∧ y.regs AdjReg.rVIn = u.val ∧ y.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf0]
      wram_simp [hbase, hu, hv]
    rcases hret with ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
    exact ⟨y, (hy.branch_pos (cond := .eq AdjReg.rUIn AdjReg.rVIn)
        (by change x.regs AdjReg.rUIn = x.regs AdjReg.rVIn; rw [hu, hv])).mono (by omega),
      by simp [hyo], Or.inl hyo, hyb, hyu, hyv, hym⟩
  · have huv_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    set checkBoxBranch : Code .standard 116 := open AdjReg in
      (ram[cBase ← base; cU ← rUIn; cV ← rVIn; cP ← rP; cQ ← rQ]).seq <|
      (checkBoxCode.rename chkMap).seq <|
      (ram[hit ← cOut]).seq <|
      Code.branch (.lt rZero hit) (ram[out ← #1; run ← #0]) (noopCode out)
    set stepInner : Code .standard 116 := open AdjReg in
      (ram[dBase ← base; dV ← rUIn; dP ← rP; dJ ← rZero]).seq <|
      (decodeIntervalCode.rename decMap).seq <|
      (ram[lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn; dP ← rQ; dJ ← rZero]).seq <|
      (decodeIntervalCode.rename decMap).seq <|
      (ram[lV ← dOutL; rV ← dOutR; hit ← #1]).seq <|
      ((Code.branch (.lt rU lV) (ram[hit ← #0]) (noopCode out)).seq
        (Code.branch (.lt rV lU) (ram[hit ← #0]) (noopCode out))).seq <|
      (Code.branch (.lt rZero hit) checkBoxBranch (noopCode out)).seq <|
      Code.branch (.lt rZero run)
        (Code.branch (.lt rU rV) (ram[rP ← rP + rOne]) (ram[rQ ← rQ + rOne])) (noopCode out)
    set loopBody : Code .standard 116 := open AdjReg in
      .branch (.lt rP rT) (.branch (.lt rQ rT) stepInner (ram[run ← #0])) (ram[run ← #0])
    have hinit : ∃ s0, ExecWithin w (open AdjReg in (ram[
        rZero ← #0; rOne ← #1; t1 ← base + rOne; rT ← *t1;
        rP ← #0; rQ ← #0; out ← #0; run ← #1] : Code .standard 116)) x s0 8 ∧
        s0.regs AdjReg.base = addr ∧ s0.regs AdjReg.rUIn = u.val ∧
        s0.regs AdjReg.rVIn = v.val ∧ s0.regs AdjReg.rT = t ∧
        s0.regs AdjReg.rP = 0 ∧ s0.regs AdjReg.rQ = 0 ∧
        s0.regs AdjReg.out = 0 ∧ s0.regs AdjReg.run = 1 ∧
        s0.regs AdjReg.rZero = 0 ∧ s0.regs AdjReg.rOne = 1 ∧ s0.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hbase, hmT, hf0, hf1, hfa1]
      wram_simp [hbase, hu, hv, hmT]
    rcases hinit with ⟨s0, hs0, h0b, h0u, h0v, h0T, h0p, h0q, h0out, h0run, h0z, h0o, h0m⟩
    -- Single active iteration `(p < t, q < t)` specification.
    have hstep : ∀ (p0 q0 : Fin t) (cur : Data 116),
        cur.regs AdjReg.base = addr → cur.regs AdjReg.rUIn = u.val →
        cur.regs AdjReg.rVIn = v.val → cur.regs AdjReg.rT = t →
        cur.regs AdjReg.rP = p0.val → cur.regs AdjReg.rQ = q0.val →
        cur.regs AdjReg.out = 0 → cur.regs AdjReg.run = 1 →
        cur.regs AdjReg.rZero = 0 → cur.regs AdjReg.rOne = 1 → cur.mem = x.mem →
        ∃ nxt, ExecWithin w stepInner cur nxt (291000 * d + 290500) ∧
          nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
          nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧
          nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧ nxt.mem = x.mem ∧
          ((R.boxIntersects u p0 v q0 ∧ nxt.regs AdjReg.out = 1 ∧ nxt.regs AdjReg.run = 0) ∨
           (¬ R.boxIntersects u p0 v q0 ∧ nxt.regs AdjReg.out = 0 ∧ nxt.regs AdjReg.run = 1 ∧
            ((R.right u p0 ⟨0, hd⟩).val < (R.right v q0 ⟨0, hd⟩).val ∧
              nxt.regs AdjReg.rP = p0.val + 1 ∧ nxt.regs AdjReg.rQ = q0.val ∨
             ¬ (R.right u p0 ⟨0, hd⟩).val < (R.right v q0 ⟨0, hd⟩).val ∧
              nxt.regs AdjReg.rP = p0.val ∧ nxt.regs AdjReg.rQ = q0.val + 1))) := by
      intro p0 q0 cur hcb hcu hcv hcT hcp hcq hcout hcrun hcz hco hcm
      have hfP1 : Fits w (p0.val + 1) := lt_of_le_of_lt (by have := p0.isLt; omega) hfit2T
      have hfQ1 : Fits w (q0.val + 1) := lt_of_le_of_lt (by have := q0.isLt; omega) hfit2T
      have hd1 : ∃ z1, ExecWithin w (open AdjReg in (ram[
          dBase ← base; dV ← rUIn; dP ← rP; dJ ← rZero] : Code .standard 116)) cur z1 4 ∧
          z1.regs AdjReg.base = addr ∧ z1.regs AdjReg.rUIn = u.val ∧ z1.regs AdjReg.rVIn = v.val ∧
          z1.regs AdjReg.rT = t ∧ z1.regs AdjReg.rP = p0.val ∧ z1.regs AdjReg.rQ = q0.val ∧
          z1.regs AdjReg.out = 0 ∧ z1.regs AdjReg.run = 1 ∧ z1.regs AdjReg.rZero = 0 ∧
          z1.regs AdjReg.rOne = 1 ∧ z1.regs AdjReg.dBase = addr ∧ z1.regs AdjReg.dV = u.val ∧
          z1.regs AdjReg.dP = p0.val ∧ z1.regs AdjReg.dJ = 0 ∧ z1.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [hcb, hcu, hcp, hcz]
        wram_simp [hcb, hcu, hcv, hcT, hcp, hcq, hcout, hcrun, hcz, hco, hcm]
      rcases hd1 with ⟨z1, hz1, h1b, h1u, h1v, h1T, h1p, h1q, h1out, h1run, h1z, h1o,
        h1db, h1dv, h1dp, h1dj, h1m⟩
      rcases decodeIntervalCode_exec u p0 ⟨0, hd⟩ hfits (h1m ▸ hlayout)
          (x := z1.comap AdjReg.decMap) h1db h1dv h1dp h1dj with
        ⟨w1, hw1, hw1L, hw1R, _, _, _, _, hw1m⟩
      set z2 := w1.extend AdjReg.decMap z1
      have hz2 : ExecWithin w (decodeIntervalCode.rename AdjReg.decMap) z1 z2 145000 :=
        hw1.rename AdjReg.decMap_inj
      have hk1 : ∀ r : Fin 116, r.val < 20 → z2.regs r = z1.regs r :=
        extend_lt (fun _ ↦ by dsimp [AdjReg.decMap]; omega) w1 z1
      have h2L : z2.regs AdjReg.dOutL = (R.left u p0 ⟨0, hd⟩).val := by
        change Function.extend AdjReg.decMap w1.regs z1.regs (AdjReg.decMap DecReg.outL) = _
        rw [AdjReg.decMap_inj.extend_apply, hw1L]
      have h2R : z2.regs AdjReg.dOutR = (R.right u p0 ⟨0, hd⟩).val := by
        change Function.extend AdjReg.decMap w1.regs z1.regs (AdjReg.decMap DecReg.outR) = _
        rw [AdjReg.decMap_inj.extend_apply, hw1R]
      have h2m : z2.mem = x.mem := hw1m.trans h1m
      have hd2 : ∃ z3, ExecWithin w (open AdjReg in (ram[
          lU ← dOutL; rU ← dOutR; dBase ← base; dV ← rVIn;
          dP ← rQ; dJ ← rZero] : Code .standard 116))
          z2 z3 6 ∧ z3.regs AdjReg.base = addr ∧ z3.regs AdjReg.rUIn = u.val ∧
          z3.regs AdjReg.rVIn = v.val ∧ z3.regs AdjReg.rT = t ∧ z3.regs AdjReg.rP = p0.val ∧
          z3.regs AdjReg.rQ = q0.val ∧ z3.regs AdjReg.out = 0 ∧ z3.regs AdjReg.run = 1 ∧
          z3.regs AdjReg.rZero = 0 ∧ z3.regs AdjReg.rOne = 1 ∧
          z3.regs AdjReg.lU = (R.left u p0 ⟨0, hd⟩).val ∧
          z3.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
          z3.regs AdjReg.dBase = addr ∧ z3.regs AdjReg.dV = v.val ∧
          z3.regs AdjReg.dP = q0.val ∧ z3.regs AdjReg.dJ = 0 ∧ z3.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [h2L, h2R, (hk1 _ (by decide)).trans h1b, (hk1 _ (by decide)).trans h1v,
          (hk1 _ (by decide)).trans h1q, (hk1 _ (by decide)).trans h1z]
        wram_simp [h2L, h2R, (hk1 _ (by decide)).trans h1b, (hk1 _ (by decide)).trans h1u,
          (hk1 _ (by decide)).trans h1v, (hk1 _ (by decide)).trans h1T,
          (hk1 _ (by decide)).trans h1p, (hk1 _ (by decide)).trans h1q,
          (hk1 _ (by decide)).trans h1out, (hk1 _ (by decide)).trans h1run,
          (hk1 _ (by decide)).trans h1z, (hk1 _ (by decide)).trans h1o, h2m]
      rcases hd2 with ⟨z3, hz3, h3b, h3u, h3v, h3T, h3p, h3q, h3out, h3run, h3z, h3o,
        h3lU, h3rU, h3db, h3dv, h3dp, h3dj, h3m⟩
      rcases decodeIntervalCode_exec v q0 ⟨0, hd⟩ hfits (h3m ▸ hlayout)
          (x := z3.comap AdjReg.decMap) h3db h3dv h3dp h3dj with
        ⟨w2, hw2, hw2L, hw2R, _, _, _, _, hw2m⟩
      set z4 := w2.extend AdjReg.decMap z3
      have hz4 : ExecWithin w (decodeIntervalCode.rename AdjReg.decMap) z3 z4 145000 :=
        hw2.rename AdjReg.decMap_inj
      have hk2 : ∀ r : Fin 116, r.val < 20 → z4.regs r = z3.regs r :=
        extend_lt (fun _ ↦ by dsimp [AdjReg.decMap]; omega) w2 z3
      have h4L : z4.regs AdjReg.dOutL = (R.left v q0 ⟨0, hd⟩).val := by
        change Function.extend AdjReg.decMap w2.regs z3.regs (AdjReg.decMap DecReg.outL) = _
        rw [AdjReg.decMap_inj.extend_apply, hw2L]
      have h4R : z4.regs AdjReg.dOutR = (R.right v q0 ⟨0, hd⟩).val := by
        change Function.extend AdjReg.decMap w2.regs z3.regs (AdjReg.decMap DecReg.outR) = _
        rw [AdjReg.decMap_inj.extend_apply, hw2R]
      have h4m : z4.mem = x.mem := hw2m.trans h3m
      have hd3 : ∃ z5, ExecWithin w (open AdjReg in (ram[
          lV ← dOutL; rV ← dOutR; hit ← #1] : Code .standard 116)) z4 z5 3 ∧
          z5.regs AdjReg.base = addr ∧ z5.regs AdjReg.rUIn = u.val ∧ z5.regs AdjReg.rVIn = v.val ∧
          z5.regs AdjReg.rT = t ∧ z5.regs AdjReg.rP = p0.val ∧ z5.regs AdjReg.rQ = q0.val ∧
          z5.regs AdjReg.out = 0 ∧ z5.regs AdjReg.run = 1 ∧ z5.regs AdjReg.rZero = 0 ∧
          z5.regs AdjReg.rOne = 1 ∧ z5.regs AdjReg.lU = (R.left u p0 ⟨0, hd⟩).val ∧
          z5.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
          z5.regs AdjReg.lV = (R.left v q0 ⟨0, hd⟩).val ∧
          z5.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧ z5.regs AdjReg.hit = 1 ∧
          z5.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h4L, h4R, hf1]
        wram_simp [h4L, h4R, (hk2 _ (by decide)).trans h3b, (hk2 _ (by decide)).trans h3u,
          (hk2 _ (by decide)).trans h3v, (hk2 _ (by decide)).trans h3T,
          (hk2 _ (by decide)).trans h3p, (hk2 _ (by decide)).trans h3q,
          (hk2 _ (by decide)).trans h3out, (hk2 _ (by decide)).trans h3run,
          (hk2 _ (by decide)).trans h3z, (hk2 _ (by decide)).trans h3o,
          (hk2 _ (by decide)).trans h3lU, (hk2 _ (by decide)).trans h3rU, h4m]
      rcases hd3 with ⟨z5, hz5, h5b, h5u, h5v, h5T, h5p, h5q, h5out, h5run, h5z, h5o,
        h5lU, h5rU, h5lV, h5rV, h5hit, h5m⟩
      -- Axis-1 check: `hit = 1` iff `R.axisIntersects u p0 v q0 ⟨0, hd⟩`.
      have hax : ∃ z7, ExecWithin w (open AdjReg in
          ((Code.branch (.lt rU lV) (ram[hit ← #0]) (noopCode out)).seq
            (Code.branch (.lt rV lU) (ram[hit ← #0]) (noopCode out)) : Code .standard 116))
          z5 z7 6 ∧
          z7.regs AdjReg.base = addr ∧ z7.regs AdjReg.rUIn = u.val ∧ z7.regs AdjReg.rVIn = v.val ∧
          z7.regs AdjReg.rT = t ∧ z7.regs AdjReg.rP = p0.val ∧ z7.regs AdjReg.rQ = q0.val ∧
          z7.regs AdjReg.out = 0 ∧ z7.regs AdjReg.run = 1 ∧ z7.regs AdjReg.rZero = 0 ∧
          z7.regs AdjReg.rOne = 1 ∧ z7.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
          z7.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
          z7.regs AdjReg.hit = (if R.axisIntersects u p0 v q0 ⟨0, hd⟩ then 1 else 0) ∧
          z7.mem = x.mem := by
        have hax1 : ∃ z6, ExecWithin w (open AdjReg in
            (Code.branch (.lt rU lV) (ram[hit ← #0]) (noopCode out) : Code .standard 116))
            z5 z6 3 ∧
            z6.regs AdjReg.base = addr ∧ z6.regs AdjReg.rUIn = u.val ∧ z6.regs AdjReg.rVIn = v.val ∧
            z6.regs AdjReg.rT = t ∧ z6.regs AdjReg.rP = p0.val ∧ z6.regs AdjReg.rQ = q0.val ∧
            z6.regs AdjReg.out = 0 ∧ z6.regs AdjReg.run = 1 ∧ z6.regs AdjReg.rZero = 0 ∧
            z6.regs AdjReg.rOne = 1 ∧ z6.regs AdjReg.lU = (R.left u p0 ⟨0, hd⟩).val ∧
            z6.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
            z6.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
            z6.regs AdjReg.hit =
              (if (R.left v q0 ⟨0, hd⟩).val ≤ (R.right u p0 ⟨0, hd⟩).val then 1 else 0) ∧
            z6.mem = x.mem := by
          by_cases hc : (R.right u p0 ⟨0, hd⟩).val < (R.left v q0 ⟨0, hd⟩).val
          · have hset : ∃ z6, ExecWithin w (open AdjReg in (ram[hit ← #0] : Code .standard 116))
                z5 z6 1 ∧ z6.regs AdjReg.base = addr ∧ z6.regs AdjReg.rUIn = u.val ∧
                z6.regs AdjReg.rVIn = v.val ∧ z6.regs AdjReg.rT = t ∧ z6.regs AdjReg.rP = p0.val ∧
                z6.regs AdjReg.rQ = q0.val ∧ z6.regs AdjReg.out = 0 ∧ z6.regs AdjReg.run = 1 ∧
                z6.regs AdjReg.rZero = 0 ∧ z6.regs AdjReg.rOne = 1 ∧
                z6.regs AdjReg.lU = (R.left u p0 ⟨0, hd⟩).val ∧
                z6.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
                z6.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
                z6.regs AdjReg.hit = 0 ∧ z6.mem = x.mem := by
              refine WP.exists_execWithin ?_; wram_exec [hf0]
              wram_simp [h5b, h5u, h5v, h5T, h5p, h5q, h5out, h5run, h5z, h5o, h5lU, h5rU, h5rV,
                h5m]
            rcases hset with ⟨z6, hz6, h6b, h6u, h6v, h6T, h6p, h6q, h6out, h6run, h6z, h6o,
              h6lU, h6rU, h6rV, h6hit, h6m⟩
            exact ⟨z6, (hz6.branch_pos (cond := .lt AdjReg.rU AdjReg.lV)
                (by change z5.regs _ < z5.regs _; rw [h5rU, h5lV]; exact hc)).mono (by omega),
              h6b, h6u, h6v, h6T, h6p, h6q, h6out, h6run, h6z, h6o, h6lU, h6rU, h6rV,
              by simp [show ¬ (R.left v q0 ⟨0, hd⟩).val ≤ (R.right u p0 ⟨0, hd⟩).val by omega,
                h6hit], h6m⟩
          · exact ⟨z5, (execWithin_noop.branch_neg (cond := .lt AdjReg.rU AdjReg.lV)
                (by change ¬ z5.regs _ < z5.regs _; rw [h5rU, h5lV]; exact hc)).mono (by omega),
              h5b, h5u, h5v, h5T, h5p, h5q, h5out, h5run, h5z, h5o, h5lU, h5rU, h5rV,
              by simp [show (R.left v q0 ⟨0, hd⟩).val ≤ (R.right u p0 ⟨0, hd⟩).val by omega,
                h5hit], h5m⟩
        rcases hax1 with ⟨z6, hz6, h6b, h6u, h6v, h6T, h6p, h6q, h6out, h6run, h6z, h6o,
          h6lU, h6rU, h6rV, h6hit, h6m⟩
        by_cases hc : (R.right v q0 ⟨0, hd⟩).val < (R.left u p0 ⟨0, hd⟩).val
        · have hset : ∃ z7, ExecWithin w (open AdjReg in (ram[hit ← #0] : Code .standard 116))
              z6 z7 1 ∧ z7.regs AdjReg.base = addr ∧ z7.regs AdjReg.rUIn = u.val ∧
              z7.regs AdjReg.rVIn = v.val ∧ z7.regs AdjReg.rT = t ∧ z7.regs AdjReg.rP = p0.val ∧
              z7.regs AdjReg.rQ = q0.val ∧ z7.regs AdjReg.out = 0 ∧ z7.regs AdjReg.run = 1 ∧
              z7.regs AdjReg.rZero = 0 ∧ z7.regs AdjReg.rOne = 1 ∧
              z7.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
              z7.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
              z7.regs AdjReg.hit = 0 ∧ z7.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [hf0]
            wram_simp [h6b, h6u, h6v, h6T, h6p, h6q, h6out, h6run, h6z, h6o, h6rU, h6rV, h6m]
          rcases hset with ⟨z7, hz7, h7b, h7u, h7v, h7T, h7p, h7q, h7out, h7run, h7z, h7o,
            h7rU, h7rV, h7hit, h7m⟩
          have hna : ¬ R.axisIntersects u p0 v q0 ⟨0, hd⟩ := by rw [R.axisIntersects_iff]; omega
          exact ⟨z7, (hz6.seq (hz7.branch_pos (cond := .lt AdjReg.rV AdjReg.lU)
              (by change z6.regs _ < z6.regs _; rw [h6rV, h6lU]; exact hc))).mono (by omega),
            h7b, h7u, h7v, h7T, h7p, h7q, h7out, h7run, h7z, h7o, h7rU, h7rV,
            by simp [hna, h7hit], h7m⟩
        · have hle : (R.left u p0 ⟨0, hd⟩).val ≤ (R.right v q0 ⟨0, hd⟩).val := by omega
          have heq : (if R.axisIntersects u p0 v q0 ⟨0, hd⟩ then (1 : ℕ) else 0) =
              if (R.left v q0 ⟨0, hd⟩).val ≤ (R.right u p0 ⟨0, hd⟩).val then 1 else 0 := by
            by_cases h2 : (R.left v q0 ⟨0, hd⟩).val ≤ (R.right u p0 ⟨0, hd⟩).val
            · simp [R.axisIntersects_iff, hle, h2]
            · simp [R.axisIntersects_iff, h2]
          exact ⟨z6, (hz6.seq (execWithin_noop.branch_neg (cond := .lt AdjReg.rV AdjReg.lU)
              (by change ¬ z6.regs _ < z6.regs _; rw [h6rV, h6lU]; exact hc))).mono (by omega),
            h6b, h6u, h6v, h6T, h6p, h6q, h6out, h6run, h6z, h6o, h6rU, h6rV,
            by rw [heq]; exact h6hit, h6m⟩
      rcases hax with ⟨z7, hz7, h7b, h7u, h7v, h7T, h7p, h7q, h7out, h7run, h7z, h7o,
        h7rU, h7rV, h7hit, h7m⟩
      -- If axis-1 intersects, run `checkBoxBranch`.
      have hchk : ∃ z8, ExecWithin w (open AdjReg in
          (Code.branch (.lt rZero hit) checkBoxBranch (noopCode out) : Code .standard 116))
          z7 z8 (291000 * d + 40) ∧
          z8.regs AdjReg.base = addr ∧ z8.regs AdjReg.rUIn = u.val ∧ z8.regs AdjReg.rVIn = v.val ∧
          z8.regs AdjReg.rT = t ∧ z8.regs AdjReg.rP = p0.val ∧ z8.regs AdjReg.rQ = q0.val ∧
          z8.regs AdjReg.rZero = 0 ∧ z8.regs AdjReg.rOne = 1 ∧
          z8.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
          z8.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
          z8.regs AdjReg.out = (if R.boxIntersects u p0 v q0 then 1 else 0) ∧
          z8.regs AdjReg.run = (if R.boxIntersects u p0 v q0 then 0 else 1) ∧ z8.mem = x.mem := by
        by_cases ha0 : R.axisIntersects u p0 v q0 ⟨0, hd⟩
        · have hp_c : ∃ z7a, ExecWithin w (open AdjReg in (ram[
              cBase ← base; cU ← rUIn; cV ← rVIn;
              cP ← rP; cQ ← rQ] : Code .standard 116)) z7 z7a 5 ∧
              z7a.regs AdjReg.base = addr ∧ z7a.regs AdjReg.rUIn = u.val ∧
              z7a.regs AdjReg.rVIn = v.val ∧ z7a.regs AdjReg.rT = t ∧
              z7a.regs AdjReg.rP = p0.val ∧ z7a.regs AdjReg.rQ = q0.val ∧
              z7a.regs AdjReg.out = 0 ∧ z7a.regs AdjReg.run = 1 ∧
              z7a.regs AdjReg.rZero = 0 ∧ z7a.regs AdjReg.rOne = 1 ∧
              z7a.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
              z7a.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
              z7a.regs AdjReg.cBase = addr ∧ z7a.regs AdjReg.cU = u.val ∧
              z7a.regs AdjReg.cV = v.val ∧ z7a.regs AdjReg.cP = p0.val ∧
              z7a.regs AdjReg.cQ = q0.val ∧ z7a.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [h7b, h7u, h7v, h7p, h7q]
            wram_simp [h7b, h7u, h7v, h7T, h7p, h7q, h7out, h7run, h7z, h7o, h7rU, h7rV, h7m]
          rcases hp_c with ⟨z7a, hz7a, hab, hau, hav, haT, hap, haq, haout, harun, haz, hao,
            harU, harV, hacb, hacu, hacv, hacp, hacq, ham⟩
          rcases checkBoxCode_exec u v p0 q0 hfits (ham ▸ hlayout)
              (x := z7a.comap AdjReg.chkMap) hacb hacu hacv hacp hacq with
            ⟨w3, hw3, hw3o, hw3b, _, _, _, _, _, hw3m⟩
          set z7b := w3.extend AdjReg.chkMap z7a
          have hz7b : ExecWithin w (checkBoxCode.rename AdjReg.chkMap) z7a z7b (291000 * d + 20) :=
            hw3.rename AdjReg.chkMap_inj
          have hk3 : ∀ r : Fin 116, r.val < 20 → z7b.regs r = z7a.regs r :=
            extend_lt (fun _ ↦ by dsimp [AdjReg.chkMap]; omega) w3 z7a
          have hbo : z7b.regs AdjReg.cOut = (if R.boxIntersects u p0 v q0 then 1 else 0) := by
            change Function.extend AdjReg.chkMap w3.regs z7a.regs (AdjReg.chkMap CheckReg.out) = _
            rw [AdjReg.chkMap_inj.extend_apply]
            by_cases hb : R.boxIntersects u p0 v q0
            · simp [hb, hw3o.mpr hb]
            · rcases hw3b with h0 | h1
              · simp [hb, h0]
              · exact (hb (hw3o.mp h1)).elim
          have hbm : z7b.mem = x.mem := hw3m.trans ham
          have hcp_hit : ∃ z7c, ExecWithin w (open AdjReg in (ram[hit ← cOut] : Code .standard 116))
              z7b z7c 1 ∧ z7c.regs AdjReg.base = addr ∧ z7c.regs AdjReg.rUIn = u.val ∧
              z7c.regs AdjReg.rVIn = v.val ∧ z7c.regs AdjReg.rT = t ∧
              z7c.regs AdjReg.rP = p0.val ∧ z7c.regs AdjReg.rQ = q0.val ∧
              z7c.regs AdjReg.out = 0 ∧ z7c.regs AdjReg.run = 1 ∧
              z7c.regs AdjReg.rZero = 0 ∧ z7c.regs AdjReg.rOne = 1 ∧
              z7c.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
              z7c.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
              z7c.regs AdjReg.hit = (if R.boxIntersects u p0 v q0 then 1 else 0) ∧
              z7c.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [hbo]
            wram_simp [hbo, (hk3 _ (by decide)).trans hab, (hk3 _ (by decide)).trans hau,
              (hk3 _ (by decide)).trans hav, (hk3 _ (by decide)).trans haT,
              (hk3 _ (by decide)).trans hap, (hk3 _ (by decide)).trans haq,
              (hk3 _ (by decide)).trans haout, (hk3 _ (by decide)).trans harun,
              (hk3 _ (by decide)).trans haz, (hk3 _ (by decide)).trans hao,
              (hk3 _ (by decide)).trans harU, (hk3 _ (by decide)).trans harV, hbm]
          rcases hcp_hit with ⟨z7c, hz7c, hcb', hcu', hcv', hcT', hcp', hcq', hcout', hcrun',
            hcz', hco', hcrU', hcrV', hchit', hcm'⟩
          by_cases hbox : R.boxIntersects u p0 v q0
          · have hset : ∃ z8, ExecWithin w (open AdjReg in
                (ram[out ← #1; run ← #0] : Code .standard 116)) z7c z8 2 ∧
                z8.regs AdjReg.base = addr ∧ z8.regs AdjReg.rUIn = u.val ∧
                z8.regs AdjReg.rVIn = v.val ∧
                z8.regs AdjReg.rT = t ∧ z8.regs AdjReg.rP = p0.val ∧ z8.regs AdjReg.rQ = q0.val ∧
                z8.regs AdjReg.rZero = 0 ∧ z8.regs AdjReg.rOne = 1 ∧
                z8.regs AdjReg.rU = (R.right u p0 ⟨0, hd⟩).val ∧
                z8.regs AdjReg.rV = (R.right v q0 ⟨0, hd⟩).val ∧
                z8.regs AdjReg.out = 1 ∧ z8.regs AdjReg.run = 0 ∧ z8.mem = x.mem := by
              refine WP.exists_execWithin ?_; wram_exec [hf0, hf1]
              wram_simp [hcb', hcu', hcv', hcT', hcp', hcq', hcz', hco', hcrU', hcrV', hcm']
            rcases hset with ⟨z8, hz8, h8b, h8u, h8v, h8T, h8p, h8q, h8z, h8o, h8rU, h8rV,
              h8out, h8run, h8m⟩
            have hcb_run : ExecWithin w checkBoxBranch z7 z8 (291000 * d + 30) :=
              (hz7a.seq (hz7b.seq (hz7c.seq (hz8.branch_pos (cond := .lt AdjReg.rZero AdjReg.hit)
                (by change z7c.regs _ < z7c.regs _; rw [hcz', hchit']; simp [hbox]))))).mono
                (by omega)
            exact ⟨z8, (hcb_run.branch_pos (cond := .lt AdjReg.rZero AdjReg.hit)
                (by change z7.regs _ < z7.regs _; rw [h7z, h7hit]; simp [ha0])).mono
                (by omega), h8b, h8u, h8v, h8T, h8p, h8q, h8z, h8o, h8rU, h8rV,
              by simp [hbox, h8out], by simp [hbox, h8run], h8m⟩
          · have hcb_run : ExecWithin w checkBoxBranch z7 z7c (291000 * d + 32) :=
              (hz7a.seq (hz7b.seq (hz7c.seq (execWithin_noop.branch_neg
                (cond := .lt AdjReg.rZero AdjReg.hit)
                (by change ¬ z7c.regs _ < z7c.regs _; rw [hcz', hchit']; simp [hbox]))))).mono
                (by omega)
            exact ⟨z7c, (hcb_run.branch_pos (cond := .lt AdjReg.rZero AdjReg.hit)
                (by change z7.regs _ < z7.regs _; rw [h7z, h7hit]; simp [ha0])).mono
                (by omega), hcb', hcu', hcv', hcT', hcp', hcq', hcz', hco', hcrU', hcrV',
              by simp [hbox, hcout'], by simp [hbox, hcrun'], hcm'⟩
        · have hnb : ¬ R.boxIntersects u p0 v q0 := fun hb ↦
            ha0 ((R.boxIntersects_iff.mp hb) ⟨0, hd⟩)
          exact ⟨z7, (execWithin_noop.branch_neg (cond := .lt AdjReg.rZero AdjReg.hit)
              (by change ¬ z7.regs _ < z7.regs _; rw [h7z, h7hit]; simp [ha0])).mono
              (by omega), h7b, h7u, h7v, h7T, h7p, h7q, h7z, h7o, h7rU, h7rV,
            by simp [hnb, h7out], by simp [hnb, h7run], h7m⟩
      rcases hchk with ⟨z8, hz8, h8b, h8u, h8v, h8T, h8p, h8q, h8z, h8o, h8rU, h8rV,
        h8out, h8run, h8m⟩
      -- Final advance: if `run > 0`, advance smaller right endpoint (`rU < rV` → `p+1`, else `q+1`)
      by_cases hbox : R.boxIntersects u p0 v q0
      · have hadv : ExecWithin w (open AdjReg in
            (Code.branch (.lt rZero run)
              (Code.branch (.lt rU rV) (ram[rP ← rP + rOne]) (ram[rQ ← rQ + rOne]))
              (noopCode out) : Code .standard 116)) z8 z8 3 :=
          (execWithin_noop.branch_neg (cond := .lt AdjReg.rZero AdjReg.run)
            (by change ¬ z8.regs _ < z8.regs _; rw [h8z, h8run]; simp [hbox])).mono (by omega)
        exact ⟨z8, (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (hz7.seq (hz8.seq hadv))))))).mono
            (by omega), h8b, h8u, h8v, h8T, h8z, h8o, h8m,
          Or.inl ⟨hbox, by simpa [hbox] using h8out, by simpa [hbox] using h8run⟩⟩
      · by_cases hrlt : (R.right u p0 ⟨0, hd⟩).val < (R.right v q0 ⟨0, hd⟩).val
        · have hinc : ∃ nxt,
              ExecWithin w (open AdjReg in (ram[rP ← rP + rOne] : Code .standard 116))
              z8 nxt 1 ∧ nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
              nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧
              nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧
              nxt.regs AdjReg.out = 0 ∧ nxt.regs AdjReg.run = 1 ∧
              nxt.regs AdjReg.rP = p0.val + 1 ∧ nxt.regs AdjReg.rQ = q0.val ∧ nxt.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [h8p, h8o, hfP1]
            wram_simp [h8b, h8u, h8v, h8T, h8p, h8q, h8z, h8o, h8m,
              show z8.regs AdjReg.out = 0 by simpa [hbox] using h8out,
              show z8.regs AdjReg.run = 1 by simpa [hbox] using h8run]
          rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnz, hno, hnout, hnrun, hnp, hnq, hnm⟩
          have hadv : ExecWithin w (open AdjReg in
              (Code.branch (.lt rZero run)
                (Code.branch (.lt rU rV) (ram[rP ← rP + rOne]) (ram[rQ ← rQ + rOne]))
                (noopCode out) : Code .standard 116)) z8 nxt 3 :=
            ((hnxt.branch_pos (cond := .lt AdjReg.rU AdjReg.rV)
              (by change z8.regs _ < z8.regs _; rw [h8rU, h8rV]; exact hrlt)).branch_pos
              (cond := .lt AdjReg.rZero AdjReg.run)
              (by change z8.regs _ < z8.regs _; rw [h8z, h8run]; simp [hbox]))
          have hrun := hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (hz7.seq (hz8.seq hadv))))))
          exact ⟨nxt, hrun.mono
              (by omega), hnb, hnu, hnv, hnT, hnz, hno, hnm,
            Or.inr ⟨hbox, hnout, hnrun, Or.inl ⟨hrlt, hnp, hnq⟩⟩⟩
        · have hinc : ∃ nxt,
              ExecWithin w (open AdjReg in (ram[rQ ← rQ + rOne] : Code .standard 116))
              z8 nxt 1 ∧ nxt.regs AdjReg.base = addr ∧ nxt.regs AdjReg.rUIn = u.val ∧
              nxt.regs AdjReg.rVIn = v.val ∧ nxt.regs AdjReg.rT = t ∧
              nxt.regs AdjReg.rZero = 0 ∧ nxt.regs AdjReg.rOne = 1 ∧
              nxt.regs AdjReg.out = 0 ∧ nxt.regs AdjReg.run = 1 ∧
              nxt.regs AdjReg.rP = p0.val ∧ nxt.regs AdjReg.rQ = q0.val + 1 ∧ nxt.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [h8q, h8o, hfQ1]
            wram_simp [h8b, h8u, h8v, h8T, h8p, h8q, h8z, h8o, h8m,
              show z8.regs AdjReg.out = 0 by simpa [hbox] using h8out,
              show z8.regs AdjReg.run = 1 by simpa [hbox] using h8run]
          rcases hinc with ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnz, hno, hnout, hnrun, hnp, hnq, hnm⟩
          have hadv : ExecWithin w (open AdjReg in
              (Code.branch (.lt rZero run)
                (Code.branch (.lt rU rV) (ram[rP ← rP + rOne]) (ram[rQ ← rQ + rOne]))
                (noopCode out) : Code .standard 116)) z8 nxt 4 :=
            ((hnxt.branch_neg (cond := .lt AdjReg.rU AdjReg.rV)
              (by change ¬ z8.regs _ < z8.regs _; rw [h8rU, h8rV]; exact hrlt)).branch_pos
              (cond := .lt AdjReg.rZero AdjReg.run)
              (by change z8.regs _ < z8.regs _; rw [h8z, h8run]; simp [hbox]))
          have hrun := hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (hz7.seq (hz8.seq hadv))))))
          exact ⟨nxt, hrun.mono
              (by omega), hnb, hnu, hnv, hnT, hnz, hno, hnm,
            Or.inr ⟨hbox, hnout, hnrun, Or.inr ⟨hrlt, hnp, hnq⟩⟩⟩
    -- Loop induction on `K = 2 * t - (p + q)`.
    have hloop : ∀ (K pVal qVal : ℕ) (cur : Data 116),
        pVal ≤ t → qVal ≤ t → K = 2 * t - (pVal + qVal) →
        cur.regs AdjReg.base = addr → cur.regs AdjReg.rUIn = u.val →
        cur.regs AdjReg.rVIn = v.val → cur.regs AdjReg.rT = t →
        cur.regs AdjReg.rP = pVal → cur.regs AdjReg.rQ = qVal →
        cur.regs AdjReg.out = 0 → cur.regs AdjReg.run = 1 →
        cur.regs AdjReg.rZero = 0 → cur.regs AdjReg.rOne = 1 → cur.mem = x.mem →
        ((∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1) →
          ∃ p1 q1 : Fin t, pVal ≤ p1.val ∧ qVal ≤ q1.val ∧ R.boxIntersects u p1 v q1) →
        ∃ y, ExecWithin w (.loop (.lt AdjReg.rZero AdjReg.run) loopBody) cur y
            ((K + 2) * (291000 * d + 291000)) ∧
          y.regs AdjReg.out = (if (∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1) then 1 else 0) ∧
          y.regs AdjReg.base = addr ∧ y.regs AdjReg.rUIn = u.val ∧
          y.regs AdjReg.rVIn = v.val ∧ y.mem = x.mem := by
      intro K
      induction K with
      | zero =>
        intro pVal qVal cur hpL hqL hK hcb hcu hcv hcT hcp hcq hcout hcrun hcz _ hcm hinv
        have hpEq : pVal = t := by omega
        have hnone : ¬ ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 := by
          intro hex; rcases hinv hex with ⟨p1, _, hp1, _, _⟩; have := p1.isLt; omega
        have hstop : ∃ z, ExecWithin w (open AdjReg in (ram[run ← #0] : Code .standard 116))
            cur z 1 ∧ z.regs AdjReg.out = 0 ∧ z.regs AdjReg.run = 0 ∧
            z.regs AdjReg.rZero = 0 ∧ z.regs AdjReg.base = addr ∧
            z.regs AdjReg.rUIn = u.val ∧ z.regs AdjReg.rVIn = v.val ∧ z.mem = x.mem := by
          refine WP.exists_execWithin ?_; wram_exec [hf0]
          wram_simp [hcb, hcu, hcv, hcout, hcz, hcm]
        rcases hstop with ⟨z, hz, hzout, hzrun, hzz, hzb, hzu, hzv, hzm⟩
        have hb1 : ExecWithin w loopBody cur z 3 := hz.branch_neg (cond := .lt AdjReg.rP AdjReg.rT)
          (by change ¬ cur.regs _ < cur.regs _; rw [hcp, hcT]; omega)
        have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rZero AdjReg.run)
          (body := loopBody) (by change ¬ z.regs _ < z.regs _; rw [hzz, hzrun]; omega)
        have hiter := ExecWithin.loop_iter
          (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hb1 hexit
        have hbd : 3 + 2 + 2 ≤ (0 + 2) * (291000 * d + 291000) := by clear * -; omega
        exact ⟨z, hiter.mono hbd, by simp [hnone, hzout], hzb, hzu, hzv, hzm⟩
      | succ K ih =>
        intro pVal qVal cur hpL hqL hK hcb hcu hcv hcT hcp hcq hcout hcrun hcz hco hcm hinv
        by_cases hpt : pVal < t
        · by_cases hqt : qVal < t
          · rcases hstep ⟨pVal, hpt⟩ ⟨qVal, hqt⟩ cur hcb hcu hcv hcT hcp hcq hcout hcrun
                hcz hco hcm with ⟨nxt, hnxt, hnb, hnu, hnv, hnT, hnz, hno, hnm, hres⟩
            have hbody_step : ExecWithin w loopBody cur nxt (291000 * d + 290600) :=
              ((hnxt.branch_pos (cond := .lt AdjReg.rQ AdjReg.rT)
                (by change cur.regs _ < cur.regs _; rw [hcq, hcT]; exact hqt)).branch_pos
                (cond := .lt AdjReg.rP AdjReg.rT)
                (by change cur.regs _ < cur.regs _; rw [hcp, hcT]; exact hpt)).mono (by omega)
            rcases hres with ⟨hbox, hnout, hnrun⟩ | ⟨hnb', hnout, hnrun, hmv⟩
            · have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rZero AdjReg.run)
                (body := loopBody) (by change ¬ nxt.regs _ < nxt.regs _; rw [hnz, hnrun]; omega)
              have hiter := ExecWithin.loop_iter
                (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hbody_step hexit
              have hex : ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 :=
                ⟨⟨pVal, hpt⟩, ⟨qVal, hqt⟩, hbox⟩
              have hmul : 291000 * d + 290600 + 2 + 2 ≤ (K + 1 + 2) * (291000 * d + 291000) :=
                calc 291000 * d + 290600 + 2 + 2
                    = 291000 * d + 290604 := by ring
                  _ ≤ 291000 * d + 291000 := Nat.add_le_add_left (by decide) _
                  _ = 1 * (291000 * d + 291000) := (one_mul _).symm
                  _ ≤ (K + 1 + 2) * (291000 * d + 291000) :=
                      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
              exact ⟨nxt, hiter.mono hmul, by simp [hex, hnout], hnb, hnu, hnv, hnm⟩
            · rcases hmv with ⟨hrlt, hnp, hnq⟩ | ⟨hrge, hnp, hnq⟩
              · have hinv' : (∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1) →
                    ∃ p1 q1 : Fin t,
                      pVal + 1 ≤ p1.val ∧ qVal ≤ q1.val ∧ R.boxIntersects u p1 v q1 := by
                  intro hex
                  rcases hinv hex with ⟨p1, q1, hp1, hq1, hbi⟩
                  refine ⟨p1, q1, ?_, hq1, hbi⟩
                  by_contra hlt_not
                  have hp_eq : p1 = ⟨pVal, hpt⟩ := Fin.ext (show p1.val = pVal by omega)
                  have hq_ne : q1 ≠ ⟨qVal, hqt⟩ := fun hq_eq ↦ hnb' (hp_eq ▸ hq_eq ▸ hbi)
                  have hq_lt : (⟨qVal, hqt⟩ : Fin t) < q1 := by
                    change qVal < q1.val
                    have hne_val : q1.val ≠ qVal := Fin.val_ne_of_ne hq_ne
                    omega
                  have hsep_q := (R.isAxis1Separated_iff.mp hsep) v ⟨qVal, hqt⟩ q1 hq_lt
                  have hax0 := R.axisIntersects_iff.mp ((R.boxIntersects_iff.mp hbi) ⟨0, hd⟩)
                  rw [hp_eq] at hax0; omega
                rcases ih (pVal + 1) qVal nxt (by omega) hqL (by omega) hnb hnu hnv hnT hnp hnq
                    hnout hnrun hnz hno hnm hinv' with ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
                have hiter := ExecWithin.loop_iter
                  (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hbody_step hy
                have hbd : 291000 * d + 290600 + (K + 2) * (291000 * d + 291000) + 2 ≤
                    (K + 1 + 2) * (291000 * d + 291000) := by
                  have : (K + 1 + 2) * (291000 * d + 291000) =
                      (291000 * d + 291000) + (K + 2) * (291000 * d + 291000) := by ring
                  omega
                exact ⟨y, hiter.mono hbd, hyo, hyb, hyu, hyv, hym⟩
              · have hinv' : (∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1) →
                    ∃ p1 q1 : Fin t,
                      pVal ≤ p1.val ∧ qVal + 1 ≤ q1.val ∧ R.boxIntersects u p1 v q1 := by
                  intro hex
                  rcases hinv hex with ⟨p1, q1, hp1, hq1, hbi⟩
                  refine ⟨p1, q1, hp1, ?_, hbi⟩
                  by_contra hlt_not
                  have hq_eq : q1 = ⟨qVal, hqt⟩ := Fin.ext (show q1.val = qVal by omega)
                  have hp_ne : p1 ≠ ⟨pVal, hpt⟩ := fun hp_eq ↦ hnb' (hp_eq ▸ hq_eq ▸ hbi)
                  have hp_lt : (⟨pVal, hpt⟩ : Fin t) < p1 := by
                    change pVal < p1.val
                    have hne_val : p1.val ≠ pVal := Fin.val_ne_of_ne hp_ne
                    omega
                  have hsep_p := (R.isAxis1Separated_iff.mp hsep) u ⟨pVal, hpt⟩ p1 hp_lt
                  have hax0 := R.axisIntersects_iff.mp ((R.boxIntersects_iff.mp hbi) ⟨0, hd⟩)
                  rw [hq_eq] at hax0; omega
                rcases ih pVal (qVal + 1) nxt hpL (by omega) (by omega) hnb hnu hnv hnT hnp hnq
                    hnout hnrun hnz hno hnm hinv' with ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
                have hiter := ExecWithin.loop_iter
                  (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hbody_step hy
                have hbd : 291000 * d + 290600 + (K + 2) * (291000 * d + 291000) + 2 ≤
                    (K + 1 + 2) * (291000 * d + 291000) := by
                  have : (K + 1 + 2) * (291000 * d + 291000) =
                      (291000 * d + 291000) + (K + 2) * (291000 * d + 291000) := by ring
                  omega
                exact ⟨y, hiter.mono hbd, hyo, hyb, hyu, hyv, hym⟩
          · -- `qVal = t`, loop sets `run ← 0` and exits.
            have hnone : ¬ ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 := by
              intro hex; rcases hinv hex with ⟨_, q1, _, hq1, _⟩; have := q1.isLt; omega
            have hstop : ∃ z, ExecWithin w (open AdjReg in (ram[run ← #0] : Code .standard 116))
                cur z 1 ∧ z.regs AdjReg.out = 0 ∧ z.regs AdjReg.run = 0 ∧
                z.regs AdjReg.rZero = 0 ∧ z.regs AdjReg.base = addr ∧
                z.regs AdjReg.rUIn = u.val ∧ z.regs AdjReg.rVIn = v.val ∧ z.mem = x.mem := by
              refine WP.exists_execWithin ?_; wram_exec [hf0]
              wram_simp [hcb, hcu, hcv, hcout, hcz, hcm]
            rcases hstop with ⟨z, hz, hzout, hzrun, hzz, hzb, hzu, hzv, hzm⟩
            have hb1 : ExecWithin w loopBody cur z 4 :=
              (hz.branch_neg (cond := .lt AdjReg.rQ AdjReg.rT)
                (by change ¬ cur.regs _ < cur.regs _; rw [hcq, hcT]; omega)).branch_pos
                (cond := .lt AdjReg.rP AdjReg.rT)
                (by change cur.regs _ < cur.regs _; rw [hcp, hcT]; exact hpt)
            have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rZero AdjReg.run)
              (body := loopBody) (by change ¬ z.regs _ < z.regs _; rw [hzz, hzrun]; omega)
            have hiter := ExecWithin.loop_iter
              (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hb1 hexit
            have hbd : 4 + 2 + 2 ≤ (K + 1 + 2) * (291000 * d + 291000) :=
              calc 4 + 2 + 2 ≤ 291000 * d + 291000 :=
                    Nat.le_trans (by decide : 4 + 2 + 2 ≤ 291000) (Nat.le_add_left _ _)
                _ = 1 * (291000 * d + 291000) := (one_mul _).symm
                _ ≤ (K + 1 + 2) * (291000 * d + 291000) :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
            exact ⟨z, hiter.mono hbd, by simp [hnone, hzout], hzb, hzu, hzv, hzm⟩
        · -- `pVal = t`, loop sets `run ← 0` and exits.
          have hnone : ¬ ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 := by
            intro hex; rcases hinv hex with ⟨p1, _, hp1, _, _⟩; have := p1.isLt; omega
          have hstop : ∃ z, ExecWithin w (open AdjReg in (ram[run ← #0] : Code .standard 116))
              cur z 1 ∧ z.regs AdjReg.out = 0 ∧ z.regs AdjReg.run = 0 ∧
              z.regs AdjReg.rZero = 0 ∧ z.regs AdjReg.base = addr ∧
              z.regs AdjReg.rUIn = u.val ∧ z.regs AdjReg.rVIn = v.val ∧ z.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [hf0]
            wram_simp [hcb, hcu, hcv, hcout, hcz, hcm]
          rcases hstop with ⟨z, hz, hzout, hzrun, hzz, hzb, hzu, hzv, hzm⟩
          have hb1 : ExecWithin w loopBody cur z 3 :=
            hz.branch_neg (cond := .lt AdjReg.rP AdjReg.rT)
              (by change ¬ cur.regs _ < cur.regs _; rw [hcp, hcT]; omega)
          have hexit := ExecWithin.loop_exit (w := w) (cond := .lt AdjReg.rZero AdjReg.run)
            (body := loopBody) (by change ¬ z.regs _ < z.regs _; rw [hzz, hzrun]; omega)
          have hiter := ExecWithin.loop_iter
            (by change cur.regs _ < cur.regs _; rw [hcz, hcrun]; omega) hb1 hexit
          have hbd : 3 + 2 + 2 ≤ (K + 1 + 2) * (291000 * d + 291000) :=
            calc 3 + 2 + 2 ≤ 291000 * d + 291000 :=
                  Nat.le_trans (by decide : 3 + 2 + 2 ≤ 291000) (Nat.le_add_left _ _)
              _ = 1 * (291000 * d + 291000) := (one_mul _).symm
              _ ≤ (K + 1 + 2) * (291000 * d + 291000) :=
                  Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
          exact ⟨z, hiter.mono hbd, by simp [hnone, hzout], hzb, hzu, hzv, hzm⟩
    rcases hloop (2 * t) 0 0 s0 (Nat.zero_le t) (Nat.zero_le t) (by omega)
        h0b h0u h0v h0T h0p h0q h0out h0run h0z h0o h0m
        (fun ⟨p1, q1, h⟩ ↦ ⟨p1, q1, Nat.zero_le _, Nat.zero_le _, h⟩) with
      ⟨y, hy, hyo, hyb, hyu, hyv, hym⟩
    have hadj_iff : R.toGraph.Adj u v ↔ ∃ p1 q1 : Fin t, R.boxIntersects u p1 v q1 := by
      rw [R.toGraph_adj]; simp [huv]
    refine ⟨y, ((hs0.seq hy).branch_neg (cond := .eq AdjReg.rUIn AdjReg.rVIn)
        (by change x.regs AdjReg.rUIn ≠ x.regs AdjReg.rVIn; rw [hu, hv]; exact huv_val)).mono
        (by omega), ?_, ?_, hyb, hyu, hyv, hym⟩
    · rw [hyo, hadj_iff]; split_ifs with h <;> simp [h]
    · rw [hyo]; split_ifs <;> simp


end Papers.arxiv_2311_02427
