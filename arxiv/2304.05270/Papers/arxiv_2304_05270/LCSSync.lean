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
public import CslibFrontier.Computability.WordRAM.InputArray
public import Papers.arxiv_2304_05270.LCSSyncKernels
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Theorem 3 (`LCS-O(1)C-SYNC`) on a Standard-Basis Word-RAM

Formalizes Theorem 3 (`thm:sync`, `main.tex:404-406`) on a standard-basis Word-RAM, achieving
time `O(h * N)` linear in `h = I.gc.toFinset.card`, together with reusable length-1 / header
subroutines for `LCSPartSync.lean` and a concrete non-vacuity witness.

## Main definitions

* `LCSMCInstance.FitsWidthSync`: word-width admissibility for `lcsSyncProgram`.
* `lcsSyncProgram`: 30-register Word-RAM program for `LCS-O(1)C-SYNC` (`thm:sync`).

## Main results

* `uniformComputableInTime_lcsSync`, `uniformComputableInTime_lcsSync_pos`: **Theorem 3**
  (`thm:sync`, `main.tex:404-406`), `O(h * N)` linear in `h = I.gc.toFinset.card`.
* `lcsSync_nonvacuity_witness`: concrete non-degenerate witness with `h = 2`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Length-1 Base Case & Shared Header Writer -/

/-- Exact value of `lcsMCLength` when `v.length = 1` (`gc = []`). -/
public theorem lcsMCLength_of_length_one {v w : List ℕ} {gc : List GapConstraint}
    (hv : v.length = 1) (_hgc : gc.length = 0) :
    lcsMCLength v w gc = if ∃ (j : ℕ) (hj : j < w.length), v[0]'(by omega) =
      w[j] then 1 else 0 := by
  have hG := isGreatest_lcsMCLength v w gc
  have hle1 : lcsMCLength v w gc ≤ 1 := (lcsMCLength_le_left v w gc).trans (by omega)
  split_ifs with hex
  · obtain ⟨j, hj, hvw⟩ := hex
    have h1 : HasCommonGCSubseqOfLen v w gc 1 := by
      let ev : Fin 1 ↪o Fin v.length :=
        ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
         fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
      let ew : Fin 1 ↪o Fin w.length :=
        ⟨⟨fun _ ↦ ⟨j, hj⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
         fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
      refine ⟨[v[0]'(by omega)], rfl, ⟨ev, ?_, ⟨by simp, fun r hr _ ↦ by simp at hr⟩⟩,
        ⟨ew, ?_, ⟨by simp, fun r hr _ ↦ by simp at hr⟩⟩⟩
      · apply List.ext_getElem (by simp)
        intro r hr _
        rw [getElem_subseqOf]; rcases (show r = 0 by simp at hr; omega) with rfl; rfl
      · apply List.ext_getElem (by simp)
        intro r hr _
        rw [getElem_subseqOf]; rcases (show r = 0 by simp at hr; omega) with rfl; exact hvw.symm
    have hge1 := hG.2 h1
    omega
  · by_contra hne
    have hpos : 1 ≤ lcsMCLength v w gc := by omega
    obtain ⟨s, hs, ⟨ev, hev, _⟩, ⟨ew, hew, _⟩⟩ := hasCommonGCSubseqOfLen_mono hpos hG.1
    have h0 : 0 < s.length := by omega
    have hv0 : (ev ⟨0, h0⟩).1 = 0 := by have := (ev ⟨0, h0⟩).2; omega
    have hw0 := (ew ⟨0, h0⟩).2
    have h1 : (subseqOf v ev)[0]'(by simp; omega) = v[0]'(by omega) := by
      rw [getElem_subseqOf]; simp only [hv0]
    have h2 : (subseqOf w ew)[0]'(by simp; omega) = w[(ew ⟨0, h0⟩).1]'hw0 :=
      getElem_subseqOf w ew 0 (by simp; omega)
    have h12 : (subseqOf v ev)[0]'(by simp; omega) = (subseqOf w ew)[0]'(by simp; omega) := by
      have := congrArg (fun l ↦ l[0]?) (hev.trans hew.symm)
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at this
      exact Option.some.inj this
    exact hex ⟨(ew ⟨0, h0⟩).1, hw0, by rw [← h1, ← h2, h12]⟩

/-- Scan `w[0..n-1]` for `v[0]`, setting `dqAns ← 1` if found (`m = 1` base case). -/
public def syncLenOneCode : Code .standard 30 :=
  .seq (ram[ dqVal ← *dqVBase; dqJ ← #0; dqAns ← #0 ])
    (.loop (.lt dqJ dqN)
      (.seq (ram[ dqS0 ← dqWBase + dqJ; dqS0 ← *dqS0 ])
        (.seq (.branch (.eq dqS0 dqVal) (ram[ dqAns ← #1 ]) (ram[ dqS1 ← dqZero ]))
          (ram[ dqJ ← dqJ + dqOne ]))))

/-- Execution certificate for `syncLenOneCode` (`≤ 8 * n + 6` instructions). -/
public theorem exec_syncLenOne {vBase wBase n w : ℕ} {v wStr : List ℕ} {x : Data 30}
    (hvlen : v.length = 1) (hwlen : wStr.length = n)
    (hC : DeqConstEnv x) (hN : x.regs dqN = n)
    (hV : x.regs dqVBase = vBase) (hW : x.regs dqWBase = wBase)
    (hmv : x.mem vBase = v[0]'(by omega))
    (hmw : ∀ j (hj : j < wStr.length), x.mem (wBase + j) = wStr[j])
    (hFit : Fits w (wBase + n + 8)) :
    ∃ y, ExecWithin w syncLenOneCode x y (8 * n + 6) ∧
      y.regs dqAns = (if ∃ (j : ℕ) (hj : j < wStr.length), v[0]'(by omega) =
        wStr[j] then 1 else 0) := by
  have hpre : ExecWithin (B := .standard) w (ram[ dqVal ← *dqVBase; dqJ ← #0; dqAns ← #0 ]) x
      (((x.set dqVal (v[0]'(by omega))).set dqJ 0).set dqAns 0) 3 := by
    wram_exec [hV, hmv]
  let s0 := ((x.set dqVal (v[0]'(by omega))).set dqJ 0).set dqAns 0
  let Inv : Data 30 → Prop := fun s ↦
    let j := s.regs dqJ
    j ≤ n ∧ s.mem = x.mem ∧ DeqConstEnv s ∧ s.regs dqN = n ∧ s.regs dqWBase = wBase ∧
    s.regs dqVal = v[0]'(by omega) ∧
    s.regs dqAns = (if ∃ k, k < j ∧ ∃ hk : k < wStr.length, v[0]'(by omega) = wStr[k] then 1
      else 0)
  let Φ : Data 30 → ℕ := fun s ↦ (n - s.regs dqJ) * 8
  have hInv0 : Inv s0 := ⟨Nat.zero_le _, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, hN, hW, rfl,
    by change 0 = if ∃ k, k < 0 ∧ _ then 1 else 0; simp⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := w) (cond := .lt dqJ dqN)
    (body := .seq (ram[ dqS0 ← dqWBase + dqJ; dqS0 ← *dqS0 ])
      (.seq (.branch (.eq dqS0 dqVal) (ram[ dqAns ← #1 ]) (ram[ dqS1 ← dqZero ]))
        (ram[ dqJ ← dqJ + dqOne ]))) Inv Φ
    (fun s hI hc ↦ by
      rcases hI with ⟨hjle, hsmem, hsC, hsN, hsW, hsVal, hsAns⟩
      set j := s.regs dqJ with hj_eq
      have hj : j < n := by rw [Cond.holds_lt, hsN, ← hj_eq] at hc; exact hc
      have hj' : j < wStr.length := hwlen ▸ hj
      have hFwj : Fits w (wBase + j) := hFit.of_le (by omega)
      have hFj1 : Fits w (j + 1) := hFit.of_le (by omega)
      have hld : ExecWithin (B := .standard) w (ram[ dqS0 ← dqWBase + dqJ; dqS0 ← *dqS0 ]) s
          ((s.set dqS0 (wBase + j)).set dqS0 (wStr[j]'hj')) 2 := by
        wram_exec [hsW, ← hj_eq, hsmem ▸ hmw j hj']
      let sa := (s.set dqS0 (wBase + j)).set dqS0 (wStr[j]'hj')
      have hbr : ∃ sb, ExecWithin (B := .standard) w
            (.branch (.eq dqS0 dqVal) (ram[ dqAns ← #1 ]) (ram[ dqS1 ← dqZero ])) sa sb 3 ∧
          sb.mem = x.mem ∧ DeqConstEnv sb ∧ sb.regs dqN = n ∧ sb.regs dqWBase = wBase ∧
          sb.regs dqVal = v[0]'(by omega) ∧ sb.regs dqJ = j ∧
          sb.regs dqAns = (if ∃ k, k < j + 1 ∧ ∃ hk : k < wStr.length, v[0]'(by omega) = wStr[k]
            then 1 else 0) := by
        by_cases heq : wStr[j]'hj' = v[0]'(by omega)
        · have hce : (Cond.eq dqS0 dqVal).Holds sa := by
            rw [Cond.holds_eq]; change wStr[j]'hj' = s.regs dqVal; rw [hsVal]; exact heq
          have hst : ExecWithin (B := .standard) w (ram[ dqAns ← #1 ]) sa (sa.set dqAns 1) 1 := by
            wram_exec
          refine ⟨sa.set dqAns 1, (ExecWithin.branch_pos hce hst).mono (by omega), hsmem,
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsN, hsW, hsVal, hj_eq.symm, ?_⟩
          change 1 = _; rw [ite_eq_left ⟨j, by omega, hj', heq.symm⟩]
        · have hce : ¬(Cond.eq dqS0 dqVal).Holds sa := by
            rw [Cond.holds_eq]; change wStr[j]'hj' ≠ s.regs dqVal; rw [hsVal]; exact heq
          have hst : ExecWithin (B := .standard) w (ram[ dqS1 ← dqZero ]) sa
              (sa.set dqS1 0) 1 := by wram_exec [show sa.regs dqZero = 0 from hsC.hzero]
          refine ⟨sa.set dqS1 0, (ExecWithin.branch_neg hce hst).mono (by omega), hsmem,
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsN, hsW, hsVal, hj_eq.symm, ?_⟩
          change s.regs dqAns = _; rw [hsAns]
          refine if_congr ⟨fun ⟨k, hk1, hk2, h⟩ ↦ ⟨k, by omega, hk2, h⟩,
            fun ⟨k, hk1, hk2, h⟩ ↦ ?_⟩ rfl rfl
          by_cases hkj : k = j
          · subst hkj; exact (heq h.symm).elim
          · exact ⟨k, by omega, hk2, h⟩
      obtain ⟨sb, hsb, hsbmem, hsbC, hsbN, hsbW, hsbVal, hsbJ, hsbAns⟩ := hbr
      have hinc : ExecWithin (B := .standard) w (ram[ dqJ ← dqJ + dqOne ]) sb
          (sb.set dqJ (j + 1)) 1 := by wram_exec [hsbJ, hsbC.hone]
      refine ⟨sb.set dqJ (j + 1), 6, (hld.seq (hsb.seq hinc)).mono (by omega),
        ⟨by change j + 1 ≤ n; omega, hsbmem, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, hsbN, hsbW,
         hsbVal, hsbAns⟩, by
          dsimp only [Φ]; change 6 + 2 + (n - (j + 1)) * 8 ≤ (n - j) * 8
          have : n - j = (n - (j + 1)) + 1 := by omega
          omega⟩) hInv0
  rcases hIy with ⟨hjle, _, _, hyN, _, _, hyAns⟩
  have hj_eq : y.regs dqJ = n := by rw [Cond.holds_lt, hyN] at hstop; omega
  refine ⟨y, (hpre.seq hy).mono (by dsimp only [Φ]; change 3 + ((n - 0) * 8 + 2) ≤ _; omega), ?_⟩
  rw [hyAns, hj_eq]
  exact if_congr ⟨fun ⟨k, _, hk, h⟩ ↦ ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hwlen ▸ hk, hk, h⟩⟩ rfl rfl

/-- Write the 8 header words at `tblBase + 0 .. 7` from `dqM = m`, `dqN = n`, `dqExtra0 = tblBase`,
`dqExtra1 = h` (`29` instructions). -/
public def syncWriteHdrCode : Code .standard 30 :=
  .seq (ram[
      *dqExtra0 ← dqExtra1;
      dqS0 ← dqM * dqN; dqS1 ← dqS0 + dqS0; dqS1 ← dqS1 + dqS0;
      dqS0 ← dqN + dqN; dqS0 ← dqS0 + dqS0; dqS0 ← dqS0 + dqN;
      dqS1 ← dqS1 + dqS0; dqS2 ← dqExtra0 + dqOne; *dqS2 ← dqS1 ])
    (.seq (ram[
        dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqS0 ← dqS0 + dqM;
        dqS2 ← #3; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #4; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0 ])
      (ram[
        dqS0 ← dqS0 + dqExtra1; dqS0 ← dqS0 + dqOne;
        dqS2 ← #5; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← dqExtra0 + dqTwo; *dqS2 ← dqS0 ]))

/-- Execution certificate for `syncWriteHdrCode` (`36` instructions). -/
public theorem exec_syncWriteHdr {tblBase m n h w : ℕ} {x : Data 30}
    (hh1 : 1 ≤ h) (hC : DeqConstEnv x) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hT : x.regs dqExtra0 = tblBase) (hH : x.regs dqExtra1 = h)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncWriteHdrCode x y 36 ∧
      y.mem tblBase = h ∧ y.mem (tblBase + 1) = deq2DSize m n ∧
      y.mem (tblBase + 2) = syncDeqsBase tblBase m h ∧
      y.mem (tblBase + 3) = tblBase + 8 + m ∧
      y.mem (tblBase + 4) = tblBase + 8 + m + h ∧
      y.mem (tblBase + 5) = syncRwBase tblBase m h + 1 ∧
      y.mem (tblBase + 6) = syncRwBase tblBase m h + 1 + h ∧
      y.mem (tblBase + 7) = syncRwBase tblBase m h + 1 + 2 * h ∧
      Modifies (Block.mk tblBase 8).footprint x.mem y.mem ∧
      DeqConstEnv y ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) := by
  have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have h3mn : 3 * m * n = m * n + m * n + m * n := by ring
  have h5n : 5 * n = n + n + (n + n) + n := by ring
  have hFblk : Fits w (deq2DSize m n) := hFit.of_le (by simp only [syncTotalSize_eq]; omega)
  have hFdeq : Fits w (syncDeqsBase tblBase m h) :=
    hFit.of_le (by simp only [syncDeqsBase_eq, syncTotalSize_eq]; omega)
  have hF3mn : Fits w (3 * m * n) := hFblk.of_le (by simp only [deq2DSize_eq]; omega)
  have hF5n : Fits w (5 * n) := hFblk.of_le (by simp only [deq2DSize_eq]; omega)
  have hFmn : Fits w (m * n) := hF3mn.of_le (by omega)
  have hF2mn : Fits w (m * n + m * n) := hF3mn.of_le (by omega)
  have hF2n : Fits w (n + n) := hF5n.of_le (by omega)
  have hF4n : Fits w (n + n + (n + n)) := hF5n.of_le (by omega)
  have hFdeq_eq : tblBase + 8 + m + h + h + 1 + h + h + h = syncDeqsBase tblBase m h := by
    simp only [syncDeqsBase_eq]; omega
  have h0a_ex : ∃ s1, ExecWithin (B := .standard) w (ram[
        *dqExtra0 ← dqExtra1;
        dqS0 ← dqM * dqN; dqS1 ← dqS0 + dqS0; dqS1 ← dqS1 + dqS0;
        dqS0 ← dqN + dqN; dqS0 ← dqS0 + dqS0; dqS0 ← dqS0 + dqN;
        dqS1 ← dqS1 + dqS0; dqS2 ← dqExtra0 + dqOne; *dqS2 ← dqS1 ]) x s1 10 ∧
      s1.mem = Function.update (Function.update x.mem tblBase h) (tblBase + 1) (deq2DSize m n) ∧
      DeqConstEnv s1 ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → s1.regs reg = x.regs reg) := by
    have h0 : ExecWithin (B := .standard) w (ram[
        *dqExtra0 ← dqExtra1;
        dqS0 ← dqM * dqN; dqS1 ← dqS0 + dqS0; dqS1 ← dqS1 + dqS0;
        dqS0 ← dqN + dqN; dqS0 ← dqS0 + dqS0; dqS0 ← dqS0 + dqN;
        dqS1 ← dqS1 + dqS0; dqS2 ← dqExtra0 + dqOne; *dqS2 ← dqS1 ]) x
        ((((((((((x.write tblBase h).set dqS0 (m * n)).set dqS1 (m * n + m * n)).set dqS1
          (m * n + m * n + m * n)).set dqS0 (n + n)).set dqS0 (n + n + (n + n))).set dqS0
          (n + n + (n + n) + n)).set dqS1
          (m * n + m * n + m * n + (n + n + (n + n) + n))).set dqS2 (tblBase + 1)).write
          (tblBase + 1) (m * n + m * n + m * n + (n + n + (n + n) + n))) 10 := by
      have hFitSum : Fits w (m * n + m * n + m * n + (n + n + (n + n) + n)) := by
        simpa [deq2DSize_eq, h3mn, h5n] using hFblk
      wram_exec [hT, hH, hM, hN, hC.hone]
    refine ⟨_, h0, ?_, ⟨hC.hzero, hC.hone, hC.htwo⟩, fun reg hreg ↦ ?_⟩
    · change Function.update (Function.update x.mem tblBase h) (tblBase + 1) _ = _
      congr 1; simp only [deq2DSize_eq]; omega
    · have hne : reg ≠ dqS0 ∧ reg ≠ dqS1 ∧ reg ≠ dqS2 := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
      simp only [Data.set, Data.write, Function.update_of_ne hne.2.2,
        Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]
  obtain ⟨s1, hs1, hs1mem, hs1C, hs1Hi⟩ := h0a_ex
  have h0b_ex : ∃ s2, ExecWithin (B := .standard) w (ram[
        dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqS0 ← dqS0 + dqM;
        dqS2 ← #3; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #4; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0 ]) s1 s2 10 ∧
      s2.mem = Function.update (Function.update s1.mem (tblBase + 3) (tblBase + 8 + m))
        (tblBase + 4) (tblBase + 8 + m + h) ∧
      s2.regs dqS0 = tblBase + 8 + m + h ∧ DeqConstEnv s2 ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → s2.regs reg = x.regs reg) := by
    have h0 : ExecWithin (B := .standard) w (ram[
        dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqS0 ← dqS0 + dqM;
        dqS2 ← #3; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #4; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0 ]) s1
        ((((((((((s1.set dqS0 8).set dqS0 (tblBase + 8)).set dqS0 (tblBase + 8 + m)).set
          dqS2 3).set dqS2 (tblBase + 3)).write (tblBase + 3) (tblBase + 8 + m)).set
          dqS0 (tblBase + 8 + m + h)).set dqS2 4).set dqS2 (tblBase + 4)).write
          (tblBase + 4) (tblBase + 8 + m + h)) 10 := by
      wram_exec [show s1.regs dqExtra0 = tblBase from (hs1Hi _ (by decide)).trans hT,
        show s1.regs dqM = m from (hs1Hi _ (by decide)).trans hM,
        show s1.regs dqExtra1 = h from (hs1Hi _ (by decide)).trans hH]
    refine ⟨_, h0, rfl, rfl, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, fun reg hreg ↦ ?_⟩
    have hne : reg ≠ dqS0 ∧ reg ≠ dqS2 :=
      ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
    simp only [Data.set, Data.write, Function.update_of_ne hne.2, Function.update_of_ne hne.1]
    exact hs1Hi reg hreg
  obtain ⟨s2, hs2, hs2mem, hs2S0, hs2C, hs2Hi⟩ := h0b_ex
  have h0c_ex : ∃ y, ExecWithin (B := .standard) w (ram[
        dqS0 ← dqS0 + dqExtra1; dqS0 ← dqS0 + dqOne;
        dqS2 ← #5; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← dqExtra0 + dqTwo; *dqS2 ← dqS0 ]) s2 y 16 ∧
      y.mem = Function.update (Function.update (Function.update (Function.update s2.mem
        (tblBase + 5) (syncRwBase tblBase m h + 1))
        (tblBase + 6) (syncRwBase tblBase m h + 1 + h))
        (tblBase + 7) (syncRwBase tblBase m h + 1 + 2 * h))
        (tblBase + 2) (syncDeqsBase tblBase m h) ∧
      DeqConstEnv y ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) := by
    have h0 : ExecWithin (B := .standard) w (ram[
        dqS0 ← dqS0 + dqExtra1; dqS0 ← dqS0 + dqOne;
        dqS2 ← #5; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #6; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← #7; dqS2 ← dqExtra0 + dqS2; *dqS2 ← dqS0;
        dqS0 ← dqS0 + dqExtra1; dqS2 ← dqExtra0 + dqTwo; *dqS2 ← dqS0 ]) s2
        ((((((((((((((((s2.set dqS0 (tblBase + 8 + m + h + h)).set
          dqS0 (tblBase + 8 + m + h + h + 1)).set dqS2 5).set dqS2 (tblBase + 5)).write
          (tblBase + 5) (tblBase + 8 + m + h + h + 1)).set
          dqS0 (tblBase + 8 + m + h + h + 1 + h)).set dqS2 6).set dqS2 (tblBase + 6)).write
          (tblBase + 6) (tblBase + 8 + m + h + h + 1 + h)).set
          dqS0 (tblBase + 8 + m + h + h + 1 + h + h)).set dqS2 7).set dqS2 (tblBase + 7)).write
          (tblBase + 7) (tblBase + 8 + m + h + h + 1 + h + h)).set
          dqS0 (tblBase + 8 + m + h + h + 1 + h + h + h)).set dqS2 (tblBase + 2)).write
          (tblBase + 2) (tblBase + 8 + m + h + h + 1 + h + h + h)) 16 := by
      have hFa : Fits w (tblBase + 8 + m + h + h + 1 + h + h + h) := by
        rwa [hFdeq_eq]
      wram_exec [hs2S0, show s2.regs dqExtra1 = h from (hs2Hi _ (by decide)).trans hH, hs2C.hone,
        show s2.regs dqExtra0 = tblBase from (hs2Hi _ (by decide)).trans hT, hs2C.htwo]
    refine ⟨_, h0, ?_, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun reg hreg ↦ ?_⟩
    · change Function.update (Function.update (Function.update (Function.update s2.mem _ _) _ _)
        _ _) _ _ = _
      have e1 : tblBase + 8 + m + h + h + 1 = syncRwBase tblBase m h + 1 := by
        simp only [syncRwBase_eq]; omega
      have e2 : tblBase + 8 + m + h + h + 1 + h = syncRwBase tblBase m h + 1 + h := by
        simp only [syncRwBase_eq]; omega
      have e3 : tblBase + 8 + m + h + h + 1 + h + h = syncRwBase tblBase m h + 1 + 2 * h := by
        simp only [syncRwBase_eq]; omega
      rw [hFdeq_eq, e3, e2, e1]
    · have hne : reg ≠ dqS0 ∧ reg ≠ dqS2 :=
        ⟨fun h' ↦ by subst h'; simp at hreg, fun h' ↦ by subst h'; simp at hreg⟩
      simp only [Data.set, Data.write, Function.update_of_ne hne.2, Function.update_of_ne hne.1]
      exact hs2Hi reg hreg
  obtain ⟨y, hy, hymem, hyC, hyHi⟩ := h0c_ex
  have hmem : y.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update x.mem tblBase h)
        (tblBase + 1) (deq2DSize m n)) (tblBase + 3) (tblBase + 8 + m))
        (tblBase + 4) (tblBase + 8 + m + h)) (tblBase + 5) (syncRwBase tblBase m h + 1))
        (tblBase + 6) (syncRwBase tblBase m h + 1 + h))
        (tblBase + 7) (syncRwBase tblBase m h + 1 + 2 * h))
        (tblBase + 2) (syncDeqsBase tblBase m h) := by rw [hymem, hs2mem, hs1mem]
  refine ⟨y, (hs1.seq (hs2.seq hy)).mono (by omega),
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_self],
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_of_ne],
    by rw [hmem]; simp [Function.update_of_ne],
    fun a ha ↦ by
      have hne : ∀ k < 8, a ≠ tblBase + k := fun k hk h' ↦
        ha (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega)
      rw [hmem, Function.update_of_ne (hne 2 (by omega)),
        Function.update_of_ne (hne 7 (by omega)), Function.update_of_ne (hne 6 (by omega)),
        Function.update_of_ne (hne 5 (by omega)), Function.update_of_ne (hne 4 (by omega)),
        Function.update_of_ne (hne 3 (by omega)), Function.update_of_ne (hne 1 (by omega)),
        Function.update_of_ne (by simpa using hne 0 (by omega))],
    hyC, hyHi⟩

/-! ## Theorem 3 (`thm:sync`): Online Deduplication & `O(h * N)` Word-RAM Program -/

/-- Word-width admissibility for `lcsSyncProgram` on `LCSMCInstance`. -/
@[expose] public def LCSMCInstance.FitsWidthSync (I : LCSMCInstance) (w : ℕ) : Prop :=
  Fits w (3 + 3 * I.v.length + I.w.length +
      syncTotalSize I.v.length I.w.length (max 1 I.gc.toFinset.card) + 8) ∧
    (∀ a ∈ I.v, Fits w a) ∧ (∀ b ∈ I.w, Fits w b)

/-- `FitsWidthSync` implies `InputFits` for `LCSMCInstance.encode`. -/
public theorem LCSMCInstance.FitsWidthSync.inputFits {I : LCSMCInstance} {w : ℕ}
    (hw : I.FitsWidthSync w) : InputFits w I.encode := by
  refine ⟨?_, ?_⟩
  · rw [I.length_encode]
    exact hw.1.of_le (by have := I.hgc_len; simp only [syncTotalSize_eq]; omega)
  · intro u hu
    simp only [LCSMCInstance.encode_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hu
    rcases hu with (((rfl | rfl) | hv) | hw') | ⟨c, hc, rfl | rfl⟩
    · exact hw.1.of_le (by simp only [syncTotalSize_eq]; omega)
    · exact hw.1.of_le (by simp only [syncTotalSize_eq]; omega)
    · exact hw.2.1 u hv
    · exact hw.2.2 u hw'
    · have hcv := I.hgc_valid c hc
      exact hw.1.of_le (by have := hcv.1; have := hcv.2; simp only [syncTotalSize_eq]; omega)
    · have hcv := I.hgc_valid c hc
      exact hw.1.of_le (by have := hcv.2; simp only [syncTotalSize_eq]; omega)

/-- Every `LCSMCInstance` is admissible for `FitsWidthSync`. -/
public theorem LCSMCInstance.inputAdmissibleSync :
    InputAdmissible (fun _ ↦ LCSMCInstance.encode) LCSMCInstance.FitsWidthSync := by
  intro I
  let B := 3 + 3 * I.v.length + I.w.length +
      syncTotalSize I.v.length I.w.length (max 1 I.gc.toFinset.card) + 8
  let M := max B (max (I.v.foldr max 0) (I.w.foldr max 0))
  have hF : I.FitsWidthSync (M + 1) := by
    refine ⟨((fits_self M).of_le (le_max_left _ _)).mono (Nat.le_succ _),
      fun a ha ↦ ((fits_self M).of_le
        ((le_foldr_max I.v ha).trans ((le_max_left _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _),
      fun b hb ↦ ((fits_self M).of_le
        ((le_foldr_max I.w hb).trans ((le_max_right _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _)⟩
  exact ⟨M + 1, hF, hF.inputFits⟩

/-- Inner linear scan of `syncDedupCode` checking whether `(dqKey, dqVal)` appears in
`reps[0..dqExtra1-1]`. -/
private def syncDedupSearchCode : Code .standard 30 :=
  .loop (.lt dqHead dqExtra1)
    (.seq (ram[
        dqS0 ← dqL1 + dqHead; dqS0 ← *dqS0;
        dqS1 ← dqU1 + dqHead; dqS1 ← *dqS1 ])
      (.seq (.branch (.eq dqS0 dqKey)
          (.branch (.eq dqS1 dqVal) (ram[ dqFlag ← #1; dqRes ← dqHead ])
            (ram[ dqS2 ← dqZero ]))
          (ram[ dqS2 ← dqZero ]))
        (ram[ dqHead ← dqHead + dqOne ])))

/-- Branch recording either an existing representative index or appending a new representative. -/
private def syncDedupUpdateCode : Code .standard 30 :=
  .branch (.lt dqZero dqFlag)
    (ram[ dqS0 ← dqU2 + dqI; *dqS0 ← dqRes ])
    (ram[
      dqS0 ← dqL1 + dqExtra1; *dqS0 ← dqKey;
      dqS0 ← dqU1 + dqExtra1; *dqS0 ← dqVal;
      dqS0 ← dqU2 + dqI; *dqS0 ← dqExtra1;
      dqExtra1 ← dqExtra1 + dqOne ])

/-- Load `c = I.gc[k]` (`c.lower + 1`, `c.upper + 1`) and initialize the linear search registers. -/
private def syncDedupLoadCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← dqI + dqI; dqS0 ← dqL2 + dqS0;
      dqKey ← *dqS0; dqKey ← dqKey + dqOne; dqS0 ← dqS0 + dqOne ])
    (ram[
      dqVal ← *dqS0; dqVal ← dqVal + dqOne;
      dqHead ← #0; dqFlag ← #0; dqRes ← #0 ])

/-- Execution certificate for `syncDedupLoadCode` (`10` instructions, split 5 + 5 for fast `whnf`).
-/
private theorem exec_syncDedupLoad {k lo hi l2 w : ℕ} {s : Data 30}
    (hOne : s.regs dqOne = 1) (hI : s.regs dqI = k) (hL2 : s.regs dqL2 = l2)
    (hlo : s.mem (l2 + (k + k)) = lo) (hhi : s.mem (l2 + (k + k) + 1) = hi)
    (hFl : Fits w (lo + 1)) (hFu : Fits w (hi + 1))
    (hFaddr : Fits w (l2 + (k + k) + 1)) :
    ∃ sa, ExecWithin (B := .standard) w syncDedupLoadCode s sa 10 ∧
      sa.mem = s.mem ∧ sa.regs dqKey = lo + 1 ∧ sa.regs dqVal = hi + 1 ∧
      sa.regs dqHead = 0 ∧ sa.regs dqFlag = 0 ∧ sa.regs dqRes = 0 ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqKey → r ≠ dqVal → r ≠ dqHead → r ≠ dqFlag → r ≠ dqRes →
        sa.regs r = s.regs r) := by
  let s1 := ((((s.set dqS0 (k + k)).set dqS0 (l2 + (k + k))).set dqKey lo).set
    dqKey (lo + 1)).set dqS0 (l2 + (k + k) + 1)
  have h1 : ExecWithin (B := .standard) w (ram[
      dqS0 ← dqI + dqI; dqS0 ← dqL2 + dqS0;
      dqKey ← *dqS0; dqKey ← dqKey + dqOne; dqS0 ← dqS0 + dqOne ]) s s1 5 := by
    wram_exec [hI, hL2, hlo, hOne]
  let s2 := ((((s1.set dqVal hi).set dqVal (hi + 1)).set dqHead 0).set dqFlag 0).set dqRes 0
  have h2 : ExecWithin (B := .standard) w (ram[
      dqVal ← *dqS0; dqVal ← dqVal + dqOne;
      dqHead ← #0; dqFlag ← #0; dqRes ← #0 ]) s1 s2 5 := by
    wram_exec [show s1.regs dqS0 = l2 + (k + k) + 1 from rfl, show s1.mem (l2 + (k + k) + 1) = hi
      from hhi, show s1.regs dqOne = 1 from hOne]
  exact ⟨s2, h1.seq h2, rfl, rfl, rfl, rfl, rfl, rfl, fun r h0 hK hV hH hF hR ↦ by
    simp [s2, s1, Data.set, h0, hK, hV, hH, hF, hR]⟩

/-- Online left-to-right deduplication loop matching `dedupConstraints I.gc` (`2 ≤ m`), storing
`lbl[k]` at `tblBase + 8 + k`, `repL[r] = (rep r).lower + 1` at `tblBase + 8 + m + r`, and
temporary `tmpU[r] = (rep r).upper + 1` at `tblBase + 8 + 2 * m + r`, returning `h` in `dqExtra1`.
-/
private def syncDedupCode : Code .standard 30 :=
  .seq (.seq (ram[
        dqL2 ← dqWBase + dqN;
        dqU2 ← #8; dqU2 ← dqExtra0 + dqU2; dqL1 ← dqU2 + dqM ])
      (ram[ dqU1 ← dqL1 + dqM; dqTail ← dqM - dqOne; dqI ← #0; dqExtra1 ← #0 ]))
    (.loop (.lt dqI dqTail)
      (.seq syncDedupLoadCode
        (.seq syncDedupSearchCode
          (.seq syncDedupUpdateCode
            (ram[ dqI ← dqI + dqOne ])))))

/-- Execution certificate for `syncDedupSearchCode` (`≤ 15 * reps.length + 2` instructions). -/
private theorem exec_syncDedupSearch {baseL baseU w : ℕ} {reps : List GapConstraint}
    {c : GapConstraint} {x : Data 30}
    (hC : DeqConstEnv x) (hHd : x.regs dqHead = 0) (hFl : x.regs dqFlag = 0)
    (hE : x.regs dqExtra1 = reps.length) (hL1 : x.regs dqL1 = baseL) (hU1 : x.regs dqU1 = baseU)
    (hKey : x.regs dqKey = c.lower + 1) (hVal : x.regs dqVal = c.upper + 1)
    (hrep : ∀ r (hr : r < reps.length),
      x.mem (baseL + r) = (reps[r]'hr).lower + 1 ∧ x.mem (baseU + r) = (reps[r]'hr).upper + 1)
    (hFit : Fits w (max (baseL + reps.length) (baseU + reps.length) + 8)) :
    ∃ y, ExecWithin w syncDedupSearchCode x y (reps.length * 15 + 2) ∧
      y.mem = x.mem ∧ DeqConstEnv y ∧ y.regs dqKey = c.lower + 1 ∧ y.regs dqVal = c.upper + 1 ∧
      y.regs dqTail = x.regs dqTail ∧
      (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) ∧
      (y.regs dqFlag = 0 → ∀ t (ht : t < reps.length), reps[t]'ht ≠ c) ∧
      (y.regs dqFlag ≠ 0 → ∃ hr : y.regs dqRes < reps.length, reps[y.regs dqRes]'hr = c) := by
  let Inv : Data 30 → Prop := fun u ↦
    let r := u.regs dqHead
    r ≤ reps.length ∧ u.mem = x.mem ∧ DeqConstEnv u ∧
    u.regs dqKey = c.lower + 1 ∧ u.regs dqVal = c.upper + 1 ∧
    u.regs dqTail = x.regs dqTail ∧
    (∀ reg : Fin 30, 14 ≤ reg.1 → u.regs reg = x.regs reg) ∧
    (u.regs dqFlag = 0 → ∀ t (ht : t < r) (htl : t < reps.length), reps[t]'htl ≠ c) ∧
    (u.regs dqFlag ≠ 0 → ∃ hr : u.regs dqRes < r, ∃ hrl : u.regs dqRes < reps.length,
      reps[u.regs dqRes]'hrl = c)
  let Φ : Data 30 → ℕ := fun u ↦ (reps.length - u.regs dqHead) * 15
  have hI0 : Inv x := ⟨by rw [hHd]; omega, rfl, hC, hKey, hVal, rfl, fun _ _ ↦ rfl,
    fun _ _ ht _ ↦ by rw [hHd] at ht; omega, fun hne ↦ (hne hFl).elim⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (w := w) (cond := .lt dqHead dqExtra1)
    (body := .seq (ram[
        dqS0 ← dqL1 + dqHead; dqS0 ← *dqS0;
        dqS1 ← dqU1 + dqHead; dqS1 ← *dqS1 ])
      (.seq (.branch (.eq dqS0 dqKey)
          (.branch (.eq dqS1 dqVal) (ram[ dqFlag ← #1; dqRes ← dqHead ])
            (ram[ dqS2 ← dqZero ]))
          (ram[ dqS2 ← dqZero ]))
        (ram[ dqHead ← dqHead + dqOne ]))) Inv Φ
    (fun u hu hcu ↦ by
      rcases hu with ⟨hrle, humem, huC, huKey, huVal, huTl, huHi, huNo, huYes⟩
      set r := u.regs dqHead with hr_eq
      have hr : r < reps.length := by
        rw [Cond.holds_lt, huHi dqExtra1 (by decide), hE, ← hr_eq] at hcu; exact hcu
      have hFr1 : Fits w (baseL + r) := hFit.of_le (by omega)
      have hFr2 : Fits w (baseU + r) := hFit.of_le (by omega)
      have hFr3 : Fits w (r + 1) := hFit.of_le (by omega)
      obtain ⟨hml_r, hmu_r⟩ := hrep r hr
      have hld_r : ExecWithin (B := .standard) w (ram[
          dqS0 ← dqL1 + dqHead; dqS0 ← *dqS0;
          dqS1 ← dqU1 + dqHead; dqS1 ← *dqS1 ]) u
          ((((u.set dqS0 (baseL + r)).set dqS0 ((reps[r]'hr).lower + 1)).set
            dqS1 (baseU + r)).set dqS1 ((reps[r]'hr).upper + 1)) 4 := by
        wram_exec [show u.regs dqL1 = baseL from (huHi _ (by decide)).trans hL1, ← hr_eq,
          humem ▸ hml_r, show u.regs dqU1 = baseU from (huHi _ (by decide)).trans hU1,
          humem ▸ hmu_r]
      let ua := (((u.set dqS0 (baseL + r)).set dqS0 ((reps[r]'hr).lower + 1)).set
          dqS1 (baseU + r)).set dqS1 ((reps[r]'hr).upper + 1)
      have hbr_r : ∃ ub, ExecWithin (B := .standard) w
            (.branch (.eq dqS0 dqKey)
              (.branch (.eq dqS1 dqVal) (ram[ dqFlag ← #1; dqRes ← dqHead ])
                (ram[ dqS2 ← dqZero ]))
              (ram[ dqS2 ← dqZero ])) ua ub 7 ∧
          ub.mem = x.mem ∧ DeqConstEnv ub ∧ ub.regs dqHead = r ∧
          ub.regs dqKey = c.lower + 1 ∧ ub.regs dqVal = c.upper + 1 ∧
          ub.regs dqTail = x.regs dqTail ∧
          (∀ reg : Fin 30, 14 ≤ reg.1 → ub.regs reg = x.regs reg) ∧
          (ub.regs dqFlag = 0 → ∀ t (ht : t < r + 1) (htl : t < reps.length), reps[t]'htl ≠ c) ∧
          (ub.regs dqFlag ≠ 0 → ∃ hr' : ub.regs dqRes < r + 1, ∃ hrl : ub.regs dqRes < reps.length,
            reps[ub.regs dqRes]'hrl = c) := by
        by_cases hlEq : (reps[r]'hr).lower = c.lower
        · have hc1 : (Cond.eq dqS0 dqKey).Holds ua := by
            rw [Cond.holds_eq]; change (reps[r]'hr).lower + 1 = u.regs dqKey; rw [huKey, hlEq]
          by_cases huEq : (reps[r]'hr).upper = c.upper
          · have hc2 : (Cond.eq dqS1 dqVal).Holds ua := by
              rw [Cond.holds_eq]; change (reps[r]'hr).upper + 1 = u.regs dqVal; rw [huVal, huEq]
            have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #1; dqRes ← dqHead ]) ua
                ((ua.set dqFlag 1).set dqRes r) 2 := by
              wram_exec [show ua.regs dqHead = r from hr_eq.symm]
            have hrc : reps[r]'hr = c := by cases hc' : reps[r]'hr; cases c; simp_all
            refine ⟨_, (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 hst)).mono (by omega),
              humem, ⟨huC.hzero, huC.hone, huC.htwo⟩, hr_eq.symm, huKey, huVal, huTl,
              fun reg hreg ↦ by
                have hne : reg ≠ dqFlag ∧ reg ≠ dqRes ∧ reg ≠ dqS0 ∧ reg ≠ dqS1 := by
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
                change ((ua.set dqFlag 1).set dqRes r).regs reg = x.regs reg
                simp only [ua, Data.set, Function.update_of_ne hne.2.1,
                  Function.update_of_ne hne.1, Function.update_of_ne hne.2.2.2,
                  Function.update_of_ne hne.2.2.1]; exact huHi reg hreg,
              fun h0 ↦ by change 1 = 0 at h0; omega,
              fun _ ↦ ⟨by change r < r + 1; omega, hr, hrc⟩⟩
          · have hc2 : ¬(Cond.eq dqS1 dqVal).Holds ua := by
              rw [Cond.holds_eq]; change (reps[r]'hr).upper + 1 ≠ u.regs dqVal; rw [huVal]; omega
            have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) ua (ua.set dqS2 0) 1 :=
              by wram_exec [show ua.regs dqZero = 0 from huC.hzero]
            have hne_c : reps[r]'hr ≠ c := fun heq ↦ huEq (congrArg GapConstraint.upper heq)
            refine ⟨_, (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2 hst)).mono (by omega),
              humem, ⟨huC.hzero, huC.hone, huC.htwo⟩, hr_eq.symm, huKey, huVal, huTl,
              fun reg hreg ↦ by
                have hne : reg ≠ dqS2 ∧ reg ≠ dqS0 ∧ reg ≠ dqS1 := by
                  refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
                change (ua.set dqS2 0).regs reg = x.regs reg
                simp only [ua, Data.set, Function.update_of_ne hne.1,
                  Function.update_of_ne hne.2.2,
                    Function.update_of_ne hne.2.1]; exact huHi reg hreg,
              fun h0 t ht htl ↦ by
                by_cases htr : t = r
                · subst htr; exact hne_c
                · exact huNo h0 t (by omega) htl,
              fun hne' ↦ by
                change u.regs dqFlag ≠ 0 at hne'
                obtain ⟨hr', hrl, hget⟩ := huYes hne'
                exact ⟨by change u.regs dqRes < r + 1; omega, hrl, hget⟩⟩
        · have hc1 : ¬(Cond.eq dqS0 dqKey).Holds ua := by
            rw [Cond.holds_eq]; change (reps[r]'hr).lower + 1 ≠ u.regs dqKey; rw [huKey]; omega
          have hst : ExecWithin (B := .standard) w (ram[ dqS2 ← dqZero ]) ua (ua.set dqS2 0) 1 :=
            by wram_exec [show ua.regs dqZero = 0 from huC.hzero]
          have hne_c : reps[r]'hr ≠ c := fun heq ↦ hlEq (congrArg GapConstraint.lower heq)
          refine ⟨_, (ExecWithin.branch_neg hc1 hst).mono (by omega), humem,
            ⟨huC.hzero, huC.hone, huC.htwo⟩, hr_eq.symm, huKey, huVal, huTl,
            fun reg hreg ↦ by
              have hne : reg ≠ dqS2 ∧ reg ≠ dqS0 ∧ reg ≠ dqS1 := by
                refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
              change (ua.set dqS2 0).regs reg = x.regs reg
              simp only [ua, Data.set, Function.update_of_ne hne.1,
                Function.update_of_ne hne.2.2, Function.update_of_ne hne.2.1]; exact huHi reg hreg,
            fun h0 t ht htl ↦ by
              by_cases htr : t = r
              · subst htr; exact hne_c
              · exact huNo h0 t (by omega) htl,
            fun hne' ↦ by
              change u.regs dqFlag ≠ 0 at hne'
              obtain ⟨hr', hrl, hget⟩ := huYes hne'
              exact ⟨by change u.regs dqRes < r + 1; omega, hrl, hget⟩⟩
      obtain ⟨ub, hub, hubmem, hubC, hubHd, hubKey, hubVal, hubTl, hubHi, hubNo, hubYes⟩ := hbr_r
      have hinc : ExecWithin (B := .standard) w (ram[ dqHead ← dqHead + dqOne ]) ub
          (ub.set dqHead (r + 1)) 1 := by wram_exec [hubHd, hubC.hone]
      refine ⟨ub.set dqHead (r + 1), 12, (hld_r.seq (hub.seq hinc)).mono (by omega),
        ⟨by change r + 1 ≤ reps.length; omega, hubmem, ⟨hubC.hzero, hubC.hone, hubC.htwo⟩,
         hubKey, hubVal, hubTl, fun reg hreg ↦ by
           have hne : reg ≠ dqHead := fun h' ↦ by subst h'; simp at hreg
           simp [Data.set, hne, hubHi reg hreg], hubNo, hubYes⟩, by
          dsimp only [Φ]; change 12 + 2 + (reps.length - (r + 1)) * 15 ≤ (reps.length - r) * 15
          have : reps.length - r = (reps.length - (r + 1)) + 1 := by omega
          omega⟩) hI0
  rcases hIy with ⟨hrle, hymem, hyC, hyKey, hyVal, hyTl, hyHi, hyNo, hyYes⟩
  have hhd_eq : y.regs dqHead = reps.length := by
    rw [Cond.holds_lt, hyHi dqExtra1 (by decide), hE] at hstop; omega
  rw [hhd_eq] at hyNo hyYes
  refine ⟨y, hy.mono (by dsimp only [Φ]; rw [hHd, Nat.sub_zero]), hymem, hyC, hyKey, hyVal, hyTl,
    hyHi, fun h0 t ht ↦ hyNo h0 t ht ht,
    fun hne ↦ by obtain ⟨_, hrl, hget⟩ := hyYes hne; exact ⟨hrl, hget⟩⟩

/-- Every `dedupConstraints gc` maintains a duplicate-free list of representatives. -/
private theorem dedupConstraints_reps_nodup (gc : List GapConstraint) :
    (dedupConstraints gc).reps.Nodup := by
  have hgen : ∀ (l : List GapConstraint) (st : DedupState), st.reps.Nodup →
      (l.foldl dedupStep st).reps.Nodup := by
    intro l
    induction l with
    | nil => intro st hst; exact hst
    | cons c cs ih =>
      intro st hst
      apply ih
      simp only [dedupStep_eq]
      cases hf : findConstraintIdx c st.reps with
      | some _ => exact hst
      | none =>
        have hnotmem : c ∉ st.reps := findConstraintIdx_none_iff.mp hf
        exact List.nodup_append.mpr ⟨hst, List.nodup_singleton c, fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb; intro h; exact hnotmem (h ▸ ha)⟩
  exact hgen gc ⟨[], []⟩ List.nodup_nil

/-- Execution certificate for `syncDedupUpdateCode` (`≤ 10` instructions). -/
private theorem exec_syncDedupUpdate {I : LCSMCInstance} {tblBase k w : ℕ}
    {mem0 : ℕ → ℕ} {sb : Data 30} (hk : k < I.v.length - 1)
    (hC : DeqConstEnv sb) (hI : sb.regs dqI = k)
    (hE : sb.regs dqExtra1 = (dedupConstraints (I.gc.take k)).reps.length)
    (hU2 : sb.regs dqU2 = tblBase + 8)
    (hL1 : sb.regs dqL1 = tblBase + 8 + I.v.length)
    (hU1 : sb.regs dqU1 = tblBase + 8 + 2 * I.v.length)
    (hKey : sb.regs dqKey = (I.gc[k]'(by have := I.hgc_len; omega)).lower + 1)
    (hVal : sb.regs dqVal = (I.gc[k]'(by have := I.hgc_len; omega)).upper + 1)
    (hNo : sb.regs dqFlag = 0 → ∀ t (ht : t < (dedupConstraints (I.gc.take k)).reps.length),
      (dedupConstraints (I.gc.take k)).reps[t]'ht ≠ I.gc[k]'(by have := I.hgc_len; omega))
    (hYes : sb.regs dqFlag ≠ 0 →
      ∃ hr : sb.regs dqRes < (dedupConstraints (I.gc.take k)).reps.length,
        (dedupConstraints (I.gc.take k)).reps[sb.regs dqRes]'hr =
          I.gc[k]'(by have := I.hgc_len; omega))
    (hslbl : ∀ j (hj : j < k) (hjk : j < I.gc.length),
      sb.mem (tblBase + 8 + j) = (dedupConstraints (I.gc.take k)).labels[j]'(by
        rw [dedupConstraints_labels_length, List.length_take]; omega))
    (hsrep : ∀ r (hr : r < (dedupConstraints (I.gc.take k)).reps.length),
      sb.mem (tblBase + 8 + I.v.length + r) =
        ((dedupConstraints (I.gc.take k)).reps[r]'hr).lower + 1 ∧
      sb.mem (tblBase + 8 + 2 * I.v.length + r) =
        ((dedupConstraints (I.gc.take k)).reps[r]'hr).upper + 1)
    (hskeep : ∀ a, a < tblBase + 8 ∨
        (tblBase + 8 + I.v.length + (dedupConstraints (I.gc.take k)).reps.length ≤ a ∧
          a < tblBase + 8 + 2 * I.v.length) ∨
        tblBase + 8 + 2 * I.v.length + (dedupConstraints (I.gc.take k)).reps.length ≤ a →
      sb.mem a = mem0 a)
    (hF2m : Fits w (tblBase + 8 + 2 * I.v.length + (dedupConstraints I.gc).reps.length)) :
    let m := I.v.length
    ∃ sc, ExecWithin (B := .standard) w syncDedupUpdateCode sb sc 10 ∧
      sc.regs dqExtra1 = (dedupConstraints (I.gc.take (k + 1))).reps.length ∧
      (∀ j (hj : j < k + 1) (hjk : j < I.gc.length),
        sc.mem (tblBase + 8 + j) =
          (dedupConstraints (I.gc.take (k + 1))).labels[j]'(by
            rw [dedupConstraints_labels_length, List.length_take]; omega)) ∧
      (∀ r (hr : r < (dedupConstraints (I.gc.take (k + 1))).reps.length),
        sc.mem (tblBase + 8 + m + r) =
          ((dedupConstraints (I.gc.take (k + 1))).reps[r]'hr).lower + 1 ∧
        sc.mem (tblBase + 8 + 2 * m + r) =
          ((dedupConstraints (I.gc.take (k + 1))).reps[r]'hr).upper + 1) ∧
      (∀ a, a < tblBase + 8 ∨
          (tblBase + 8 + m + (dedupConstraints (I.gc.take (k + 1))).reps.length ≤ a ∧
            a < tblBase + 8 + 2 * m) ∨
          tblBase + 8 + 2 * m + (dedupConstraints (I.gc.take (k + 1))).reps.length ≤ a →
        sc.mem a = mem0 a) ∧
      DeqConstEnv sc ∧ (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqExtra1 → sc.regs r = sb.regs r) := by
  intro m
  have hk_gc : k < I.gc.length := by have := I.hgc_len; omega
  set stk := dedupConstraints (I.gc.take k)
  set hCur := stk.reps.length
  set c := I.gc[k]'hk_gc
  have htake_succ : I.gc.take (k + 1) = I.gc.take k ++ [c] :=
    List.take_succ_eq_append_getElem hk_gc
  have hst_succ : dedupConstraints (I.gc.take (k + 1)) = dedupStep stk c := by
    rw [htake_succ, dedupConstraints_eq, List.foldl_append]; rfl
  have hhCur_le_k : hCur ≤ k := by
    dsimp only [hCur, stk]; rw [dedupConstraints_reps_length]
    exact (List.toFinset_card_le _).trans (by simp)
  have hFtblk : Fits w (tblBase + 8 + k) := hF2m.of_le (by omega)
  by_cases hfl : 0 < sb.regs dqFlag
  · have hcf : (Cond.lt dqZero dqFlag).Holds sb := by rw [Cond.holds_lt, hC.hzero]; exact hfl
    obtain ⟨hr_lt, hget_r⟩ := hYes (by omega)
    set rFound := sb.regs dqRes with hrF_eq
    have hfc_some : findConstraintIdx c stk.reps = some rFound := by
      cases hf : findConstraintIdx c stk.reps with
      | none =>
        exfalso; exact (findConstraintIdx_none_iff.mp hf) (hget_r ▸ List.getElem_mem hr_lt)
      | some r' =>
        obtain ⟨hr', hget'⟩ := findConstraintIdx_some hf
        have hnod : stk.reps.Nodup := dedupConstraints_reps_nodup (I.gc.take k)
        rw [(List.Nodup.getElem_inj_iff hnod).mp (hget'.trans hget_r.symm)]
    have hst_eq : dedupConstraints (I.gc.take (k + 1)) = ⟨stk.reps, stk.labels ++ [rFound]⟩ := by
      rw [hst_succ, dedupStep_eq, hfc_some]
    let sb1 := (sb.set dqS0 (tblBase + 8 + k)).write (tblBase + 8 + k) rFound
    have hwr : ExecWithin (B := .standard) w (ram[ dqS0 ← dqU2 + dqI; *dqS0 ← dqRes ])
        sb sb1 2 := by wram_exec [hU2, hI, ← hrF_eq]
    have hmem1 : ∀ a, sb1.mem a = if a = tblBase + 8 + k then rFound else sb.mem a := fun a ↦ by
      change Function.update sb.mem (tblBase + 8 + k) rFound a = _
      by_cases ha : a = tblBase + 8 + k
      · subst ha; simp
      · simp [ha]
    refine ⟨sb1, (ExecWithin.branch_pos hcf hwr).mono (by omega), by rw [hst_eq]; exact hE,
      fun j hj hjk ↦ by
        rw [hmem1]
        by_cases hjk' : j = k
        · subst hjk'
          have hlen : stk.labels.length = j := by
            rw [dedupConstraints_labels_length, List.length_take]; omega
          simp [hst_eq, hlen]
        · rw [ite_eq_right (by omega), hslbl j (by omega) (by omega)]
          have hjlt : j < stk.labels.length := by
            rw [dedupConstraints_labels_length, List.length_take]; omega
          simp [hst_eq, List.getElem_append_left hjlt]; rfl,
      fun r hr ↦ by
        rw [hmem1, hmem1, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [hst_eq]; exact hsrep r (by simpa [hst_eq] using hr),
      fun a ha ↦ by
        simp only [hst_eq] at ha
        rw [hmem1, ite_eq_right (by rcases ha with h1 | ⟨h1, _⟩ | h1 <;> omega)]
        exact hskeep a ha,
      ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr0 _ ↦ by simp [sb1, Data.set, Data.write, hr0]⟩
  · have hcf : ¬(Cond.lt dqZero dqFlag).Holds sb := by rw [Cond.holds_lt, hC.hzero]; exact hfl
    have hfc_none : findConstraintIdx c stk.reps = none :=
      findConstraintIdx_none_iff.mpr fun hmem' ↦ by
        obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem'; exact hNo (by omega) t ht hget
    have hst_eq : dedupConstraints (I.gc.take (k + 1)) =
        ⟨stk.reps ++ [c], stk.labels ++ [hCur]⟩ := by rw [hst_succ, dedupStep_eq, hfc_none]
    have hCur1_le : hCur + 1 ≤ (dedupConstraints I.gc).reps.length := by
      have hcard_le : (dedupConstraints (I.gc.take (k + 1))).reps.length ≤
          (dedupConstraints I.gc).reps.length := by
        rw [dedupConstraints_reps_length, dedupConstraints_reps_length]
        refine Finset.card_le_card fun z hz ↦ ?_
        rw [List.mem_toFinset] at hz ⊢; exact List.mem_of_mem_take hz
      rw [hst_eq] at hcard_le
      simpa [hCur] using hcard_le
    have hFhCur : Fits w (tblBase + 8 + 2 * m + hCur) := hF2m.of_le (by omega)
    have hFhCur1 : Fits w (hCur + 1) := hF2m.of_le (by omega)
    let sb2 := ((((((sb.set dqS0 (tblBase + 8 + m + hCur)).write (tblBase + 8 + m + hCur)
        (c.lower + 1)).set dqS0 (tblBase + 8 + 2 * m + hCur)).write
        (tblBase + 8 + 2 * m + hCur) (c.upper + 1)).set dqS0 (tblBase + 8 + k)).write
        (tblBase + 8 + k) hCur).set dqExtra1 (hCur + 1)
    have hwr : ExecWithin (B := .standard) w (ram[
        dqS0 ← dqL1 + dqExtra1; *dqS0 ← dqKey;
        dqS0 ← dqU1 + dqExtra1; *dqS0 ← dqVal;
        dqS0 ← dqU2 + dqI; *dqS0 ← dqExtra1;
        dqExtra1 ← dqExtra1 + dqOne ]) sb sb2 7 := by
      wram_exec [hL1, hE, hKey, hU1, hVal, hU2, hI, hC.hone]
    have hmem2 : ∀ a, sb2.mem a =
        if a = tblBase + 8 + k then hCur
        else if a = tblBase + 8 + 2 * m + hCur then c.upper + 1
        else if a = tblBase + 8 + m + hCur then c.lower + 1
        else sb.mem a := fun a ↦ by
      change Function.update (Function.update (Function.update sb.mem _ _) _ _) _ _ a = _
      by_cases h1 : a = tblBase + 8 + k
      · subst h1; simp
      · rw [ite_eq_right h1, Function.update_of_ne h1]
        by_cases h2 : a = tblBase + 8 + 2 * m + hCur
        · subst h2; simp
        · rw [ite_eq_right h2, Function.update_of_ne h2]
          by_cases h3 : a = tblBase + 8 + m + hCur
          · subst h3; simp
          · rw [ite_eq_right h3, Function.update_of_ne h3]
    refine ⟨sb2, (ExecWithin.branch_neg hcf hwr).mono (by omega),
      by simp [sb2, hst_eq, hCur],
      fun j hj hjk ↦ by
        rw [hmem2]
        by_cases hjk' : j = k
        · subst hjk'
          have hlen : stk.labels.length = j := by
            rw [dedupConstraints_labels_length, List.length_take]; omega
          simp [hst_eq, hlen]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hslbl j (by omega) (by omega)]
          have hjlt : j < stk.labels.length := by
            rw [dedupConstraints_labels_length, List.length_take]; omega
          simp [hst_eq, List.getElem_append_left hjlt]; rfl,
      fun r hr ↦ by
        simp only [hst_eq, List.length_append, List.length_singleton] at hr
        rw [hmem2, hmem2]
        by_cases hrc : r = hCur
        · subst hrc
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_left rfl]
          simp [hst_eq, hCur]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [hst_eq, List.getElem_append_left (show r < stk.reps.length by omega)]
          exact hsrep r (by omega),
      fun a ha ↦ by
        simp only [hst_eq, List.length_append, List.length_singleton] at ha
        rw [hmem2, ite_eq_right (by rcases ha with h1 | ⟨h1, _⟩ | h1 <;> omega),
          ite_eq_right (by rcases ha with h1 | ⟨h1, _⟩ | h1 <;> omega),
          ite_eq_right (by rcases ha with h1 | ⟨h1, _⟩ | h1 <;> omega)]
        exact hskeep a (by rcases ha with h1 | ⟨h1, h2⟩ | h1 <;> omega),
      ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr0 hrE ↦ by simp [sb2, Data.set, Data.write, hr0, hrE]⟩

/-- Compact `tmpU[0..h-1]` (`tblBase + 8 + 2 * m + r`) downward to `repU[0..h-1]`
(`tblBase + 8 + m + h + r`) while restoring every address `≥ syncRwBase` to `0`. -/
private def syncCompactTmpUCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqS0 ← dqS0 + dqM;
      dqS1 ← dqS0 + dqExtra1; dqS2 ← dqS0 + dqM; dqHead ← #0 ])
    (.loop (.lt dqHead dqExtra1)
      (ram[
        dqIdxBase ← dqS2 + dqHead; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
        dqValBase ← dqS1 + dqHead; *dqValBase ← dqVal;
        dqHead ← dqHead + dqOne ]))

/-- Loop invariant of `syncDedupCode` after scanning `k` constraints. -/
private def SyncDedupInvAt (I : LCSMCInstance) (mem0 : ℕ → ℕ) (k : ℕ) (s : Data 30) : Prop :=
  let m := I.v.length
  let n := I.w.length
  let tblBase := 3 + 3 * m + n
  let stk := dedupConstraints (I.gc.take k)
  k ≤ m - 1 ∧ s.regs dqExtra1 = stk.reps.length ∧
  (∀ j (hj : j < k) (hjk : j < I.gc.length),
    s.mem (tblBase + 8 + j) =
      stk.labels[j]'(by rw [dedupConstraints_labels_length, List.length_take]; omega)) ∧
  (∀ r (hr : r < stk.reps.length),
    s.mem (tblBase + 8 + m + r) = (stk.reps[r]'hr).lower + 1 ∧
    s.mem (tblBase + 8 + 2 * m + r) = (stk.reps[r]'hr).upper + 1) ∧
  (∀ a, a < tblBase + 8 ∨ (tblBase + 8 + m + stk.reps.length ≤ a ∧ a < tblBase + 8 + 2 * m) ∨
    tblBase + 8 + 2 * m + stk.reps.length ≤ a → s.mem a = mem0 a) ∧
  DeqConstEnv s ∧ s.regs dqM = m ∧ s.regs dqN = n ∧
  s.regs dqVBase = 3 ∧ s.regs dqWBase = 3 + m ∧ s.regs dqExtra0 = tblBase ∧
  s.regs dqL2 = 3 + m + n ∧ s.regs dqU2 = tblBase + 8 ∧
  s.regs dqL1 = tblBase + 8 + m ∧ s.regs dqU1 = tblBase + 8 + 2 * m ∧
  s.regs dqTail = m - 1

/-- Preamble execution certificate for `syncDedupCode` (`8` instructions). -/
private theorem exec_syncDedupPre {I : LCSMCInstance} {w : ℕ} {x : Data 30}
    (hm2 : 2 ≤ I.v.length) (hC : DeqConstEnv x)
    (hM : x.regs dqM = I.v.length) (hN : x.regs dqN = I.w.length)
    (hV : x.regs dqVBase = 3) (hW : x.regs dqWBase = 3 + I.v.length)
    (hT : x.regs dqExtra0 = 3 + 3 * I.v.length + I.w.length)
    (hF2m : Fits w (3 + 3 * I.v.length + I.w.length + 8 + 2 * I.v.length +
      (dedupConstraints I.gc).reps.length)) :
    ∃ s0, ExecWithin (B := .standard) w
        (.seq (ram[ dqL2 ← dqWBase + dqN; dqU2 ← #8; dqU2 ← dqExtra0 + dqU2; dqL1 ← dqU2 + dqM ])
          (ram[ dqU1 ← dqL1 + dqM; dqTail ← dqM - dqOne; dqI ← #0; dqExtra1 ← #0 ])) x s0 8 ∧
      s0.regs dqI = 0 ∧ SyncDedupInvAt I x.mem 0 s0 := by
  set m := I.v.length
  set n := I.w.length
  set tblBase := 3 + 3 * m + n
  let p1 := (((x.set dqL2 (3 + m + n)).set dqU2 8).set dqU2 (tblBase + 8)).set
    dqL1 (tblBase + 8 + m)
  have hp1 : ExecWithin (B := .standard) w
      (ram[ dqL2 ← dqWBase + dqN; dqU2 ← #8; dqU2 ← dqExtra0 + dqU2; dqL1 ← dqU2 + dqM ])
      x p1 4 := by wram_exec [hW, hN, hT, hM]
  let p2 := (((p1.set dqU1 (tblBase + 8 + m + m)).set dqTail (m - 1)).set dqI 0).set dqExtra1 0
  have hp2 : ExecWithin (B := .standard) w
      (ram[ dqU1 ← dqL1 + dqM; dqTail ← dqM - dqOne; dqI ← #0; dqExtra1 ← #0 ]) p1 p2 4 := by
    wram_exec [show p1.regs dqL1 = tblBase + 8 + m from rfl,
      show p1.regs dqM = m from hM, show p1.regs dqOne = 1 from hC.hone]
  refine ⟨p2, hp1.seq hp2, rfl, by omega, by simp [p2, dedupConstraints_eq], fun _ hj _ ↦ by omega,
    fun _ hr ↦ by simp [dedupConstraints_eq] at hr, fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
    hM, hN, hV, hW, hT, rfl, rfl, rfl, by change tblBase + 8 + m + m = _; omega, rfl⟩

/-- Single iteration certificate for the loop body of `syncDedupCode` (`≤ 15 * h + 26`). -/
private theorem exec_syncDedupStep {I : LCSMCInstance} {w k : ℕ} {mem0 : ℕ → ℕ} {s : Data 30}
    (hk : k < I.v.length - 1) (hmem : mem0 = (Data.init I.encode : Data 30).mem)
    (hI : s.regs dqI = k) (hInv : SyncDedupInvAt I mem0 k s)
    (hFit : Fits w (3 + 3 * I.v.length + I.w.length +
      syncTotalSize I.v.length I.w.length (dedupConstraints I.gc).reps.length + 8)) :
    let h := (dedupConstraints I.gc).reps.length
    ∃ s', ExecWithin (B := .standard) w
        (.seq syncDedupLoadCode
          (.seq syncDedupSearchCode (.seq syncDedupUpdateCode (ram[ dqI ← dqI + dqOne ]))))
        s s' (15 * h + 26) ∧
      s'.regs dqI = k + 1 ∧ SyncDedupInvAt I mem0 (k + 1) s' := by
  intro h
  rcases hInv with ⟨hkle, hsE, hslbl, hsrep, hskeep, hsC, hsM, hsN, hsV, hsW, hsT,
    hsL2, hsU2, hsL1, hsU1, hsTl⟩
  set m := I.v.length
  set n := I.w.length
  set tblBase := 3 + 3 * m + n
  have hk_gc : k < I.gc.length := by have := I.hgc_len; omega
  set stk := dedupConstraints (I.gc.take k)
  set hCur := stk.reps.length
  have hhCur_le : hCur ≤ h := by
    dsimp only [hCur, stk, h]; rw [dedupConstraints_reps_length, dedupConstraints_reps_length]
    refine Finset.card_le_card fun c hc ↦ ?_
    rw [List.mem_toFinset] at hc ⊢; exact List.mem_of_mem_take hc
  have hh1 : 1 ≤ h := by
    dsimp only [h]; rw [dedupConstraints_reps_length]
    exact Finset.card_pos.mpr ⟨I.gc[k]'hk_gc, List.mem_toFinset.mpr (List.getElem_mem hk_gc)⟩
  have hn_ge : m ≤ n := I.hmn
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
  have h2m_le : 2 * m + h + 8 ≤ syncTotalSize m n h := by
    simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega
  have hFit' : Fits w (tblBase + syncTotalSize m n h + 8) := hFit
  have hF2m : Fits w (tblBase + 8 + 2 * m + h) := hFit'.of_le (by omega)
  set c := I.gc[k]'hk_gc
  have hcValid := I.hgc_valid c (List.getElem_mem hk_gc)
  have hFl : Fits w (c.lower + 1) := hFit'.of_le (by
    have := hcValid.1; have := hcValid.2; simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  have hFu : Fits w (c.upper + 1) := hFit'.of_le (by
    have := hcValid.2; simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  have hmlo : s.mem (3 + m + n + (k + k)) = c.lower := by
    rw [hskeep _ (Or.inl (by unfold tblBase; omega)), hmem]
    have heq : 3 + m + n + (k + k) = 3 + I.v.length + I.w.length + 2 * k := by omega
    rw [heq]; exact I.init_mem_gc_lower hk_gc
  have hmhi : s.mem (3 + m + n + (k + k) + 1) = c.upper := by
    rw [hskeep _ (Or.inl (by unfold tblBase; omega)), hmem]
    have heq : 3 + m + n + (k + k) + 1 = 3 + I.v.length + I.w.length + 2 * k + 1 := by omega
    rw [heq]; exact I.init_mem_gc_upper hk_gc
  obtain ⟨sa, hsa, hsamem, hsaKey, hsaVal, hsaHd, hsaFl, _, hsaKeep⟩ :=
    exec_syncDedupLoad hsC.hone hI hsL2 hmlo hmhi hFl hFu (hFit'.of_le (by omega))
  have hsaHi : ∀ r : Fin 30, r.1 ≤ 2 ∨ r = dqTail ∨ 14 ≤ r.1 → sa.regs r = s.regs r := fun r hr ↦ by
    apply hsaKeep r <;> (intro h'; subst h'; revert hr; decide)
  have hsaC : DeqConstEnv sa :=
    ⟨(hsaHi dqZero (Or.inl (by decide))).trans hsC.hzero,
     (hsaHi dqOne (Or.inl (by decide))).trans hsC.hone,
     (hsaHi dqTwo (Or.inl (by decide))).trans hsC.htwo⟩
  obtain ⟨sb, hsb, hsbmem', hsbC, hsbKey, hsbVal, hsbTl', hsbHi, hsbNo, hsbYes⟩ :=
    exec_syncDedupSearch (baseL := tblBase + 8 + m) (baseU := tblBase + 8 + 2 * m)
      (reps := stk.reps) (c := c) hsaC hsaHd hsaFl
      ((hsaHi _ (Or.inr (Or.inr (by decide)))).trans hsE)
      ((hsaHi _ (Or.inr (Or.inr (by decide)))).trans hsL1)
      ((hsaHi _ (Or.inr (Or.inr (by decide)))).trans hsU1) hsaKey hsaVal
      (fun r hr ↦ by rw [hsamem]; exact hsrep r hr)
      (hFit'.of_le (by
        change max (tblBase + 8 + m + hCur) (tblBase + 8 + 2 * m + hCur) + 8 ≤
          tblBase + syncTotalSize m n h + 8
        omega))
  have hsbHi' : ∀ r : Fin 30, 14 ≤ r.1 → sb.regs r = s.regs r := fun r hr ↦
    (hsbHi r hr).trans (hsaHi r (Or.inr (Or.inr hr)))
  have hsbmem : sb.mem = s.mem := hsbmem'.trans hsamem
  have hsbI : sb.regs dqI = k := (hsbHi' _ (by decide)).trans hI
  have hsbU2 : sb.regs dqU2 = tblBase + 8 := (hsbHi' _ (by decide)).trans hsU2
  have hsbL1 : sb.regs dqL1 = tblBase + 8 + m := (hsbHi' _ (by decide)).trans hsL1
  have hsbU1 : sb.regs dqU1 = tblBase + 8 + 2 * m := (hsbHi' _ (by decide)).trans hsU1
  have hsbTl : sb.regs dqTail = m - 1 := (hsbTl'.trans (hsaHi _ (Or.inr (Or.inl rfl)))).trans hsTl
  obtain ⟨sc, hsc, hscE, hsclbl, hscrep, hsckeep, hscC, hscKeep⟩ :=
    exec_syncDedupUpdate (I := I) (tblBase := tblBase) (k := k) (mem0 := mem0) hk
      hsbC hsbI ((hsbHi' _ (by decide)).trans hsE) hsbU2 hsbL1 hsbU1 hsbKey hsbVal hsbNo hsbYes
      (fun j hj hjk ↦ hsbmem ▸ hslbl j hj hjk) (fun r hr ↦ hsbmem ▸ hsrep r hr)
      (fun a ha ↦ hsbmem ▸ hskeep a ha) hF2m
  have hFk1 : Fits w (k + 1) := hF2m.of_le (by omega)
  have hscI : sc.regs dqI = k := (hscKeep dqI (by decide) (by decide)).trans hsbI
  have hincI : ExecWithin (B := .standard) w (ram[ dqI ← dqI + dqOne ]) sc
      (sc.set dqI (k + 1)) 1 := by wram_exec [hscI, hscC.hone]
  refine ⟨sc.set dqI (k + 1), (hsa.seq (hsb.seq (hsc.seq hincI))).mono (by omega), rfl,
    by omega, hscE, hsclbl, hscrep, hsckeep, ⟨hscC.hzero, hscC.hone, hscC.htwo⟩,
    (hscKeep dqM (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsM),
    (hscKeep dqN (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsN),
    (hscKeep dqVBase (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsV),
    (hscKeep dqWBase (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsW),
    (hscKeep dqExtra0 (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsT),
    (hscKeep dqL2 (by decide) (by decide)).trans ((hsbHi' _ (by decide)).trans hsL2),
    (hscKeep dqU2 (by decide) (by decide)).trans hsbU2,
    (hscKeep dqL1 (by decide) (by decide)).trans hsbL1,
    (hscKeep dqU1 (by decide) (by decide)).trans hsbU1,
    (hscKeep dqTail (by decide) (by decide)).trans hsbTl⟩

/-- Helper: execution of `syncDedupCode` (`≤ (m - 1) * (15 * h + 28) + 12` instructions). -/
private theorem exec_syncDedup {I : LCSMCInstance} {w : ℕ} {x : Data 30}
    (hm2 : 2 ≤ I.v.length) (hC : DeqConstEnv x)
    (hM : x.regs dqM = I.v.length) (hN : x.regs dqN = I.w.length)
    (hV : x.regs dqVBase = 3) (hW : x.regs dqWBase = 3 + I.v.length)
    (hT : x.regs dqExtra0 = 3 + 3 * I.v.length + I.w.length)
    (hmem : x.mem = (Data.init I.encode : Data 30).mem)
    (hFit : Fits w (3 + 3 * I.v.length + I.w.length +
      syncTotalSize I.v.length I.w.length (max 1 I.gc.toFinset.card) + 8)) :
    let m := I.v.length
    let n := I.w.length
    let tblBase := 3 + 3 * m + n
    let st := dedupConstraints I.gc
    let h := st.reps.length
    ∃ y, ExecWithin w syncDedupCode x y ((m - 1) * (15 * h + 28) + 12) ∧
      y.regs dqExtra1 = h ∧
      (∀ k (hk : k < I.gc.length),
        y.mem (tblBase + 8 + k) =
          st.labels[k]'(by rw [dedupConstraints_labels_length]; exact hk)) ∧
      (∀ r (hr : r < h),
        y.mem (tblBase + 8 + m + r) = (st.reps[r]'hr).lower + 1 ∧
        y.mem (tblBase + 8 + 2 * m + r) = (st.reps[r]'hr).upper + 1) ∧
      (∀ a, a < tblBase + 8 ∨ (tblBase + 8 + m + h ≤ a ∧ a < tblBase + 8 + 2 * m) ∨
        tblBase + 8 + 2 * m + h ≤ a → y.mem a = x.mem a) ∧
      DeqConstEnv y ∧ y.regs dqM = m ∧ y.regs dqN = n ∧
      y.regs dqVBase = 3 ∧ y.regs dqWBase = 3 + m ∧ y.regs dqExtra0 = tblBase := by
  intro m n tblBase st h
  have hh_eq : h = I.gc.toFinset.card := dedupConstraints_reps_length I.gc
  have hh1 : 1 ≤ h := by
    rw [hh_eq]
    have h0 : 0 < I.gc.length := by have := I.hgc_len; omega
    exact Finset.card_pos.mpr ⟨I.gc[0]'h0, List.mem_toFinset.mpr (List.getElem_mem h0)⟩
  have hmax_h : max 1 I.gc.toFinset.card = h := by rw [← hh_eq]; omega
  rw [hmax_h] at hFit
  have hn_ge : m ≤ n := I.hmn
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
  have h2m_le : 2 * m + h + 8 ≤ syncTotalSize m n h := by
    simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega
  have hFit' : Fits w (tblBase + syncTotalSize m n h + 8) := hFit
  have hF2m : Fits w (tblBase + 8 + 2 * m + h) := hFit'.of_le (by omega)
  obtain ⟨s0, hs0, hs0I, hInv0⟩ := exec_syncDedupPre hm2 hC hM hN hV hW hT hF2m
  let Inv : Data 30 → Prop := fun s ↦ ∃ k, s.regs dqI = k ∧ SyncDedupInvAt I x.mem k s
  let Φ : Data 30 → ℕ := fun s ↦ (m - 1 - s.regs dqI) * (15 * h + 28)
  obtain ⟨s1, hs1, hInv1, hstop⟩ := ExecWithin.loop_potential (w := w) (cond := .lt dqI dqTail)
    (body := .seq syncDedupLoadCode
      (.seq syncDedupSearchCode (.seq syncDedupUpdateCode (ram[ dqI ← dqI + dqOne ])))) Inv Φ
    (fun s ⟨k, hk_eq, hIk⟩ hc ↦ by
      have hsTl : s.regs dqTail = m - 1 := hIk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hk : k < m - 1 := by rw [Cond.holds_lt, hsTl, hk_eq] at hc; exact hc
      obtain ⟨s', hs', hs'I, hIs'⟩ := exec_syncDedupStep hk hmem hk_eq hIk hFit
      refine ⟨s', 15 * h + 26, hs', ⟨k + 1, hs'I, hIs'⟩, ?_⟩
      dsimp only [Φ]; rw [hs'I, hk_eq]
      have hsub : m - 1 - k = (m - 1 - (k + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, one_mul]; omega) ⟨0, hs0I, hInv0⟩
  rcases hInv1 with ⟨k1, hk1_eq, hkle1, hs1E, hs1lbl, hs1rep, hs1keep, hs1C, hs1M, hs1N, hs1V,
    hs1W, hs1T, _, _, _, _, hs1Tl⟩
  have hkeq : k1 = m - 1 := by rw [Cond.holds_lt, hs1Tl, hk1_eq] at hstop; omega
  subst hkeq
  have htake_all : I.gc.take (m - 1) = I.gc := by rw [← I.hgc_len]; exact List.take_length
  refine ⟨s1, (hs0.seq hs1).mono (by dsimp only [Φ]; rw [hs0I, Nat.sub_zero]; omega),
    (by rw [htake_all] at hs1E; exact hs1E), fun k hk ↦ ?_, fun r hr ↦ ?_, fun a ha ↦ ?_, hs1C,
    hs1M, hs1N, hs1V, hs1W, hs1T⟩
  · have h' := hs1lbl k (by have := I.hgc_len; omega) hk; simp only [htake_all] at h'; exact h'
  · have hr' : r < (dedupConstraints (I.gc.take (m - 1))).reps.length := by
      simpa only [htake_all] using hr
    have h' := hs1rep r hr'; simp only [htake_all] at h'; exact h'
  · exact hs1keep a (by simpa only [htake_all] using ha)

/-- Helper: execution of `syncCompactTmpUCode` (`≤ 8 * h + 10` instructions), moving `tmpU[0..h-1]`
into `repU[0..h-1]` and restoring every address `≥ syncRwBase` to `0`. -/
private theorem exec_syncCompactTmpU {tblBase m n h w : ℕ} {valU : ℕ → ℕ} {x : Data 30}
    (hhlm : h < m) (hh1 : 1 ≤ h) (hmn : m ≤ n) (hC : DeqConstEnv x)
    (hM : x.regs dqM = m) (hT : x.regs dqExtra0 = tblBase) (hH : x.regs dqExtra1 = h)
    (htmpU : ∀ r < h, x.mem (tblBase + 8 + 2 * m + r) = valU r)
    (hzeroOther : ∀ a, syncRwBase tblBase m h ≤ a →
      (a < tblBase + 8 + 2 * m ∨ tblBase + 8 + 2 * m + h ≤ a) → x.mem a = 0)
    (hFit : Fits w (tblBase + syncTotalSize m n h + 8)) :
    ∃ y, ExecWithin w syncCompactTmpUCode x y (8 * h + 10) ∧
      (∀ r < h, y.mem (tblBase + 8 + m + h + r) = valU r) ∧
      (∀ a < tblBase + 8 + m + h, y.mem a = x.mem a) ∧
      (∀ a, syncRwBase tblBase m h ≤ a → y.mem a = 0) ∧
      DeqConstEnv y ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → y.regs reg = x.regs reg) := by
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hblk_le : deq2DSize m n ≤ h * deq2DSize m n := Nat.le_mul_of_pos_left _ hh1
  have h3mn : 3 * m * n = m * n + 2 * m * n := by ring
  have hF2m : Fits w (tblBase + 8 + 2 * m + h) :=
    hFit.of_le (by simp only [syncTotalSize_eq, deq2DSize_eq] at *; omega)
  let s0 := (((((x.set dqS0 8).set dqS0 (tblBase + 8)).set dqS0 (tblBase + 8 + m)).set
    dqS1 (tblBase + 8 + m + h)).set dqS2 (tblBase + 8 + m + m)).set dqHead 0
  have hs0 : ExecWithin (B := .standard) w (ram[
      dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqS0 ← dqS0 + dqM;
      dqS1 ← dqS0 + dqExtra1; dqS2 ← dqS0 + dqM; dqHead ← #0 ]) x s0 6 := by
    wram_exec [hT, hM, hH]
  have hs0Hi : ∀ reg : Fin 30, 14 ≤ reg.1 → s0.regs reg = x.regs reg := fun reg hreg ↦ by
    have hne : reg ≠ dqS0 ∧ reg ≠ dqS1 ∧ reg ≠ dqS2 ∧ reg ≠ dqHead := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
    simp only [s0, Data.set, Function.update_of_ne hne.2.2.2, Function.update_of_ne hne.2.2.1,
      Function.update_of_ne hne.2.1, Function.update_of_ne hne.1]
  let Inv : Data 30 → Prop := fun s ↦
    let k := s.regs dqHead
    k ≤ h ∧ s.regs dqS1 = tblBase + 8 + m + h ∧ s.regs dqS2 = tblBase + 8 + 2 * m ∧
    (∀ r < k, s.mem (tblBase + 8 + m + h + r) = valU r) ∧
    (∀ r, k ≤ r → r < h → s.mem (tblBase + 8 + 2 * m + r) = valU r) ∧
    (∀ a < tblBase + 8 + m + h, s.mem a = x.mem a) ∧
    (∀ a, syncRwBase tblBase m h ≤ a → (a < tblBase + 8 + 2 * m + k ∨ tblBase + 8 + 2 * m + h ≤ a) →
      s.mem a = 0) ∧
    DeqConstEnv s ∧ (∀ reg : Fin 30, 14 ≤ reg.1 → s.regs reg = x.regs reg)
  let Φ : Data 30 → ℕ := fun s ↦ (h - s.regs dqHead) * 8
  have hInv0 : Inv s0 := ⟨by change 0 ≤ h; omega, rfl, by change tblBase + 8 + m + m = _; omega,
    fun _ hr ↦ by change _ < 0 at hr; omega, fun r _ hr ↦ htmpU r hr, fun _ _ ↦ rfl,
    fun a ha1 ha2 ↦ by change a < tblBase + 8 + 2 * m + 0 ∨ _ at ha2; exact hzeroOther a ha1 ha2,
    ⟨hC.hzero, hC.hone, hC.htwo⟩, hs0Hi⟩
  obtain ⟨s1, hs1, hInv1, hstop⟩ := ExecWithin.loop_potential (w := w)
    (cond := .lt dqHead dqExtra1)
    (body := ram[
      dqIdxBase ← dqS2 + dqHead; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
      dqValBase ← dqS1 + dqHead; *dqValBase ← dqVal; dqHead ← dqHead + dqOne ]) Inv Φ
    (fun s hI hc ↦ by
      rcases hI with ⟨hkle, hsS1, hsS2, hdst, hsrc, hlow, hhi0, hsC, hsHi⟩
      set r := s.regs dqHead with hr_eq
      have hr : r < h := by
        rw [Cond.holds_lt, hsHi dqExtra1 (by decide), hH, ← hr_eq] at hc; exact hc
      have hFr1 : Fits w (tblBase + 8 + 2 * m + r) := hF2m.of_le (by omega)
      have hFr2 : Fits w (tblBase + 8 + m + h + r) := hF2m.of_le (by omega)
      have hFr3 : Fits w (r + 1) := hF2m.of_le (by omega)
      let sn := (((((s.set dqIdxBase (tblBase + 8 + 2 * m + r)).set dqVal (valU r)).write
          (tblBase + 8 + 2 * m + r) 0).set dqValBase (tblBase + 8 + m + h + r)).write
          (tblBase + 8 + m + h + r) (valU r)).set dqHead (r + 1)
      have hstep : ExecWithin (B := .standard) w (ram[
          dqIdxBase ← dqS2 + dqHead; dqVal ← *dqIdxBase; *dqIdxBase ← dqZero;
          dqValBase ← dqS1 + dqHead; *dqValBase ← dqVal; dqHead ← dqHead + dqOne ]) s sn 6 := by
        wram_exec [hsS2, ← hr_eq, hsrc r le_rfl hr, hsC.hzero, hsS1, hsC.hone]
      have hsnmem : sn.mem = Function.update (Function.update s.mem (tblBase + 8 + 2 * m + r) 0)
          (tblBase + 8 + m + h + r) (valU r) := rfl
      refine ⟨sn, 6, hstep, ⟨by change r + 1 ≤ h; omega, hsS1, hsS2,
        fun r0 hr0 ↦ by
          change r0 < r + 1 at hr0; rw [hsnmem]
          by_cases hrr : r0 = r
          · subst hrr; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdst r0 (by omega),
        fun r0 hr01 hr02 ↦ by
          change r + 1 ≤ r0 at hr01; rw [hsnmem, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hsrc r0 (by omega) hr02,
        fun a ha ↦ by
          rw [hsnmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlow a ha,
        fun a ha1 ha2 ↦ by
          change a < tblBase + 8 + 2 * m + (r + 1) ∨ _ at ha2
          rw [hsnmem, Function.update_of_ne (by simp only [syncRwBase_eq] at ha1; omega)]
          by_cases hae : a = tblBase + 8 + 2 * m + r
          · rw [hae, Function.update_self]
          · rw [Function.update_of_ne hae]; exact hhi0 a ha1 (by omega),
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
        fun reg hreg ↦ by
          have hne : reg ≠ dqIdxBase ∧ reg ≠ dqValBase ∧ reg ≠ dqVal ∧ reg ≠ dqHead := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h'; subst h'; simp at hreg)
          change sn.regs reg = x.regs reg
          simp only [sn, Data.set, Data.write, Function.update_of_ne hne.2.2.2,
            Function.update_of_ne hne.2.1, Function.update_of_ne hne.2.2.1,
            Function.update_of_ne hne.1]
          exact hsHi reg hreg⟩, by
            dsimp only [Φ]; change 6 + 2 + (h - (r + 1)) * 8 ≤ (h - r) * 8
            have : h - r = (h - (r + 1)) + 1 := by omega
            omega⟩) hInv0
  rcases hInv1 with ⟨_, _, _, hdst1, _, hlow1, hhi1, hs1C, hs1Hi⟩
  have hheq : s1.regs dqHead = h := by
    rw [Cond.holds_lt, hs1Hi dqExtra1 (by decide), hH] at hstop; omega
  rw [hheq] at hdst1 hhi1
  exact ⟨s1, (hs0.seq hs1).mono (by dsimp only [Φ]; change 6 + ((h - 0) * 8 + 2) ≤ _; omega),
    hdst1, hlow1, fun a ha ↦ hhi1 a ha (by omega), hs1C, hs1Hi⟩

private def lcsSyncCode : Code .standard 30 :=
  .seq (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqVBase ← #3; dqWBase ← dqVBase + dqM;
      dqExtra0 ← dqWBase + dqN; dqExtra0 ← dqExtra0 + dqM; dqExtra0 ← dqExtra0 + dqM;
      dqAns ← #0 ])
    (.branch (.lt dqZero dqM)
      (.branch (.lt dqOne dqM)
        (.seq syncDedupCode (.seq syncCompactTmpUCode (.seq syncWriteHdrCode syncDPCode)))
        syncLenOneCode)
      (ram[ dqAns ← #0 ]))

/-- 30-register standard-basis Word-RAM program for **Theorem 3 (`thm:sync`)**: `LCS-O(1)C-SYNC`
in `O(h * N)` time linear in `h = I.gc.toFinset.card`. -/
public def lcsSyncProgram : Program .standard 30 :=
  lcsSyncCode.program dqAns

/-- Exact time-and-correctness certificate for `lcsSyncProgram` on every synchronized
`LCSMCInstance`. -/
public theorem computesInTime_lcsSyncProgram :
    lcsSyncProgram.ComputesInTime
      (fun _ (I : { I : LCSMCInstance // IsSynchronizedGC I.gc }) ↦ I.1.encode)
      (fun I _ ↦ 360 * (I.1.gc.toFinset.card + 1) * (I.1.v.length * I.1.w.length) +
        30 * I.1.w.length + 120)
      (fun I w ↦ I.1.FitsWidthSync w)
      (fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) := by
  unfold lcsSyncProgram
  refine lcsSyncCode.computesInTime_program
    (encode := fun _ (I : { I : LCSMCInstance // IsSynchronizedGC I.gc }) ↦ I.1.encode)
    (time := fun I _ ↦ 360 * (I.1.gc.toFinset.card + 1) * (I.1.v.length * I.1.w.length) +
      30 * I.1.w.length + 119)
    (allowed := fun I w ↦ I.1.FitsWidthSync w)
    (f := fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) dqAns fun ⟨I, hsync⟩ w hw _ ↦ ?_
  rcases hw with ⟨hFitAll, hFv, hFw⟩
  set m := I.v.length
  set n := I.w.length
  set tblBase := 3 + 3 * m + n
  let s0 : Data 30 :=
    (((((((((((Data.init I.encode : Data 30).set dqZero 0).set dqOne 1).set dqTwo 2).set
      dqM m).set dqN n).set dqVBase 3).set dqWBase (3 + m)).set
      dqExtra0 (3 + m + n)).set dqExtra0 (3 + m + n + m)).set
      dqExtra0 (3 + m + n + m + m)).set dqAns 0
  have hpre : ExecWithin (B := .standard) w (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqVBase ← #3; dqWBase ← dqVBase + dqM;
      dqExtra0 ← dqWBase + dqN; dqExtra0 ← dqExtra0 + dqM; dqExtra0 ← dqExtra0 + dqM;
      dqAns ← #0 ]) (.init I.encode) s0 11 := by
    have hFm : Fits w m := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFn : Fits w n := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have hFt : Fits w (3 + m + n + m + m) := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
    have h0 : (Data.init I.encode : Data 30).mem 1 = m := I.init_mem_m
    have h1 : (Data.init I.encode : Data 30).mem 2 = n := I.init_mem_n
    wram_exec [h0, h1]
  have hs0T : s0.regs dqExtra0 = tblBase := by change 3 + m + n + m + m = 3 + 3 * m + n; omega
  have hs0C : DeqConstEnv s0 := ⟨rfl, rfl, rfl⟩
  by_cases hm0 : m = 0
  · have hc0 : ¬(Cond.lt dqZero dqM).Holds s0 := by rw [Cond.holds_lt]; change ¬(0 < m); omega
    have hnoop : ExecWithin (B := .standard) w (ram[ dqAns ← #0 ]) s0 (s0.set dqAns 0) 1 := by
      wram_exec
    have hlcs0 : lcsMCLength I.v I.w I.gc = 0 := by
      have := lcsMCLength_le_left I.v I.w I.gc; omega
    exact ⟨_, (hpre.seq (ExecWithin.branch_neg hc0 hnoop)).mono (by omega), by rw [hlcs0]; rfl⟩
  · have hc0 : (Cond.lt dqZero dqM).Holds s0 := by rw [Cond.holds_lt]; change 0 < m; omega
    by_cases hm1 : 1 < m
    · have hc1 : (Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; change 1 < m; exact hm1
      set st := dedupConstraints I.gc
      set h := st.reps.length
      have hh_eq : h = I.gc.toFinset.card := dedupConstraints_reps_length I.gc
      have hh1 : 1 ≤ h := by
        rw [hh_eq]
        have h0 : 0 < I.gc.length := by have := I.hgc_len; omega
        exact Finset.card_pos.mpr ⟨I.gc[0]'h0, List.mem_toFinset.mpr (List.getElem_mem h0)⟩
      have hh_lt_m : h < m := by
        rw [hh_eq]; have := List.toFinset_card_le I.gc; have := I.hgc_len; omega
      have hmax_h : max 1 I.gc.toFinset.card = h := by rw [← hh_eq]; omega
      have hFitH : Fits w (tblBase + syncTotalSize m n h + 8) := by rwa [hmax_h] at hFitAll
      obtain ⟨s1, hs1, hs1E, hs1lbl, hs1rep, hs1keep, hs1C, hs1M, hs1N, hs1V, hs1W, hs1T⟩ :=
        exec_syncDedup (I := I) (x := s0) (by omega) hs0C rfl rfl rfl rfl hs0T rfl hFitAll
      have hzero_hi : ∀ a, syncRwBase tblBase m h ≤ a →
          (a < tblBase + 8 + 2 * m ∨ tblBase + 8 + 2 * m + h ≤ a) → s1.mem a = 0 := by
        intro a ha1 ha2
        have hdisj : a < tblBase + 8 ∨ (tblBase + 8 + m + h ≤ a ∧ a < tblBase + 8 + 2 * m) ∨
            tblBase + 8 + 2 * m + h ≤ a := by
          rcases ha2 with hlt | hge
          · exact Or.inr (Or.inl ⟨by simp only [syncRwBase_eq] at ha1; omega, hlt⟩)
          · exact Or.inr (Or.inr hge)
        rw [hs1keep a hdisj]
        exact Data.init_mem_of_length_lt (r := 30) (by
          rw [I.length_encode]; have := I.hgc_len; simp only [syncRwBase_eq, tblBase] at ha1; omega)
      let repFn : ℕ → GapConstraint := fun r ↦ if hr : r < h then st.reps[r]'hr else ⟨0, 0⟩
      let lblFn : ℕ → ℕ := fun k ↦
        if hk : k < I.gc.length then
          st.labels[k]'(by rw [dedupConstraints_labels_length]; exact hk)
        else 0
      obtain ⟨s2, hs2, hs2repU, hs2low, hs2zero, hs2C, hs2Hi⟩ := exec_syncCompactTmpU
        (valU := fun r ↦ (repFn r).upper + 1) hh_lt_m hh1 I.hmn hs1C hs1M hs1T hs1E
        (fun r hr ↦ by dsimp only [repFn]; rw [dite_eq_left hr]; exact (hs1rep r hr).2)
        hzero_hi hFitH
      obtain ⟨s3, hs3, hs3hh, hs3blk, hs3deq, hs3rLB, hs3rUB, hs3rHB, hs3rTB, hs3mB, hs3Mod,
        hs3C, hs3Hi⟩ := exec_syncWriteHdr hh1 hs2C ((hs2Hi _ (by decide)).trans hs1M)
        ((hs2Hi _ (by decide)).trans hs1N) ((hs2Hi _ (by decide)).trans hs1T)
        ((hs2Hi _ (by decide)).trans hs1E) hFitH
      have hs3_ge8 : ∀ a, tblBase + 8 ≤ a → s3.mem a = s2.mem a := fun a ha ↦
        hs3Mod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega
      have hs3_lt : ∀ a < tblBase, s3.mem a = (Data.init I.encode : Data 30).mem a := fun a ha ↦ by
        rw [hs3Mod a fun hm ↦ by simp only [Block.mem_footprint, Block.Owns] at hm; omega]
        rw [hs2low a (by omega)]
        exact hs1keep a (Or.inl (by omega))
      have hRO3 : SyncReadOnlyInv tblBase 3 (3 + m) m n h I.v I.w repFn lblFn s3.mem :=
        ⟨hs3hh, hs3blk, hs3deq, hs3rLB, hs3rUB, hs3rHB, hs3rTB, hs3mB,
         fun k hk ↦ by
           have hkg : k < I.gc.length := by have := I.hgc_len; omega
           rw [hs3_ge8 _ (by omega), hs2low _ (by omega), hs1lbl k hkg]
           dsimp only [lblFn]; rw [dite_eq_left hkg]
           exact ⟨rfl, (dedupConstraints_get I.gc hkg).1⟩,
         fun r hr ↦ by
           rw [hs3_ge8 _ (by omega), hs2low _ (by omega)]
           dsimp only [repFn]; rw [dite_eq_left hr]; exact (hs1rep r hr).1,
         fun r hr ↦ by rw [hs3_ge8 _ (by omega)]; exact hs2repU r hr,
         fun i hi ↦ by rw [hs3_lt _ (by unfold tblBase; omega)]; exact I.init_mem_v hi,
         fun j hj ↦ by rw [hs3_lt _ (by unfold tblBase; omega)]; exact I.init_mem_w hj,
         by simp only [syncRwBase_eq, tblBase]; omega, by simp only [syncRwBase_eq, tblBase]; omega⟩
      have hvalid_rep : ∀ r < h, (repFn r).Valid n := fun r hr ↦ by
        dsimp only [repFn]; rw [dite_eq_left hr]
        exact I.hgc_valid _ (dedupConstraints_mem_gc (List.getElem_mem hr))
      obtain ⟨y, hy, hyAns, _⟩ := exec_syncDP (by omega) (by have := I.hmn; omega) hh1 rfl rfl
        hvalid_rep hs3C ((hs3Hi _ (by decide)).trans ((hs2Hi _ (by decide)).trans hs1M))
        ((hs3Hi _ (by decide)).trans ((hs2Hi _ (by decide)).trans hs1N))
        ((hs3Hi _ (by decide)).trans ((hs2Hi _ (by decide)).trans hs1V))
        ((hs3Hi _ (by decide)).trans ((hs2Hi _ (by decide)).trans hs1W))
        ((hs3Hi _ (by decide)).trans ((hs2Hi _ (by decide)).trans hs1T))
        hRO3 (fun k _ ↦ by
          rw [hs3_ge8 _ (by simp only [syncRwBase_eq]; omega)]
          exact hs2zero _ (by change syncRwBase tblBase m h ≤ _; simp only [syncRwBase_eq]; omega))
        (fun i hi ↦ hFv _ (List.getElem_mem hi)) (fun j hj ↦ hFw _ (List.getElem_mem hj)) hFitH
      let cls : Fin I.gc.length → Fin h := fun k ↦
        ⟨st.labels[k.1]'(by rw [dedupConstraints_labels_length]; exact k.2),
          (dedupConstraints_get I.gc k.2).1⟩
      have hpart := dedupConstraints_isPartitionSynchronizedGC hsync
      have hEqLcs : matMaxPrefix (syncCellBest I.v I.w h repFn lblFn) n (m * n) =
          lcsMCLength I.v I.w I.gc :=
        matMaxPrefix_syncCellBest_eq_lcsMCLength (rep := repFn) (lbl := lblFn) I hpart
          (fun k hk ↦ by dsimp only [lblFn, cls]; rw [dite_eq_left hk])
          (fun k hk ↦ by
            dsimp only [repFn, lblFn]; rw [dite_eq_left hk,
              dite_eq_left (dedupConstraints_get I.gc hk).1]
            exact (dedupConstraints_get I.gc hk).2.symm)
          (fun r hr ↦ (hvalid_rep r hr).1)
      have hmn1 : 1 ≤ m * n := Nat.mul_pos (by omega) (by have := I.hmn; omega)
      have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m (by have := I.hmn; omega)
      have hmh_le : m * h ≤ h * (m * n) := by
        have := Nat.mul_le_mul_left h hm_le; rw [Nat.mul_comm h m] at this; exact this
      have hT : 11 + (2 + (2 + ((m - 1) * (15 * h + 28) + 12 + (8 * h + 10) + 36 +
          (m * (n * (260 * h + 60) + 7 * h + 20) + 4)))) ≤
          360 * (I.gc.toFinset.card + 1) * (m * n) + 30 * n + 119 := by
        have h1 : (m - 1) * (15 * h + 28) ≤ 15 * (m * h) + 28 * m := by
          have := Nat.mul_le_mul_right (15 * h + 28) (Nat.sub_le m 1)
          have h2 : m * (15 * h + 28) = 15 * (m * h) + 28 * m := by ring
          omega
        have h2 : m * (n * (260 * h + 60) + 7 * h + 20) =
            260 * (h * (m * n)) + 60 * (m * n) + 7 * (m * h) + 20 * m := by ring
        have h3 : 360 * (I.gc.toFinset.card + 1) * (m * n) =
            360 * (h * (m * n)) + 360 * (m * n) := by rw [← hh_eq]; ring
        have h4 : h ≤ h * (m * n) := Nat.le_mul_of_pos_right h hmn1
        omega
      refine ⟨y, (hpre.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_pos hc1
        (hs1.seq (hs2.seq (hs3.seq hy)))))).mono (by
          change 11 + (((m - 1) * (15 * h + 28) + 12) + ((8 * h + 10) +
            (36 + (m * (n * (260 * h + 60) + 7 * h + 20) + 4))) + 1 + 1) ≤
            360 * (I.gc.toFinset.card + 1) * (m * n) + 30 * n + 119
          omega), by rw [hyAns, hEqLcs]⟩
    · have hc1 : ¬(Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; change ¬(1 < m); exact hm1
      have hm_eq : m = 1 := by omega
      have hFit1 : Fits w (3 + m + n + 8) := hFitAll.of_le (by simp only [syncTotalSize_eq]; omega)
      obtain ⟨y, hy, hyAns⟩ := exec_syncLenOne (vBase := 3) (wBase := 3 + m) (n := n)
        hm_eq rfl hs0C rfl rfl rfl
        (I.init_mem_v (r := 30) (i := 0) (by omega))
        (fun j hj ↦ I.init_mem_w (r := 30) hj) hFit1
      have hgc0 : I.gc.length = 0 := by have := I.hgc_len; omega
      refine ⟨y, (hpre.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_neg hc1 hy))).mono
        (by omega), by rw [hyAns, lcsMCLength_of_length_one hm_eq hgc0]⟩

/-- **Theorem 3 (`thm:sync`, `main.tex:404-406`)**: `LCS-O(1)C-SYNC` is uniformly computable on a
standard-basis Word-RAM in `O((h + 1) * N + n + 1)` instructions, where `h = I.gc.toFinset.card`.
-/
public theorem uniformComputableInTime_lcsSync :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance // IsSynchronizedGC I.gc } ↦ lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 360 * (I.1.gc.toFinset.card + 1) * (I.1.v.length * I.1.w.length) +
        30 * I.1.w.length + 120)
      (fun I w ↦ I.1.FitsWidthSync w) :=
  ⟨30, lcsSyncProgram, computesInTime_lcsSyncProgram, fun I ↦ LCSMCInstance.inputAdmissibleSync I.1⟩

/-- Exact linear-in-`h` `O(h * N)` specialization of **Theorem 3 (`thm:sync`, `main.tex:404-406`)**
for all instances with `2 ≤ |v|` (hence `h = I.gc.toFinset.card ≥ 1` and `N = |v| * |w| ≥ 4`):
at most `800 * h * N` standard-basis Word-RAM instructions. -/
public theorem uniformComputableInTime_lcsSync_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance // IsSynchronizedGC I.gc ∧ 2 ≤ I.v.length } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 800 * I.1.gc.toFinset.card * (I.1.v.length * I.1.w.length))
      (fun I w ↦ I.1.FitsWidthSync w) := by
  refine ⟨30, lcsSyncProgram, ?_, fun I ↦ LCSMCInstance.inputAdmissibleSync I.1⟩
  intro ⟨I, hsync, hm2⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsSyncProgram ⟨I, hsync⟩ w hw hif
  refine ⟨t, ht, htle.trans ?_⟩
  set h := I.gc.toFinset.card
  set m := I.v.length
  set n := I.w.length
  have hh1 : 1 ≤ h := by
    have h0 : 0 < I.gc.length := by have := I.hgc_len; omega
    exact Finset.card_pos.mpr ⟨I.gc[0]'h0, List.mem_toFinset.mpr (List.getElem_mem h0)⟩
  have hn2 : 2 ≤ n := hm2.trans I.hmn
  have hN4 : 4 ≤ m * n := Nat.mul_le_mul hm2 hn2
  have hn_le : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hN_le : m * n ≤ h * (m * n) := Nat.le_mul_of_pos_left _ hh1
  have hN_le440 : 440 * (m * n) ≤ 440 * (h * (m * n)) := Nat.mul_le_mul_left 440 hN_le
  have h1 : 360 * (h + 1) * (m * n) = 360 * (h * (m * n)) + 360 * (m * n) := by ring
  have h2 : 800 * h * (m * n) = 800 * (h * (m * n)) := by ring
  change 360 * (h + 1) * (m * n) + 30 * n + 120 ≤ 800 * h * (m * n)
  omega

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness for **Theorem 3 (`thm:sync`)** on a concrete non-constant synchronized
instance with `h = 2` distinct constraints (`⟨0, 1⟩` and `⟨0, 2⟩`), `|v| = 4`, `|w| = 6`, and
`lcsMCLength = 3`. -/
public theorem lcsSync_nonvacuity_witness :
    ∃ I : LCSMCInstance, IsSynchronizedGC I.gc ∧ I.gc.toFinset.card = 2 ∧
      I.v.length = 4 ∧ I.w.length = 6 ∧ lcsMCLength I.v I.w I.gc = 3 ∧
      ∃ w, I.FitsWidthSync w ∧
        ∃ t, Executes w lcsSyncProgram (.init I.encode) 3 t ∧
          t ≤ 800 * I.gc.toFinset.card * (I.v.length * I.w.length) := by
  let c0 : GapConstraint := ⟨0, 1⟩
  let c1 : GapConstraint := ⟨0, 2⟩
  let I : LCSMCInstance := {
    v := [1, 9, 2, 3]
    w := [1, 8, 2, 8, 8, 3]
    gc := [c0, c1, c1]
    hmn := by decide
    hgc_len := rfl
    hgc_valid := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  }
  have hsync : IsSynchronizedGC I.gc := by
    intro i j hi hj hij hEq d hjd
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by simp [I] at hi; omega
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by simp [I] at hj; omega
    rcases hcases with rfl | rfl | rfl <;> rcases hjc with rfl | rfl | rfl
    all_goals try omega
    all_goals try exact GapConstraint.subset_refl _
    all_goals simp [I, c0, c1] at hEq
    have hd : d = 0 := by simp [I] at hjd; omega
    subst hd
    exact ⟨by simp [I, c0, c1], by simp [I, c0, c1]⟩
  have hcard : I.gc.toFinset.card = 2 := by
    have hset : I.gc.toFinset = {c0, c1} := by ext g; simp [I]
    have hne : c0 ≠ c1 := fun h ↦ by have := congrArg GapConstraint.upper h; simp [c0, c1] at this
    rw [hset, Finset.card_pair hne]
  have hle3 : lcsMCLength I.v I.w I.gc ≤ 3 := by
    have hG := isGreatest_lcsMCLength I.v I.w I.gc
    by_contra hgt
    have h4 : HasCommonGCSubseqOfLen I.v I.w I.gc 4 :=
      hasCommonGCSubseqOfLen_mono (by omega) hG.1
    obtain ⟨s, hs, ⟨ev, hev, _⟩, ⟨ew, hew, _⟩⟩ := h4
    have hsurj : (ev ⟨1, by omega⟩).1 = 1 := by
      have h1 : (ev ⟨0, by omega⟩).1 < (ev ⟨1, by omega⟩).1 :=
        ev.strictMono (show (⟨0, by omega⟩ : Fin s.length) < ⟨1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have h2 : (ev ⟨1, by omega⟩).1 < (ev ⟨2, by omega⟩).1 :=
        ev.strictMono (show (⟨1, by omega⟩ : Fin s.length) < ⟨2, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have h3 : (ev ⟨2, by omega⟩).1 < (ev ⟨3, by omega⟩).1 :=
        ev.strictMono (show (⟨2, by omega⟩ : Fin s.length) < ⟨3, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have h4' := (ev ⟨3, by omega⟩).2
      simp only [I, List.length_cons, List.length_nil] at h4'
      omega
    have h9v : (subseqOf I.v ev)[1]'(by simp; omega) = 9 := by
      rw [getElem_subseqOf]; simp only [hsurj]; rfl
    have h9w : (subseqOf I.w ew)[1]'(by simp; omega) = I.w[(ew ⟨1, by omega⟩).1] :=
      getElem_subseqOf I.w ew 1 (by simp; omega)
    have h12 : (subseqOf I.v ev)[1]'(by simp; omega) = (subseqOf I.w ew)[1]'(by simp; omega) := by
      have := congrArg (fun l ↦ l[1]?) (hev.trans hew.symm)
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at this
      exact Option.some.inj this
    have hmem9 : 9 ∈ I.w := by
      rw [← h9v, h12, h9w]; exact List.getElem_mem _
    simp [I] at hmem9
  have hge3 : 3 ≤ lcsMCLength I.v I.w I.gc := by
    have h3 : HasCommonGCSubseqOfLen I.v I.w I.gc 3 := by
      let fv : Fin 3 → ℕ := ![0, 2, 3]
      let fw : Fin 3 → ℕ := ![0, 2, 5]
      let ev : Fin 3 ↪o Fin 4 :=
        ⟨⟨fun r ↦ ⟨fv r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fv] at h ⊢⟩,
         fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
      let ew : Fin 3 ↪o Fin 6 :=
        ⟨⟨fun r ↦ ⟨fw r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fw] at h ⊢⟩,
         fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
      refine ⟨[1, 2, 3], rfl, ⟨ev, ?_, ?_⟩, ⟨ew, ?_, ?_⟩⟩
      · apply List.ext_getElem (by simp)
        intro r hr _
        rw [getElem_subseqOf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr; omega) with rfl | rfl | rfl <;> rfl
      · refine ⟨by decide, fun r hr _ ↦ ?_⟩
        rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
        · change 0 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 1; omega
        · change 0 ≤ 3 - 2 - 1 ∧ 3 - 2 - 1 ≤ 2; omega
      · apply List.ext_getElem (by simp)
        intro r hr _
        rw [getElem_subseqOf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr; omega) with rfl | rfl | rfl <;> rfl
      · refine ⟨by decide, fun r hr _ ↦ ?_⟩
        rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
        · change 0 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 1; omega
        · change 0 ≤ 5 - 2 - 1 ∧ 5 - 2 - 1 ≤ 2; omega
    exact (isGreatest_lcsMCLength I.v I.w I.gc).2 h3
  have hlcs : lcsMCLength I.v I.w I.gc = 3 := by omega
  obtain ⟨w, hw, hif⟩ := LCSMCInstance.inputAdmissibleSync I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsSyncProgram ⟨I, hsync⟩ w hw hif
  refine ⟨I, hsync, hcard, rfl, rfl, hlcs, w, hw, t, hlcs ▸ ht, ?_⟩
  dsimp only at htle; rw [hcard] at htle ⊢
  simp only [I, List.length_cons, List.length_nil] at htle ⊢; omega


end Papers.arxiv_2304_05270
