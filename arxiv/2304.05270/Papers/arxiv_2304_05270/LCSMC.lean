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

public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2304_05270.LCSMCModel
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_05270.LCSMCKernels
import Papers.arxiv_2304_05270.RAMUtil

/-!
# Lemma 1 (`lem:specc`): Word-RAM `O(N k)` Algorithm for `LCS-MC`

This module assembles the `O(N k)` standard-basis Word-RAM algorithm for `LCS-MC`
(Lemma 1, `lem:specc`, `main.tex:291-293`), where `N = |v| * |w|` and `k = lcsMCLength v w gc`,
from the four `O(N)` matrix kernels verified in `LCSMCKernels.lean`.

Starting from the binary DP matrix `M_1`, each phase computes the horizontal sliding-window sum `A`
(`rowWinSum`) and the vertical sliding-window sum `B` (`boxWinSum`), builds `M_{p+1}`, swaps the
active matrix pointers, and stops immediately when `M_{p+1}` contains no `1` (or `p = |v|`). Thus
the outer loop executes at most `k` phases.

## Main definitions

* `lcsmcProgram`: fixed `Program .standard 24` computing `lcsMCLength I.v I.w I.gc`.

## Main results

* `computesInTime_lcsmcProgram`: `lcsmcProgram` computes `lcsMCLength` in at most
  `200 * (|v| * |w| + |v| + |w| + 1) * (lcsMCLength I.v I.w I.gc + 1)` standard-basis
  instructions at every fitting word width.
* `uniformComputableInTime_lcsMCLength`: `UniformComputableInTime .standard` certificate for
  `LCS-MC` on all `LCSMCInstance` inputs.
* `uniformComputableInTime_lcsMCLength_pos`: exact `O(N k)` Word-RAM bound
  `1600 * (|v| * |w|) * k` when `|v|, |w|, k ≥ 1` (`main.tex:291-293`).
* `lcsmc_nonvacuity_witness`: concrete non-degenerate execution witness with `|v| = 4`, `|w| = 5`,
  and `lcsMCLength = 3`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

private def phaseBody : Code .standard 24 :=
  .seq (ram[
      rT0 ← rP - rOne;
      rT0 ← rT0 + rT0;
      rT0 ← rGCBase + rT0;
      rL ← *rT0;
      rT0 ← rT0 + rOne;
      rD ← *rT0;
      rD ← rD - rL;
      rD ← rD + rOne ])
    (.seq buildACode
      (.seq buildBCode
        (.seq buildMNextCode
          (.seq (ram[ rT0 ← rMCur; rMCur ← rMNext; rMNext ← rT0 ])
            (.branch (.lt rZero rFound)
              (.seq (ram[ rP ← rP + rOne; rAns ← rP ])
                (.branch (.lt rP rM) (ram[ rCont ← #1 ]) (ram[ rCont ← #0 ])))
              (ram[ rCont ← #0 ]))))))

private def lcsmcSetup : Code .standard 24 :=
  ram[
    rOne ← #1;
    rZero ← #0;
    rAns ← #0;
    rT0 ← #0;
    rT1 ← *rT0;
    rT0 ← #1;
    rM ← *rT0;
    rT0 ← #2;
    rN ← *rT0;
    rVBase ← #3;
    rWBase ← rVBase + rM;
    rGCBase ← rWBase + rN;
    rMCur ← rT1 + rOne;
    rT2 ← rM * rN;
    rMNext ← rMCur + rT2;
    rABase ← rMNext + rT2;
    rBBase ← rABase + rT2 ]

private def lcsmcMain : Code .standard 24 :=
  .seq buildM1Code
    (.seq (ram[ rAns ← rFound; rP ← #1 ])
      (.seq (.branch (.lt rZero rFound)
          (.branch (.lt rP rM) (ram[ rCont ← #1 ]) (ram[ rCont ← #0 ]))
          (ram[ rCont ← #0 ]))
        (.loop (.lt rZero rCont) phaseBody)))

private def lcsmcCode : Code .standard 24 :=
  .seq lcsmcSetup
    (.branch (.lt rZero rM)
      (.branch (.lt rZero rN) lcsmcMain (ram[ rT0 ← rZero ]))
      (ram[ rT0 ← rZero ]))

/-- Fixed standard-basis Word-RAM program implementing the `O(N k)` algorithm for `LCS-MC`
(Lemma 1, `lem:specc`, `main.tex:291-293`). -/
public def lcsmcProgram : Program .standard 24 :=
  lcsmcCode.program rAns

private theorem hasCommonGCSubseqOfLen_iff_le_lcsMCLength (I : LCSMCInstance) {p : ℕ} :
    HasCommonGCSubseqOfLen I.v I.w I.gc p ↔ p ≤ lcsMCLength I.v I.w I.gc := by
  have hG := isGreatest_lcsMCLength I.v I.w I.gc
  exact ⟨fun h ↦ hG.2 h, fun hle ↦ hasCommonGCSubseqOfLen_mono hle hG.1⟩

private theorem lcsMCLength_le_v (I : LCSMCInstance) :
    lcsMCLength I.v I.w I.gc ≤ I.v.length := by
  have hG := isGreatest_lcsMCLength I.v I.w I.gc
  obtain ⟨s, hs, ⟨ev, _, _⟩, _⟩ := hG.1
  have hcard := Fintype.card_le_of_injective ev ev.injective
  rw [← hs]
  simpa using hcard

private theorem exec_phaseBody {I : LCSMCInstance} {w p : ℕ} (hw : I.FitsWidth w)
    (hp1 : 1 ≤ p) (hpm : p < I.v.length) {x : Data 24} (hEnv : MCEnv I x)
    (hP : x.regs rP = p) (hAns : x.regs rAns = p)
    (hMat : MatAt (x.regs rMCur) I.v.length I.w.length (mcMat I p) x.mem) :
    ∃ y, ExecWithin w phaseBody x y
        (71 * I.v.length * I.w.length + 39 * I.v.length + 11 * I.w.length + 45) ∧
      MCEnv I y ∧
      MatAt (y.regs rMCur) I.v.length I.w.length (mcMat I (p + 1)) y.mem ∧
      y.regs rP = (if p + 1 ≤ lcsMCLength I.v I.w I.gc then p + 1 else p) ∧
      y.regs rAns = (if p + 1 ≤ lcsMCLength I.v I.w I.gc then p + 1 else p) ∧
      y.regs rCont = (if p + 1 ≤ lcsMCLength I.v I.w I.gc ∧ p + 1 < I.v.length then 1 else 0) := by
  have hq : p - 1 < I.gc.length := by have := I.hgc_len; omega
  have hqval := I.hgc_valid I.gc[p - 1] (List.getElem_mem hq)
  set l := I.gc[p - 1].lower
  set u := I.gc[p - 1].upper
  set d := u - l + 1
  have hd : 1 ≤ d := by omega
  have hlu : l ≤ u := hqval.1
  have hub : u ≤ I.w.length := hqval.2
  have hBnd := mcBaseB_end_le I
  have hb := pairSwap_bounds hEnv.hpair
  have htwo : p - 1 + (p - 1) = 2 * (p - 1) := by omega
  have hload : ExecWithin w
      (ram[ rT0 ← rP - rOne; rT0 ← rT0 + rT0; rT0 ← rGCBase + rT0; rL ← *rT0;
            rT0 ← rT0 + rOne; rD ← *rT0; rD ← rD - rL; rD ← rD + rOne ]) x
      ((((((((x.set rT0 (p - 1)).set rT0 (2 * (p - 1))).set rT0
        (3 + I.v.length + I.w.length + 2 * (p - 1))).set rL l).set rT0
        (3 + I.v.length + I.w.length + 2 * (p - 1) + 1)).set rD u).set rD (u - l)).set rD d) 8 := by
    wram_exec [hP, hEnv.hone, htwo, hEnv.hgcBase, hEnv.gc_lower_mem hq, hEnv.gc_upper_mem hq]
    all_goals exact fits_of_le_bound hw (by omega)
  let x1 := ((((((((x.set rT0 (p - 1)).set rT0 (2 * (p - 1))).set rT0
    (3 + I.v.length + I.w.length + 2 * (p - 1))).set rL l).set rT0
    (3 + I.v.length + I.w.length + 2 * (p - 1) + 1)).set rD u).set rD (u - l)).set rD d)
  have hEnv1 : MCEnv I x1 :=
    hEnv.of_exec_mem_eq hload (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨x2, hx2, hMatA, hx2MC, hx2MN, hx2P, hx2Ans, hx2L, hx2D, _, hEnv2⟩ :=
    exec_buildA hw hd (mcMat_le_one I p) hEnv1 rfl hMat
  obtain ⟨x3, hx3, hMatB, hx3MC, hx3MN, hx3P, hx3Ans, hx3L, _, hEnv3⟩ :=
    exec_buildB hw hd (mcMat_le_one I p) hEnv2 hx2D hMatA
  have hq1 : (p - 1) + 1 = p := by omega
  have hq2 : (p - 1) + 2 = p + 1 := by omega
  have hx3L' : x3.regs rL = l := by rw [hx3L, hx2L]; rfl
  obtain ⟨x4, hx4, hMatNext, hx4MC, hx4MN, hx4P, hx4Ans, hF4, hF4iff, _, hEnv4⟩ :=
    exec_buildMNext hw hq hEnv3 hx3L' (by simpa [hq1] using hMatB)
  have hx4MC' : x4.regs rMCur = x.regs rMCur := by rw [hx4MC, hx3MC, hx2MC]; rfl
  have hx4MN' : x4.regs rMNext = x.regs rMNext := by rw [hx4MN, hx3MN, hx2MN]; rfl
  have hx4P' : x4.regs rP = p := by rw [hx4P, hx3P, hx2P]; exact hP
  have hx4Ans' : x4.regs rAns = p := by rw [hx4Ans, hx3Ans, hx2Ans]; exact hAns
  have hswap : ExecWithin (B := .standard) w
      (ram[ rT0 ← rMCur; rMCur ← rMNext; rMNext ← rT0 ]) x4
      (((x4.set rT0 (x.regs rMCur)).set rMCur (x.regs rMNext)).set rMNext (x.regs rMCur)) 3 := by
    wram_exec [hx4MC', hx4MN']
  let x5 := ((x4.set rT0 (x.regs rMCur)).set rMCur (x.regs rMNext)).set rMNext (x.regs rMCur)
  have hEnv5 : MCEnv I x5 := by
    refine ⟨hEnv4.hm, hEnv4.hn, hEnv4.hvBase, hEnv4.hwBase, hEnv4.hgcBase,
      hEnv4.haBase, hEnv4.hbBase, hEnv4.hone, hEnv4.hzero, ?_, hEnv4.hmem⟩
    have hp4 := hEnv4.hpair
    rw [hx4MC', hx4MN'] at hp4
    rcases hp4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have hFiff_lcs : x4.regs rFound = 1 ↔ p + 1 ≤ lcsMCLength I.v I.w I.gc := by
    rw [hF4iff, hq2, exists_mcMat_eq_one_iff I (by omega) (by omega),
      hasCommonGCSubseqOfLen_iff_le_lcsMCLength I]
  have hfin : ∃ y, ExecWithin w
      (.branch (.lt rZero rFound)
        (.seq (ram[ rP ← rP + rOne; rAns ← rP ])
          (.branch (.lt rP rM) (ram[ rCont ← #1 ]) (ram[ rCont ← #0 ])))
        (ram[ rCont ← #0 ])) x5 y 7 ∧
      MCEnv I y ∧ y.mem = x4.mem ∧ y.regs rMCur = x.regs rMNext ∧
      y.regs rP = (if p + 1 ≤ lcsMCLength I.v I.w I.gc then p + 1 else p) ∧
      y.regs rAns = (if p + 1 ≤ lcsMCLength I.v I.w I.gc then p + 1 else p) ∧
      y.regs rCont = (if p + 1 ≤ lcsMCLength I.v I.w I.gc ∧ p + 1 < I.v.length then 1 else 0) := by
    by_cases hle : p + 1 ≤ lcsMCLength I.v I.w I.gc
    · have hF1 : x5.regs rFound = 1 := hFiff_lcs.mpr hle
      have hc1 : (Cond.lt rZero rFound).Holds x5 := by
        simp [Cond.holds_lt, hEnv5.hzero, hF1]
      have hinc : ExecWithin w (ram[ rP ← rP + rOne; rAns ← rP ]) x5
          ((x5.set rP (p + 1)).set rAns (p + 1)) 2 := by
        wram_exec [show x5.regs rP = p from hx4P', hEnv5.hone]
        exact fits_of_le_bound hw (by omega)
      let x6 := (x5.set rP (p + 1)).set rAns (p + 1)
      have hEnv6 : MCEnv I x6 :=
        hEnv5.of_exec_mem_eq hinc (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      by_cases hltm : p + 1 < I.v.length
      · have hc2 : (Cond.lt rP rM).Holds x6 := by
          rw [Cond.holds_lt, hEnv6.hm]; exact hltm
        have hset : ExecWithin (B := .standard) w (ram[ rCont ← #1 ]) x6 (x6.set rCont 1) 1 := by
          wram_exec *; exact fits_of_le_bound hw (by omega)
        refine ⟨x6.set rCont 1,
          (ExecWithin.branch_pos hc1 (hinc.seq (ExecWithin.branch_pos hc2 hset))).mono (by omega),
          hEnv6.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
          rfl, rfl, by change p + 1 = _; simp [hle], by change p + 1 = _; simp [hle],
          by change 1 = _; simp [hle, hltm]⟩
      · have hc2 : ¬(Cond.lt rP rM).Holds x6 := by
          rw [Cond.holds_lt, hEnv6.hm]; exact hltm
        have hset : ExecWithin (B := .standard) w (ram[ rCont ← #0 ]) x6 (x6.set rCont 0) 1 := by
          wram_exec *
        refine ⟨x6.set rCont 0,
          (ExecWithin.branch_pos hc1 (hinc.seq (ExecWithin.branch_neg hc2 hset))).mono (by omega),
          hEnv6.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
          rfl, rfl, by change p + 1 = _; simp [hle], by change p + 1 = _; simp [hle],
          by change 0 = _; simp [hle, hltm]⟩
    · have hF0 : x5.regs rFound = 0 := by
        have hne : x4.regs rFound ≠ 1 := fun h1 ↦ hle (hFiff_lcs.mp h1)
        change x4.regs rFound = 0; omega
      have hc1 : ¬(Cond.lt rZero rFound).Holds x5 := by
        simp [Cond.holds_lt, hEnv5.hzero, hF0]
      have hset : ExecWithin (B := .standard) w (ram[ rCont ← #0 ]) x5 (x5.set rCont 0) 1 := by
        wram_exec *
      refine ⟨x5.set rCont 0, (ExecWithin.branch_neg hc1 hset).mono (by omega),
        hEnv5.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
        rfl, rfl, by change x4.regs rP = _; simp [hx4P', hle],
        by change x4.regs rAns = _; simp [hx4Ans', hle], by change 0 = _; simp [hle]⟩
  obtain ⟨y, hy, hyEnv, hymem, hyMC, hyP, hyAns, hyCont⟩ := hfin
  refine ⟨y, (hload.seq (hx2.seq (hx3.seq (hx4.seq (hswap.seq hy))))).mono ?_,
    hyEnv, ?_, hyP, hyAns, hyCont⟩
  · ring_nf; omega
  · rw [hyMC, hymem, ← hq2]
    have hmn : x.regs rMNext = x3.regs rMNext := by rw [hx3MN, hx2MN]; rfl
    rw [hmn]; exact hMatNext

/-- Main execution certificate for `lcsmcProgram` (Lemma 1, `lem:specc`, `main.tex:291-293`):
computes `lcsMCLength I.v I.w I.gc` in at most
`200 * (|v| * |w| + |v| + |w| + 1) * (lcsMCLength I.v I.w I.gc + 1)` standard-basis
Word-RAM instructions at every fitting word width. -/
public theorem computesInTime_lcsmcProgram :
    lcsmcProgram.ComputesInTime (fun _ (I : LCSMCInstance) ↦ I.encode)
      (fun I _ ↦ 200 * (I.v.length * I.w.length + I.v.length + I.w.length + 1) *
        (lcsMCLength I.v I.w I.gc + 1))
      (fun I w ↦ I.FitsWidth w)
      (fun I ↦ lcsMCLength I.v I.w I.gc) := by
  refine (lcsmcCode.computesInTime_program
    (encode := fun _ (I : LCSMCInstance) ↦ I.encode)
    (time := fun I _ ↦ 199 * (I.v.length * I.w.length + I.v.length + I.w.length + 1) *
      (lcsMCLength I.v I.w I.gc + 1))
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I ↦ lcsMCLength I.v I.w I.gc) rAns fun I w hw _ ↦ ?_).mono
    (fun I _ ↦ by
      have : 1 ≤ I.v.length * I.w.length + I.v.length + I.w.length + 1 := by omega
      have : 1 ≤ lcsMCLength I.v I.w I.gc + 1 := by omega
      nlinarith)
    (fun _ _ h ↦ h)
  set m := I.v.length
  set n := I.w.length
  set k := lcsMCLength I.v I.w I.gc
  have hBnd := mcBaseB_end_le I
  have hkm : k ≤ m := lcsMCLength_le_v I
  have h0_mem : (Data.init I.encode : Data 24).mem 0 = I.encode.length := by
    simp [Data.init_mem_zero]
  have hsetup : ExecWithin w lcsmcSetup (.init I.encode)
      ((((((((((((((((((Data.init I.encode : Data 24).set rOne 1).set rZero 0).set rAns 0).set
        rT0 0).set rT1 I.encode.length).set rT0 1).set rM m).set rT0 2).set rN n).set
        rVBase 3).set rWBase (3 + m)).set rGCBase (3 + m + n)).set rMCur (mcBase0 I)).set
        rT2 (m * n)).set rMNext (mcBase1 I)).set rABase (mcBaseA I)).set
        rBBase (mcBaseB I)) 17 := by
    have hAB : mcBaseA I + I.v.length * I.w.length = mcBaseB I := rfl
    have h1A : mcBase1 I + I.v.length * I.w.length = mcBaseA I := rfl
    have h01 : mcBase0 I + I.v.length * I.w.length = mcBase1 I := rfl
    have hlen : I.encode.length + 1 = mcBase0 I := rfl
    have hmn_le : 3 + I.v.length + I.w.length ≤ mcBase0 I := by
      simp only [mcBase0_eq, I.length_encode]; omega
    unfold lcsmcSetup
    wram_exec [h0_mem, I.init_mem_m, I.init_mem_n, hlen, h01, h1A, hAB]
    all_goals exact fits_of_le_bound hw (by omega)
  let s0 : Data 24 := (((((((((((((((((Data.init I.encode : Data 24).set rOne 1).set rZero 0).set
      rAns 0).set rT0 0).set rT1 I.encode.length).set rT0 1).set rM m).set rT0 2).set rN n).set
      rVBase 3).set rWBase (3 + m)).set rGCBase (3 + m + n)).set rMCur (mcBase0 I)).set
      rT2 (m * n)).set rMNext (mcBase1 I)).set rABase (mcBaseA I)).set rBBase (mcBaseB I)
  have hEnv0 : MCEnv I s0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩
  by_cases hm0 : 0 < m
  · have hcM : (Cond.lt rZero rM).Holds s0 := by rw [Cond.holds_lt]; exact hm0
    by_cases hn0 : 0 < n
    · have hcN : (Cond.lt rZero rN).Holds s0 := by rw [Cond.holds_lt]; exact hn0
      obtain ⟨s1, hs1, hMat1, hs1MC, hF1, hF1iff, _, hEnv1⟩ := exec_buildM1 hw hEnv0
      have hF1_lcs : s1.regs rFound = 1 ↔ 1 ≤ k := by
        rw [hF1iff, exists_mcMat_eq_one_iff I le_rfl hm0,
          hasCommonGCSubseqOfLen_iff_le_lcsMCLength I]
      have hmid : ExecWithin (B := .standard) w (ram[ rAns ← rFound; rP ← #1 ]) s1
          ((s1.set rAns (s1.regs rFound)).set rP 1) 2 := by
        wram_exec *; exact fits_of_le_bound hw (by omega)
      let s2 := (s1.set rAns (s1.regs rFound)).set rP 1
      have hEnv2 : MCEnv I s2 :=
        hEnv1.of_exec_mem_eq hmid (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      have hinitCont : ∃ s3, ExecWithin (B := .standard) w
          (.branch (.lt rZero rFound)
            (.branch (.lt rP rM) (ram[ rCont ← #1 ]) (ram[ rCont ← #0 ]))
            (ram[ rCont ← #0 ])) s2 s3 5 ∧
          MCEnv I s3 ∧ s3.mem = s1.mem ∧ s3.regs rMCur = mcBase0 I ∧
          s3.regs rP = 1 ∧
          s3.regs rAns = (if 1 ≤ k then 1 else 0) ∧
          s3.regs rCont = (if 1 ≤ k ∧ 1 < m then 1 else 0) := by
        by_cases hk1 : 1 ≤ k
        · have hFval : s2.regs rFound = 1 := hF1_lcs.mpr hk1
          have hc1 : (Cond.lt rZero rFound).Holds s2 := by
            simp [Cond.holds_lt, hEnv2.hzero, hFval]
          by_cases hm1 : 1 < m
          · have hc2 : (Cond.lt rP rM).Holds s2 := by
              rw [Cond.holds_lt, hEnv2.hm]; exact hm1
            have hset : ExecWithin (B := .standard) w
                (ram[ rCont ← #1 ]) s2 (s2.set rCont 1) 1 := by
              wram_exec *; exact fits_of_le_bound hw (by omega)
            refine ⟨s2.set rCont 1,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 hset)).mono (by omega),
              hEnv2.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
              rfl, hs1MC, rfl,
              by change s1.regs rFound = _; rw [show s1.regs rFound = 1 from hFval]; simp [hk1],
              by change 1 = _; simp [hk1, hm1]⟩
          · have hc2 : ¬(Cond.lt rP rM).Holds s2 := by
              rw [Cond.holds_lt, hEnv2.hm]; exact hm1
            have hset : ExecWithin (B := .standard) w
                (ram[ rCont ← #0 ]) s2 (s2.set rCont 0) 1 := by
              wram_exec *
            refine ⟨s2.set rCont 0,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2 hset)).mono (by omega),
              hEnv2.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
              rfl, hs1MC, rfl,
              by change s1.regs rFound = _; rw [show s1.regs rFound = 1 from hFval]; simp [hk1],
              by change 0 = _; simp [hk1, hm1]⟩
        · have hFval : s2.regs rFound = 0 := by
            change s1.regs rFound = 0
            have hne : s1.regs rFound ≠ 1 := fun h1 ↦ hk1 (hF1_lcs.mp h1)
            omega
          have hc1 : ¬(Cond.lt rZero rFound).Holds s2 := by
            simp [Cond.holds_lt, hEnv2.hzero, hFval]
          have hset : ExecWithin (B := .standard) w
              (ram[ rCont ← #0 ]) s2 (s2.set rCont 0) 1 := by
            wram_exec *
          refine ⟨s2.set rCont 0, (ExecWithin.branch_neg hc1 hset).mono (by omega),
            hEnv2.of_exec_mem_eq hset (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
            rfl, hs1MC, rfl,
            by change s1.regs rFound = _; rw [show s1.regs rFound = 0 from hFval]; simp [hk1],
            by change 0 = _; simp [hk1]⟩
      obtain ⟨s3, hs3, hEnv3, hs3mem, hs3MC, hs3P, hs3Ans, hs3Cont⟩ := hinitCont
      let P_loop (s : Data 24) : Prop :=
        MCEnv I s ∧
        (s.regs rCont = 0 → s.regs rAns = k) ∧
        (s.regs rCont ≠ 0 →
          1 ≤ s.regs rP ∧ s.regs rP ≤ k ∧ s.regs rP < m ∧
          s.regs rAns = s.regs rP ∧
          MatAt (s.regs rMCur) m n (mcMat I (s.regs rP)) s.mem)
      let μ (s : Data 24) : ℕ := if s.regs rCont = 0 then 0 else k + 1 - s.regs rP
      obtain ⟨s4, hs4, hPs4, hstop⟩ := ExecWithin.loop_invariant
        (cond := .lt rZero rCont) (body := phaseBody)
        (T := 71 * m * n + 39 * m + 11 * n + 45) P_loop μ
        (fun s hs hc ↦ by
          rcases hs with ⟨hsEnv, _, hsActive⟩
          have hne : s.regs rCont ≠ 0 := by
            simp only [Cond.holds_lt, hsEnv.hzero] at hc; omega
          obtain ⟨hp1, hpk, hpm, hsAns, hsMat⟩ := hsActive hne
          obtain ⟨t, ht, htEnv, htMat, htP, htAns, htCont⟩ :=
            exec_phaseBody hw hp1 hpm hsEnv rfl hsAns hsMat
          change t.regs rP = (if s.regs rP + 1 ≤ k then s.regs rP + 1 else s.regs rP) at htP
          change t.regs rAns = (if s.regs rP + 1 ≤ k then s.regs rP + 1 else s.regs rP) at htAns
          change t.regs rCont = (if s.regs rP + 1 ≤ k ∧ s.regs rP + 1 < m then 1 else 0) at htCont
          refine ⟨t, ht, ⟨htEnv, ?_, ?_⟩, ?_⟩
          · intro hc0
            rw [htCont] at hc0
            by_cases hle : s.regs rP + 1 ≤ k
            · have hnotlt : ¬s.regs rP + 1 < m := by
                intro hlt; simp [hle, hlt] at hc0
              have heq : s.regs rP + 1 = k := by omega
              rw [htAns, ite_eq_left hle, heq]
            · rw [htAns, ite_eq_right hle]; omega
          · intro hcne
            rw [htCont] at hcne
            have hcond : s.regs rP + 1 ≤ k ∧ s.regs rP + 1 < m := by
              by_contra hnot; rw [ite_eq_right hnot] at hcne; exact hcne rfl
            have htP' : t.regs rP = s.regs rP + 1 := by rw [htP, ite_eq_left hcond.1]
            refine ⟨by omega, htP' ▸ hcond.1, htP' ▸ hcond.2, ?_, ?_⟩
            · rw [htAns, htP]
            · rw [htP']; exact htMat
          · simp only [μ, hne, ↓reduceIte]
            by_cases ht0 : t.regs rCont = 0
            · simp only [ht0, ↓reduceIte]; omega
            · simp only [ht0, ↓reduceIte]
              have hcond : s.regs rP + 1 ≤ k ∧ s.regs rP + 1 < m := by
                rw [htCont] at ht0; by_contra hnot; rw [ite_eq_right hnot] at ht0; exact ht0 rfl
              rw [htP, ite_eq_left hcond.1]; omega)
        ⟨hEnv3,
          fun hc0 ↦ by
            rw [hs3Cont] at hc0
            by_cases hk1 : 1 ≤ k
            · have hm1 : ¬1 < m := by intro hlt; simp [hk1, hlt] at hc0
              rw [hs3Ans, ite_eq_left hk1]; omega
            · rw [hs3Ans, ite_eq_right hk1]; omega,
          fun hcne ↦ by
            rw [hs3Cont] at hcne
            have hcond : 1 ≤ k ∧ 1 < m := by by_contra hnot; simp [hnot] at hcne
            refine ⟨by omega, by omega, by omega, by rw [hs3Ans, ite_eq_left hcond.1, hs3P], ?_⟩
            rw [hs3MC, hs3P, hs3mem]; exact hMat1⟩
      have hs4Cont0 : s4.regs rCont = 0 := by
        simp only [Cond.holds_lt, hPs4.1.hzero] at hstop; omega
      have hμ_le : μ s3 ≤ k := by
        simp only [μ, hs3P]
        split_ifs <;> omega
      refine ⟨s4, (hsetup.seq (ExecWithin.branch_pos hcM (ExecWithin.branch_pos hcN
        (hs1.seq (hmid.seq (hs3.seq hs4)))))).mono ?_, hPs4.2.1 hs4Cont0⟩
      have hmul : μ s3 * (71 * m * n + 39 * m + 11 * n + 45 + 2) ≤
          k * (71 * m * n + 39 * m + 11 * n + 47) := Nat.mul_le_mul_right _ hμ_le
      nlinarith
    · have hcN : ¬(Cond.lt rZero rN).Holds s0 := by rw [Cond.holds_lt]; exact hn0
      have hnEq : n = 0 := by omega
      have hk0 : k = 0 := by
        have hG := isGreatest_lcsMCLength I.v I.w I.gc
        obtain ⟨s, hs, _, ⟨ew, _, _⟩⟩ := hG.1
        have hcard := Fintype.card_le_of_injective ew ew.injective
        simp only [Fintype.card_fin] at hcard; omega
      have hnoop : ExecWithin (B := .standard) w (ram[ rT0 ← rZero ]) s0 (s0.set rT0 0) 1 := by
        wram_exec [hEnv0.hzero]
      refine ⟨s0.set rT0 0,
        (hsetup.seq (ExecWithin.branch_pos hcM (ExecWithin.branch_neg hcN hnoop))).mono ?_,
        by change 0 = k; omega⟩
      have : 1 ≤ m * n + m + n + 1 := by omega
      have : 1 ≤ k + 1 := by omega
      nlinarith
  · have hcM : ¬(Cond.lt rZero rM).Holds s0 := by rw [Cond.holds_lt]; exact hm0
    have hmEq : m = 0 := by omega
    have hk0 : k = 0 := by omega
    have hnoop : ExecWithin (B := .standard) w (ram[ rT0 ← rZero ]) s0 (s0.set rT0 0) 1 := by
      wram_exec [hEnv0.hzero]
    refine ⟨s0.set rT0 0, (hsetup.seq (ExecWithin.branch_neg hcM hnoop)).mono ?_,
      by change 0 = k; omega⟩
    have : 1 ≤ m * n + m + n + 1 := by omega
    have : 1 ≤ k + 1 := by omega
    nlinarith

/-- **Lemma 1 (`lem:specc`, `main.tex:291-293`)**: `LCS-MC` is uniformly computable on a
standard-basis Word-RAM in `O((|v| |w| + |v| + |w| + 1)(k + 1))` instructions, where
`k = lcsMCLength I.v I.w I.gc`. -/
public theorem uniformComputableInTime_lcsMCLength :
    UniformComputableInTime .standard
      (fun I : LCSMCInstance ↦ lcsMCLength I.v I.w I.gc)
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 200 * (I.v.length * I.w.length + I.v.length + I.w.length + 1) *
        (lcsMCLength I.v I.w I.gc + 1))
      (fun I w ↦ I.FitsWidth w) :=
  ⟨24, lcsmcProgram, computesInTime_lcsmcProgram, LCSMCInstance.inputAdmissible⟩

/-- Exact `O(N k)` specialization of Lemma 1 (`lem:specc`, `main.tex:291-293`) for non-empty
strings with `k = lcsMCLength I.v I.w I.gc ≥ 1` (`N = |v| * |w|`). -/
public theorem uniformComputableInTime_lcsMCLength_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance //
          1 ≤ I.v.length ∧ 1 ≤ I.w.length ∧ 1 ≤ lcsMCLength I.v I.w I.gc } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 1600 * (I.1.v.length * I.1.w.length) * lcsMCLength I.1.v I.1.w I.1.gc)
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨24, lcsmcProgram, ?_, fun I ↦ LCSMCInstance.inputAdmissible I.1⟩
  intro I w hw hfit
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsmcProgram I.1 w hw hfit
  refine ⟨t, ht, htle.trans ?_⟩
  obtain ⟨hm, hn, hk⟩ := I.2
  have hN : I.1.v.length * I.1.w.length + I.1.v.length + I.1.w.length + 1 ≤
      4 * (I.1.v.length * I.1.w.length) := by nlinarith
  have hK : lcsMCLength I.1.v I.1.w I.1.gc + 1 ≤ 2 * lcsMCLength I.1.v I.1.w I.1.gc := by omega
  nlinarith

/-- Non-vacuity witness for Lemma 1 (`lem:specc`) on a concrete non-degenerate `LCS-MC` instance
with `|v| = 4`, `|w| = 5`, non-trivial gap constraints, and `lcsMCLength = 3`. -/
public theorem lcsmc_nonvacuity_witness :
    ∃ (I : LCSMCInstance),
      I.v.length = 4 ∧ I.w.length = 5 ∧ lcsMCLength I.v I.w I.gc = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcsmcProgram (.init I.encode) 3 t ∧
          t ≤ 1600 * (I.v.length * I.w.length) * 3 := by
  let I : LCSMCInstance := {
    v := [1, 8, 2, 3]
    w := [1, 9, 2, 3, 4]
    gc := [⟨1, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩]
    hmn := by decide
    hgc_len := rfl
    hgc_valid := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  }
  have hle3 : lcsMCLength I.v I.w I.gc ≤ 3 := by
    have hG := isGreatest_lcsMCLength I.v I.w I.gc
    by_contra hgt
    have h4 : HasCommonGCSubseqOfLen I.v I.w I.gc 4 :=
      hasCommonGCSubseqOfLen_mono (by omega) hG.1
    obtain ⟨s, hs, ⟨ev, hev, _⟩, ⟨ew, hew, _⟩⟩ := h4
    have h1v : (ev ⟨1, by omega⟩).1 = 1 := by
      have h0 := Fin.le_def.mp ((ev.map_rel_iff (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)).mpr
        (Fin.le_def.mpr (Nat.zero_le 1)))
      have h1 := Fin.le_def.mp ((ev.map_rel_iff (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩)).mpr
        (Fin.le_def.mpr (Nat.le_succ 1)))
      have h2 := Fin.le_def.mp ((ev.map_rel_iff (a := ⟨2, by omega⟩) (b := ⟨3, by omega⟩)).mpr
        (Fin.le_def.mpr (Nat.le_succ 2)))
      have hne0 : (ev ⟨0, by omega⟩).1 ≠ (ev ⟨1, by omega⟩).1 := fun h ↦ by
        have := congrArg Fin.val (ev.injective (Fin.ext h)); simp at this
      have hne1 : (ev ⟨1, by omega⟩).1 ≠ (ev ⟨2, by omega⟩).1 := fun h ↦ by
        have := congrArg Fin.val (ev.injective (Fin.ext h)); simp at this
      have hne2 : (ev ⟨2, by omega⟩).1 ≠ (ev ⟨3, by omega⟩).1 := fun h ↦ by
        have := congrArg Fin.val (ev.injective (Fin.ext h)); simp at this
      have hlt3 := (ev ⟨3, by omega⟩).2
      simp only [I, List.length_cons, List.length_nil] at hlt3
      omega
    have hmem8 : 8 ∈ I.w := by
      have h1 := congrArg (fun l ↦ l[1]?) (hev.trans hew.symm)
      have hl1 : 1 < (subseqOf I.v ev).length := by simp [hs]
      have hl2 : 1 < (subseqOf I.w ew).length := by simp [hs]
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.some.injEq,
        getElem_subseqOf, getElem_subseqOf] at h1
      have hval : I.v[(ev ⟨1, by omega⟩).1] = 8 := by simp [h1v, I]
      rw [hval] at h1
      rw [h1]; exact List.getElem_mem _
    simp [I] at hmem8
  have hge3 : 3 ≤ lcsMCLength I.v I.w I.gc := by
    rw [← hasCommonGCSubseqOfLen_iff_le_lcsMCLength I]
    let f3 : Fin 3 → ℕ := ![0, 2, 3]
    let ev : Fin 3 ↪o Fin 4 :=
      ⟨⟨fun r ↦ ⟨f3 r, by fin_cases r <;> decide⟩,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [f3] at h ⊢⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    let ew : Fin 3 ↪o Fin 5 :=
      ⟨⟨fun r ↦ ⟨f3 r, by fin_cases r <;> decide⟩,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [f3] at h ⊢⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    refine ⟨[1, 2, 3], rfl, ⟨ev, ?_, ?_⟩, ⟨ew, ?_, ?_⟩⟩
    · apply List.ext_getElem
      · simp
      · intro r hr1 _
        rw [getElem_subseqOf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr1; omega) with rfl | rfl | rfl <;> rfl
    · refine ⟨by decide, fun r hr _ ↦ ?_⟩
      rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
      · change 1 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 2; omega
      · change 0 ≤ 3 - 2 - 1 ∧ 3 - 2 - 1 ≤ 1; omega
    · apply List.ext_getElem
      · simp
      · intro r hr1 _
        rw [getElem_subseqOf]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr1; omega) with rfl | rfl | rfl <;> rfl
    · refine ⟨by decide, fun r hr _ ↦ ?_⟩
      rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
      · change 1 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 2; omega
      · change 0 ≤ 3 - 2 - 1 ∧ 3 - 2 - 1 ≤ 1; omega
  have hlcs : lcsMCLength I.v I.w I.gc = 3 := by omega
  obtain ⟨w, hw, hfit⟩ := LCSMCInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsmcProgram I w hw hfit
  dsimp only at ht htle
  refine ⟨I, rfl, rfl, hlcs, w, hw, t, hlcs ▸ ht, ?_⟩
  rw [hlcs] at htle
  exact htle.trans (by simp [I])

end Papers.arxiv_2304_05270
