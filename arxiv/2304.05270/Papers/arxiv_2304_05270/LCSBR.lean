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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_05270.LCSBRBlock
public import Papers.arxiv_2304_05270.LCSBRSweep
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Exact `O(N log B)` (`O(N B^{o(1)})`) Word-RAM Algorithm for `LCS-BR` (Theorem 5)

Combines the `O(B^2 log B)` `2B × 2B` block solver (`LCSBRBlock`) and the `O(|a| * |b|)`
short-string sweep (`LCSBRSweep`) via a tail-shifted `2B`-block covering to obtain an
unconditional, standard-Lean-axioms Word-RAM program `lcsBRProgram` solving `LCS-BR` (`sec:bwin`,
Theorem 5 `thm:lcs_b`, `main.tex:516-529`) of Adamson, Kosche, Koß, Manea, and Siemer
(`arXiv:2304.05270`) in `O(N * (log B + 1)) ⊆ O(N * B^{o(1)})` time (bypassing the SODA 2021
alignment-oracle black box `thm:oracle` via Tiskin's seaweed matrix and monotone minima).

## Main definitions

* `lcsBRProgram`: standard-basis 30-register Word-RAM program computing `lcsBRLength I.v I.w I.B`
  in `O(N * (Nat.log 2 B + 1))` instructions for every `I : LCSBRInstance`.

## Main results

* `computesInTime_lcsBRProgram`, `uniformComputableInTime_lcsBR`,
  `uniformComputableInTime_lcsBR_pos`: unconditional `O(N * (Nat.log 2 B + 1))` Word-RAM
  computability of `LCS-BR` on standard Lean axioms.
* `lcsBR_log_subpolynomial`: explicit asymptotic subsumption `O(N log B) ⊆ O(N B^{o(1)})`
  establishing Theorem 5 (`thm:lcs_b`, `main.tex:526-529`).
* `lcsBR_nonvacuity_witness`: concrete non-degenerate execution witness (`|v|=5, |w|=6, B=3`).
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM
open Cslib.Algorithms.Lean.EditDistance

/-! ## Tail-Shifted `2B`-Block Covering (`main.tex:516-518`) -/

/-- Number of full `2B`-length loop blocks before the final tail block on a string of length `L`. -/
private def brTailLoopCount (L B : ℕ) : ℕ :=
  if L ≤ 2 * B then 0 else (L - 2 * B - 1) / B + 1

/-- The `k`-th covering block (`0 ≤ k ≤ brTailLoopCount u.length B`) of `u`: the entire string `u`
when `|u| ≤ 2 * B`, the `2B`-factor at `k * B` for `k < brTailLoopCount`, and the trailing
`2B`-factor at `|u| - 2 * B` for `k = brTailLoopCount`. -/
private def brCoverBlock {α : Type*} (u : List α) (B k : ℕ) : List α :=
  if u.length ≤ 2 * B then u
  else if k < brTailLoopCount u.length B then (u.drop (k * B)).take (2 * B)
  else (u.drop (u.length - 2 * B)).take (2 * B)

/-- When `1 ≤ B` and `2 * B < L`, `brTailLoopCount L B` is the exact threshold where `k * B` first
reaches or exceeds `L - 2 * B`. -/
private theorem brTailLoopCount_spec {L B : ℕ} (hB : 1 ≤ B) (hgt : 2 * B < L) :
    (∀ k < brTailLoopCount L B, k * B < L - 2 * B) ∧
      L - 2 * B ≤ brTailLoopCount L B * B ∧
      (brTailLoopCount L B + 1) * B ≤ L := by
  have hc : brTailLoopCount L B = (L - 2 * B - 1) / B + 1 := by
    unfold brTailLoopCount; rw [ite_eq_right (by omega)]
  rw [hc]
  have hdiv := Nat.div_add_mod (L - 2 * B - 1) B
  have hmod := Nat.mod_lt (L - 2 * B - 1) (by omega : 0 < B)
  have hmul : ((L - 2 * B - 1) / B) * B ≤ L - 2 * B - 1 := by
    rw [Nat.mul_comm]; omega
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · have hk' : k ≤ (L - 2 * B - 1) / B := by omega
    exact (Nat.mul_le_mul_right B hk').trans_lt (by omega)
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((L - 2 * B - 1) / B) B]; omega
  · rw [show ((L - 2 * B - 1) / B + 1 + 1) * B = ((L - 2 * B - 1) / B) * B + 2 * B by ring]
    omega

/-- Total number of tail-cover blocks satisfies `(brTailLoopCount L B + 1) * B ≤ L` whenever
`1 ≤ B ≤ L`. -/
private theorem brTailLoopCount_succ_mul_le {L B : ℕ} (hB : 1 ≤ B) (hBL : B ≤ L) :
    (brTailLoopCount L B + 1) * B ≤ L := by
  by_cases hle : L ≤ 2 * B
  · unfold brTailLoopCount; rw [ite_eq_left hle]; omega
  · exact (brTailLoopCount_spec hB (by omega)).2.2

/-- Every factor of `((u.drop s).take L)` of length `B` is also a factor of `u` of length `B`. -/
private theorem drop_take_of_factor {α : Type*} (u : List α) {s L off B : ℕ}
    (hoff : off + B ≤ L) :
    (((u.drop s).take L).drop off).take B = (u.drop (s + off)).take B := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- Any `B`-factor of `u` (with `pos + B ≤ u.length`) lies inside some `brCoverBlock u B k` with
`k ≤ brTailLoopCount u.length B`. -/
private theorem exists_brCoverBlock_contains {α : Type*} (u : List α) {B pos : ℕ}
    (hB : 1 ≤ B) (hpos : pos + B ≤ u.length) :
    ∃ k ≤ brTailLoopCount u.length B, ∃ off,
      (u.drop pos).take B = ((brCoverBlock u B k).drop off).take B := by
  by_cases hle : u.length ≤ 2 * B
  · refine ⟨0, Nat.zero_le _, pos, ?_⟩
    unfold brCoverBlock; rw [ite_eq_left hle]
  · have hgt : 2 * B < u.length := by omega
    have hsp := brTailLoopCount_spec hB hgt
    by_cases htail : u.length - 2 * B ≤ pos
    · refine ⟨brTailLoopCount u.length B, le_rfl, pos - (u.length - 2 * B), ?_⟩
      unfold brCoverBlock
      rw [ite_eq_right hle, ite_eq_right (Nat.lt_irrefl _), drop_take_of_factor u (by omega),
        show u.length - 2 * B + (pos - (u.length - 2 * B)) = pos by omega]
    · set k := pos / B
      have hdiv := Nat.div_add_mod pos B
      have hmod := Nat.mod_lt pos (by omega : 0 < B)
      have hkB : k * B ≤ pos := by dsimp only [k]; rw [Nat.mul_comm]; omega
      have hklt : k < brTailLoopCount u.length B := by
        by_contra hge
        have h1 := Nat.mul_le_mul_right B (show brTailLoopCount u.length B ≤ k by omega)
        omega
      refine ⟨k, Nat.le_of_lt hklt, pos % B, ?_⟩
      unfold brCoverBlock
      rw [ite_eq_right hle, ite_eq_left hklt, drop_take_of_factor u (by omega),
        show k * B + pos % B = pos by dsimp only [k]; rw [Nat.mul_comm]; omega]

/-- `lcsBRLength` on any contiguous factor pair `(v[sV..sV+Lv), w[sW..sW+Lw))` is at most
`lcsBRLength v w B`. -/
private theorem lcsBRLength_factor_le {α : Type*}
    (v w : List α) (sV Lv sW Lw B : ℕ) :
    lcsBRLength ((v.drop sV).take Lv) ((w.drop sW).take Lw) B ≤ lcsBRLength v w B := by
  classical
  obtain ⟨⟨p, _, q, _, hEq⟩, _⟩ :=
    (lcsBRLength_eq_iff ((v.drop sV).take Lv) ((w.drop sW).take Lw) B _).mp rfl
  rw [← hEq]
  have hsubV : List.Sublist ((((v.drop sV).take Lv).drop p).take B) ((v.drop (sV + p)).take B) := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    exact List.take_sublist_take_left (Nat.min_le_left _ _)
  have hsubW : List.Sublist ((((w.drop sW).take Lw).drop q).take B) ((w.drop (sW + q)).take B) := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    exact List.take_sublist_take_left (Nat.min_le_left _ _)
  have hmono : lcsLength ((((v.drop sV).take Lv).drop p).take B)
      ((((w.drop sW).take Lw).drop q).take B) ≤
      lcsLength ((v.drop (sV + p)).take B) ((w.drop (sW + q)).take B) := by
    obtain ⟨s, hsv, hsw, hslen⟩ :=
      (isGreatest_lcsLength ((((v.drop sV).take Lv).drop p).take B)
        ((((w.drop sW).take Lw).drop q).take B)).1
    exact hslen ▸ (isGreatest_lcsLength ((v.drop (sV + p)).take B)
      ((w.drop (sW + q)).take B)).2 ⟨s, hsv.trans hsubV, hsw.trans hsubW, rfl⟩
  exact hmono.trans (((lcsBRLength_eq_iff v w B _).mp rfl).2 (sV + p) (sW + q))

/-- `lcsBRLength` on any pair `(brCoverBlock v B i, brCoverBlock w B j)` is at most
`lcsBRLength v w B`. -/
private theorem lcsBRLength_brCoverBlock_le {α : Type*}
    (v w : List α) (B i j : ℕ) :
    lcsBRLength (brCoverBlock v B i) (brCoverBlock w B j) B ≤ lcsBRLength v w B := by
  have hform : ∀ (u : List α) (k : ℕ), ∃ s L, brCoverBlock u B k = (u.drop s).take L := fun u k ↦ by
    unfold brCoverBlock
    split_ifs
    · exact ⟨0, u.length, by simp⟩
    · exact ⟨k * B, 2 * B, rfl⟩
    · exact ⟨u.length - 2 * B, 2 * B, rfl⟩
  obtain ⟨sV, Lv, hV⟩ := hform v i
  obtain ⟨sW, Lw, hW⟩ := hform w j
  rw [hV, hW]; exact lcsBRLength_factor_le v w sV Lv sW Lw B

/-- Section 4 block-covering reduction (`main.tex:516-518`): for `1 ≤ B ≤ |v|, |w|`, `lcsBRLength`
equals the maximum over all pairs of tail-shifted `2B`-cover blocks. -/
private theorem lcsBRLength_eq_sup_brCoverBlock {v w : List ℕ} {B : ℕ}
    (hB : 1 ≤ B) (hV : B ≤ v.length) (hW : B ≤ w.length) :
    lcsBRLength v w B =
      (Finset.range (brTailLoopCount v.length B + 1)).sup fun i ↦
        (Finset.range (brTailLoopCount w.length B + 1)).sup fun j ↦
          lcsBRLength (brCoverBlock v B i) (brCoverBlock w B j) B := by
  apply le_antisymm
  · rw [lcsBRLength_eq_sup_block_factors hV hW]
    refine Finset.sup_le fun p hp ↦ Finset.sup_le fun q hq ↦ ?_
    rw [Finset.mem_range] at hp hq
    obtain ⟨i, hi, offV, hEqV⟩ := exists_brCoverBlock_contains v hB (by omega : p + B ≤ v.length)
    obtain ⟨j, hj, offW, hEqW⟩ := exists_brCoverBlock_contains w hB (by omega : q + B ≤ w.length)
    have h1 : lcsLength ((v.drop p).take B) ((w.drop q).take B) ≤
        lcsBRLength (brCoverBlock v B i) (brCoverBlock w B j) B := by
      rw [hEqV, hEqW]
      exact ((lcsBRLength_eq_iff (brCoverBlock v B i) (brCoverBlock w B j) B _).mp rfl).2
        offV offW
    have h2 : lcsBRLength (brCoverBlock v B i) (brCoverBlock w B j) B ≤
        (Finset.range (brTailLoopCount w.length B + 1)).sup fun c ↦
          lcsBRLength (brCoverBlock v B i) (brCoverBlock w B c) B :=
      Finset.le_sup (f := fun c ↦ lcsBRLength (brCoverBlock v B i) (brCoverBlock w B c) B)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (h1.trans h2).trans
      (Finset.le_sup
        (f := fun r ↦ (Finset.range (brTailLoopCount w.length B + 1)).sup fun c ↦
          lcsBRLength (brCoverBlock v B r) (brCoverBlock w B c) B)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · exact Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ lcsBRLength_brCoverBlock_le v w B i j

/-! ## Word-RAM Tail-Shifted `2B`-Block Cover Loops (`O(N log B)`) -/

/-- Register preservation helper for scratch writes (`a < 18`) and caller registers (`r ≥ 18`). -/
private theorem cov_set_hi {d : Data 30} {a r : Fin 30} {v : ℕ}
    (hr : 18 ≤ r.1) (ha : a.1 < 18) : (d.set a v).regs r = d.regs r :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Inner cover loop over `w` for a fixed `v`-block `(brSV, brLV)`: handles both `n ≤ 2 * B`
(single block `[0, n)`) and `2 * B < n` (`j = 0, ..., c_w - 1` at `j * B` plus tail block at
`n - 2 * B`). Preserves `BrConstEnv`, `I.v`, `I.w`, and all caller registers `≥ 18` except `brSW`,
`brLW`, `brAns`. -/
private def brCoverInnerCode : Code .standard 30 :=
  .seq (ram[ brT0 ← brBound + brBound ])
    (.branch (.lt brT0 brN)
      (.seq (ram[ brLW ← brN - brT0; brSW ← #0 ])
        (.seq (.loop (.lt brSW brLW)
            (.seq (ram[
                brA ← brVBase + brSV; brB ← brWBase + brSW;
                brC ← brLV; brD ← brBound + brBound ])
              (.seq brBlockSolveCode (ram[ brSW ← brSW + brBound ]))))
          (.seq (ram[
              brA ← brVBase + brSV; brB ← brWBase + brLW;
              brC ← brLV; brD ← brBound + brBound ])
            brBlockSolveCode)))
      (.seq (ram[ brA ← brVBase + brSV; brB ← brWBase; brC ← brLV; brD ← brN ])
        brBlockSolveCode))

/-- Execution certificate for `brCoverInnerCode`. -/
private theorem exec_brCoverInner {I : LCSBRInstance} {sV Lv ans width : ℕ} {x : Data 30}
    (hB1 : 1 ≤ I.B) (hBm : I.B ≤ I.v.length) (hBn : I.B ≤ I.w.length)
    (hLvLo : I.B ≤ Lv) (hLvHi : Lv ≤ 2 * I.B) (hsVLe : sV + Lv ≤ I.v.length)
    (hC : BrConstEnv x)
    (hVB : x.regs brVBase = 4) (hWB : x.regs brWBase = 4 + I.v.length)
    (hM : x.regs brM = I.v.length) (hN : x.regs brN = I.w.length)
    (hBnd : x.regs brBound = I.B) (hW : x.regs brWork = 4 + I.v.length + I.w.length)
    (hSV : x.regs brSV = sV) (hLV : x.regs brLV = Lv) (hAns : x.regs brAns = ans)
    (hMemV : ∀ k (hk : k < I.v.length), x.mem (4 + k) = I.v[k]'hk)
    (hMemW : ∀ k (hk : k < I.w.length), x.mem (4 + I.v.length + k) = I.w[k]'hk)
    (hFit : I.FitsWidth width) :
    let vBlk := (I.v.drop sV).take Lv
    let cw := brTailLoopCount I.w.length I.B
    ∃ y, ExecWithin width brCoverInnerCode x y
        ((cw + 1) * (1800 * (I.B * I.B) * (Nat.log 2 I.B + 1) + 12) + 20) ∧
      y.regs brAns = max ans ((Finset.range (cw + 1)).sup fun j ↦
        lcsBRLength vBlk (brCoverBlock I.w I.B j) I.B) ∧
      Modifies (Block.mk (4 + I.v.length + I.w.length) (brBlockWorkSize I.B)).footprint
        x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brSW → r ≠ brLW → r ≠ brAns → y.regs r = x.regs r) := by
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  set vBlk := (I.v.drop sV).take Lv
  set cw := brTailLoopCount n B
  set blkT := 1800 * (B * B) * (Nat.log 2 B + 1)
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hFitV : ∀ c ∈ vBlk, Fits width c := fun c hc ↦
    I.fits_mem_v hFit c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  have hvLen : vBlk.length = Lv := by
    unfold vBlk; rw [List.length_take, List.length_drop]; omega
  have hF2B : Fits width (B + B) := hFitTot.of_le (by
    simp only [brTotalSize_eq, brBlockWorkSize_eq]; rw [ite_eq_left ⟨hBm, hBn⟩]; omega)
  have hF4sV : Fits width (4 + sV) := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
  let s0 : Data 30 := x.set brT0 (B + B)
  have hs0 : ExecWithin (B := .standard) width (ram[ brT0 ← brBound + brBound ]) x s0 1 := by
    wram_exec [hBnd]
  have hs0Keep : ∀ r : Fin 30, 18 ≤ r.1 → s0.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s0]; exact cov_set_hi hr (by decide)
  by_cases hgt : 2 * B < n
  · have hsp := brTailLoopCount_spec hB1 hgt
    have hc : (Cond.lt brT0 brN).Holds s0 := by
      rw [Cond.holds_lt, show s0.regs brT0 = B + B from rfl, hs0Keep brN (by decide), hN]; omega
    have hFn2B : Fits width (n - (B + B)) := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
    let s1 : Data 30 := (s0.set brLW (n - (B + B))).set brSW 0
    have hs1 : ExecWithin (B := .standard) width (ram[ brLW ← brN - brT0; brSW ← #0 ]) s0 s1 2 := by
      wram_exec [hs0Keep brN (by decide), hN, show s0.regs brT0 = B + B from rfl]
    have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brSW → r ≠ brLW → s1.regs r = x.regs r :=
      fun r hr hSW hLW ↦ by
        simp only [s1, Data.set, Function.update_of_ne hSW, Function.update_of_ne hLW]
        exact hs0Keep r hr
    let WInv (s : Data 30) : Prop :=
      ∃ j ≤ cw, s.regs brSW = j * B ∧ s.regs brLW = n - 2 * B ∧
        s.regs brAns = max ans ((Finset.range j).sup fun c ↦
          lcsBRLength vBlk (brCoverBlock I.w B c) B) ∧
        Modifies (Block.mk workBase (brBlockWorkSize B)).footprint x.mem s.mem ∧
        BrConstEnv s ∧
        (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brSW → r ≠ brLW → r ≠ brAns → s.regs r = x.regs r)
    let WPhi (s : Data 30) : ℕ := (cw - s.regs brSW / B) * (blkT + 8)
    have hW0 : WInv s1 := ⟨0, Nat.zero_le _, by change 0 = 0 * B; simp,
      by change n - (B + B) = n - 2 * B; omega,
      by rw [hs1Keep brAns (by decide) (by decide) (by decide), hAns, Finset.range_zero,
           Finset.sup_empty]
         exact (max_eq_left (Nat.zero_le _)).symm,
      fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr hSW hLW _ ↦ hs1Keep r hr hSW hLW⟩
    obtain ⟨s2, hs2, ⟨jEnd, hjEndLe, hs2SW, hs2LW, hs2Ans, hs2Mod, hs2C, hs2Keep⟩, hstop⟩ :=
      ExecWithin.loop_potential (w := width) (cond := .lt brSW brLW)
        (body := .seq (ram[
            brA ← brVBase + brSV; brB ← brWBase + brSW; brC ← brLV; brD ← brBound + brBound ])
          (.seq brBlockSolveCode (ram[ brSW ← brSW + brBound ]))) WInv WPhi
        (fun s ⟨j, hjle, hsSW, hsLW, hsAns, hsMod, hsC, hsKeep⟩ hcW ↦ by
          have hjB_lt : j * B < n - 2 * B := by rw [Cond.holds_lt, hsSW, hsLW] at hcW; exact hcW
          have hj_lt : j < cw := by
            by_contra hge
            have h1 := Nat.mul_le_mul_right B (show cw ≤ j by omega)
            dsimp only [cw] at h1
            have h2 := hsp.2.1; omega
          set wBlk := (I.w.drop (j * B)).take (2 * B)
          have hwEq : brCoverBlock I.w B j = wBlk := by
            unfold brCoverBlock; rw [ite_eq_right (by omega), ite_eq_left hj_lt]
          have hwLen : wBlk.length = 2 * B := by
            unfold wBlk; rw [List.length_take, List.length_drop]; omega
          have hF4msW : Fits width (4 + m + j * B) :=
            hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
          let sa : Data 30 := ((((s.set brA (4 + sV)).set brB (4 + m + j * B)).set brC Lv).set
            brD (B + B))
          have hsa : ExecWithin (B := .standard) width (ram[
              brA ← brVBase + brSV; brB ← brWBase + brSW; brC ← brLV; brD ← brBound + brBound ])
              s sa 4 := by
            wram_exec [hsKeep brVBase (by decide) (by decide) (by decide) (by decide), hVB,
              hsKeep brSV (by decide) (by decide) (by decide) (by decide), hSV,
              hsKeep brWBase (by decide) (by decide) (by decide) (by decide), hWB, hsSW,
              hsKeep brLV (by decide) (by decide) (by decide) (by decide), hLV,
              hsKeep brBound (by decide) (by decide) (by decide) (by decide), hBnd]
          have hsaKeep : ∀ r : Fin 30, 18 ≤ r.1 → sa.regs r = s.regs r := fun r hr ↦ by
            dsimp only [sa]; repeat rw [cov_set_hi hr (by decide)]
          have hFitW : ∀ c ∈ wBlk, Fits width c := fun c hc' ↦
            I.fits_mem_w hFit c (List.mem_of_mem_drop (List.mem_of_mem_take hc'))
          have hFitBlk : Fits width (max (max (4 + sV + vBlk.length + 4)
              (4 + m + j * B + wBlk.length + 4))
              (workBase + brBlockWorkSize B + 4 * B + 16)) := hFitTot.of_le (by
            rw [hvLen, hwLen]; simp only [workBase, brTotalSize_eq]; rw [ite_eq_left ⟨hBm,
              hBn⟩]; omega)
          obtain ⟨sb, hsb, hsbAns, hsbMod, hsbC, hsbKeep⟩ := exec_brBlockSolve (x := sa)
            (vBlk := vBlk) (wBlk := wBlk) hB1 (by rw [hvLen]; exact hLvLo)
            (by rw [hvLen]; exact hLvHi) (by rw [hwLen]; omega) hwLen.le
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩
            ((hsaKeep brWork (by decide)).trans
              ((hsKeep brWork (by decide) (by decide) (by decide) (by decide)).trans hW))
            ((hsaKeep brBound (by decide)).trans
              ((hsKeep brBound (by decide) (by decide) (by decide) (by decide)).trans hBnd))
            (show sa.regs brA = 4 + sV from rfl) (show sa.regs brB = 4 + m + j * B from rfl)
            (show sa.regs brC = vBlk.length from hvLen.symm)
            (show sa.regs brD = wBlk.length from by change B + B = _; rw [hwLen]; omega)
            ((hsaKeep brAns (by decide)).trans hsAns)
            (fun k hk ↦ by
              change s.mem (4 + sV + k) = _
              rw [hsMod _ (by simp only [Block.mem_footprint, Block.Owns, workBase]; omega),
                Nat.add_assoc, hMemV (sV + k) (by omega)]
              simp [vBlk])
            (fun k hk ↦ by
              change s.mem (4 + m + j * B + k) = _
              rw [hsMod _ (by simp only [Block.mem_footprint, Block.Owns, workBase]; omega),
                Nat.add_assoc, hMemW (j * B + k) (by omega)]
              simp [wBlk])
            (Or.inl (by rw [hvLen]; unfold workBase; omega))
            (Or.inl (by rw [hwLen]; unfold workBase; omega)) hFitV hFitW hFitBlk
          have hFj1B : Fits width (j * B + B) :=
            hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
          let sc : Data 30 := sb.set brSW (j * B + B)
          have hsc : ExecWithin (B := .standard) width (ram[ brSW ← brSW + brBound ]) sb sc 1 := by
            wram_exec [hsbKeep brSW (by decide) (by decide), hsaKeep brSW (by decide), hsSW,
              hsbKeep brBound (by decide) (by decide), hsaKeep brBound (by decide),
              hsKeep brBound (by decide) (by decide) (by decide) (by decide), hBnd]
          have hscAns : sc.regs brAns = max ans ((Finset.range (j + 1)).sup fun c ↦
              lcsBRLength vBlk (brCoverBlock I.w B c) B) := by
            change sb.regs brAns = _
            rw [hsbAns, ← hwEq, max_assoc]; congr 1
            symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
          have hExecSt : ExecWithin width _ s sc (4 + (blkT + 1)) := hsa.seq (hsb.seq hsc)
          refine ⟨sc, blkT + 5, hExecSt.mono (by omega),
            ⟨j + 1, hj_lt, by change j * B + B = (j + 1) * B; ring,
             (hsbKeep brLW (by decide) (by decide)).trans ((hsaKeep brLW (by decide)).trans hsLW),
             hscAns, fun z hz ↦ (hsbMod z hz).trans (hsMod z hz),
             ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, fun r hr hSW hLW hAne ↦ by
               simp only [sc, Data.set, Function.update_of_ne hSW]
               exact (hsbKeep r hr hAne).trans
                 ((hsaKeep r hr).trans (hsKeep r hr hSW hLW hAne))⟩, by
            dsimp only [WPhi]
            rw [hsSW, show sc.regs brSW = (j + 1) * B by change j * B + B = _; ring,
              Nat.mul_div_cancel j (by omega : 0 < B),
              Nat.mul_div_cancel (j + 1) (by omega : 0 < B)]
            have hsub : cw - j = (cw - (j + 1)) + 1 := by omega
            have hmul : (cw - (j + 1) + 1) * (blkT + 8) =
                (cw - (j + 1)) * (blkT + 8) + (blkT + 8) :=
              (Nat.add_mul _ 1 _).trans (by rw [Nat.one_mul])
            rw [hsub, hmul]; clear * -; omega⟩) hW0
    have hjEndEq : jEnd = cw := by
      have hge : n - 2 * B ≤ jEnd * B := by rw [Cond.holds_lt, hs2SW, hs2LW] at hstop; omega
      by_contra hne
      have hlt : jEnd < cw := by omega
      have := hsp.1 jEnd hlt; omega
    subst hjEndEq
    set wTail := (I.w.drop (n - 2 * B)).take (2 * B)
    have hwTailEq : brCoverBlock I.w B cw = wTail := by
      unfold brCoverBlock; rw [ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _)]
    have hwTailLen : wTail.length = 2 * B := by
      unfold wTail; rw [List.length_take, List.length_drop]; omega
    have hF4mTail : Fits width (4 + m + (n - 2 * B)) :=
      hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
    let s3 : Data 30 := ((((s2.set brA (4 + sV)).set brB (4 + m + (n - 2 * B))).set brC Lv).set
      brD (B + B))
    have hs3 : ExecWithin (B := .standard) width (ram[
        brA ← brVBase + brSV; brB ← brWBase + brLW; brC ← brLV; brD ← brBound + brBound ])
        s2 s3 4 := by
      wram_exec [hs2Keep brVBase (by decide) (by decide) (by decide) (by decide), hVB,
        hs2Keep brSV (by decide) (by decide) (by decide) (by decide), hSV,
        hs2Keep brWBase (by decide) (by decide) (by decide) (by decide), hWB, hs2LW,
        hs2Keep brLV (by decide) (by decide) (by decide) (by decide), hLV,
        hs2Keep brBound (by decide) (by decide) (by decide) (by decide), hBnd]
    have hs3Keep : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = s2.regs r := fun r hr ↦ by
      dsimp only [s3]; repeat rw [cov_set_hi hr (by decide)]
    have hFitWTail : ∀ c ∈ wTail, Fits width c := fun c hc' ↦
      I.fits_mem_w hFit c (List.mem_of_mem_drop (List.mem_of_mem_take hc'))
    have hFitBlkT : Fits width (max (max (4 + sV + vBlk.length + 4)
        (4 + m + (n - 2 * B) + wTail.length + 4))
        (workBase + brBlockWorkSize B + 4 * B + 16)) := hFitTot.of_le (by
      rw [hvLen, hwTailLen]; simp only [workBase, brTotalSize_eq]; rw [ite_eq_left ⟨hBm,
        hBn⟩]; omega)
    obtain ⟨y, hy, hyAns, hyMod, hyC, hyKeep⟩ := exec_brBlockSolve (x := s3)
      (vBlk := vBlk) (wBlk := wTail) hB1 (by rw [hvLen]; exact hLvLo)
      (by rw [hvLen]; exact hLvHi) (by rw [hwTailLen]; omega) hwTailLen.le
      ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩
      ((hs3Keep brWork (by decide)).trans
        ((hs2Keep brWork (by decide) (by decide) (by decide) (by decide)).trans hW))
      ((hs3Keep brBound (by decide)).trans
        ((hs2Keep brBound (by decide) (by decide) (by decide) (by decide)).trans hBnd))
      (show s3.regs brA = 4 + sV from rfl) (show s3.regs brB = 4 + m + (n - 2 * B) from rfl)
      (show s3.regs brC = vBlk.length from hvLen.symm)
      (show s3.regs brD = wTail.length from by change B + B = _; rw [hwTailLen]; omega)
      ((hs3Keep brAns (by decide)).trans hs2Ans)
      (fun k hk ↦ by
        change s2.mem (4 + sV + k) = _
        rw [hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns, workBase]; omega),
          Nat.add_assoc, hMemV (sV + k) (by omega)]
        simp [vBlk])
      (fun k hk ↦ by
        change s2.mem (4 + m + (n - 2 * B) + k) = _
        rw [hs2Mod _ (by simp only [Block.mem_footprint, Block.Owns, workBase]; omega),
          Nat.add_assoc, hMemW (n - 2 * B + k) (by omega)]
        simp [wTail])
      (Or.inl (by rw [hvLen]; unfold workBase; omega))
      (Or.inl (by rw [hwTailLen]; unfold workBase; omega)) hFitV hFitWTail hFitBlkT
    have hyAns' : y.regs brAns = max ans ((Finset.range (cw + 1)).sup fun c ↦
        lcsBRLength vBlk (brCoverBlock I.w B c) B) := by
      rw [hyAns, ← hwTailEq, max_assoc]; congr 1
      symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
    have hWPhi0 : WPhi s1 = cw * (blkT + 8) := by dsimp only [WPhi]; simp [s1]
    have hExec : ExecWithin width brCoverInnerCode x y
        (1 + ((2 + ((WPhi s1 + 2) + (4 + blkT))) + 1)) :=
      hs0.seq (ExecWithin.branch_pos hc (hs1.seq (hs2.seq (hs3.seq hy))))
    have hT : 1 + ((2 + ((WPhi s1 + 2) + (4 + blkT))) + 1) ≤ (cw + 1) * (blkT + 12) + 20 := by
      rw [hWPhi0]
      have h1 : cw * (blkT + 8) ≤ cw * (blkT + 12) := Nat.mul_le_mul_left cw (by omega)
      have h2 : (cw + 1) * (blkT + 12) = cw * (blkT + 12) + (blkT + 12) :=
        (Nat.add_mul cw 1 _).trans (by rw [Nat.one_mul])
      clear * - h1 h2; omega
    exact ⟨y, hExec.mono hT, hyAns', fun z hz ↦ (hyMod z hz).trans (hs2Mod z hz), hyC,
      fun r hr hSW hLW hAne ↦
        (hyKeep r hr hAne).trans ((hs3Keep r hr).trans (hs2Keep r hr hSW hLW hAne))⟩
  · have hcw0 : cw = 0 := by unfold cw brTailLoopCount; rw [ite_eq_left (by omega)]
    have hc : ¬(Cond.lt brT0 brN).Holds s0 := by
      rw [Cond.holds_lt, show s0.regs brT0 = B + B from rfl, hs0Keep brN (by decide), hN]; omega
    let s1 : Data 30 := ((((s0.set brA (4 + sV)).set brB (4 + m)).set brC Lv).set brD n)
    have hs1 : ExecWithin (B := .standard) width
        (ram[ brA ← brVBase + brSV; brB ← brWBase; brC ← brLV; brD ← brN ]) s0 s1 4 := by
      wram_exec [hs0Keep brVBase (by decide), hVB, hs0Keep brSV (by decide), hSV,
        hs0Keep brWBase (by decide), hWB, hs0Keep brLV (by decide), hLV, hs0Keep brN (by decide),
          hN]
    have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → s1.regs r = x.regs r := fun r hr ↦ by
      dsimp only [s1, s0]; repeat rw [cov_set_hi hr (by decide)]
    have hFitBlk : Fits width (max (max (4 + sV + vBlk.length + 4) (4 + m + I.w.length + 4))
        (workBase + brBlockWorkSize B + 4 * B + 16)) := hFitTot.of_le (by
      rw [hvLen]; simp only [workBase, brTotalSize_eq]; rw [ite_eq_left ⟨hBm, hBn⟩]; omega)
    obtain ⟨y, hy, hyAns, hyMod, hyC, hyKeep⟩ := exec_brBlockSolve (x := s1)
      (vBlk := vBlk) (wBlk := I.w) hB1 (by rw [hvLen]; exact hLvLo)
      (by rw [hvLen]; exact hLvHi) hBn (by omega) ⟨hC.hzero, hC.hone, hC.htwo⟩
      ((hs1Keep brWork (by decide)).trans hW) ((hs1Keep brBound (by decide)).trans hBnd)
      (show s1.regs brA = 4 + sV from rfl) (show s1.regs brB = 4 + m from rfl)
      (show s1.regs brC = vBlk.length from hvLen.symm) (show s1.regs brD = I.w.length from rfl)
      ((hs1Keep brAns (by decide)).trans hAns)
      (fun k hk ↦ by
        change x.mem (4 + sV + k) = _; rw [Nat.add_assoc, hMemV (sV + k) (by omega)]; simp [vBlk])
      (fun k hk ↦ hMemW k hk) (Or.inl (by rw [hvLen]; unfold workBase; omega))
      (Or.inl (by unfold workBase; omega)) hFitV (I.fits_mem_w hFit) hFitBlk
    have hExec : ExecWithin width brCoverInnerCode x y (1 + ((4 + blkT) + 2)) :=
      hs0.seq (ExecWithin.branch_neg hc (hs1.seq hy))
    have hT : 1 + ((4 + blkT) + 2) ≤ (cw + 1) * (blkT + 12) + 20 := by
      rw [hcw0, Nat.zero_add, Nat.one_mul]; clear * -; omega
    refine ⟨y, hExec.mono hT, ?_, hyMod, hyC, fun r hr _ _ hAne ↦
      (hyKeep r hr hAne).trans (hs1Keep r hr)⟩
    rw [hcw0, Finset.range_one, Finset.sup_singleton, hyAns]
    have hblk0 : brCoverBlock I.w B 0 = I.w := by unfold brCoverBlock; rw [ite_eq_left (by omega)]
    rw [hblk0]

/-- Outer cover loop over `v` (`1 ≤ B ≤ m, n`): uses `brAux` (`= 28`) to hold `m - 2 * B` when
`2 * B < m`, calling `brCoverInnerCode` for each `2B`-cover block of `v`. -/
private def brCoverOuterCode : Code .standard 30 :=
  .seq (ram[ brT0 ← brBound + brBound ])
    (.branch (.lt brT0 brM)
      (.seq (ram[ brAux ← brM - brT0; brLV ← brT0; brSV ← #0 ])
        (.seq (.loop (.lt brSV brAux) (.seq brCoverInnerCode (ram[ brSV ← brSV + brBound ])))
          (.seq (ram[ brSV ← brAux ]) brCoverInnerCode)))
      (.seq (ram[ brSV ← #0; brLV ← brM ]) brCoverInnerCode))

/-- Execution certificate for `brCoverOuterCode` (`1 ≤ B ≤ m, n`): computes `lcsBRLength I.v I.w B`
in `1850 * (m * n) * (Nat.log 2 B + 1) + 40 * m + 40` instructions. -/
private theorem exec_brCoverOuter {I : LCSBRInstance} {width : ℕ} {x : Data 30}
    (hB1 : 1 ≤ I.B) (hBm : I.B ≤ I.v.length) (hBn : I.B ≤ I.w.length)
    (hC : BrConstEnv x)
    (hVB : x.regs brVBase = 4) (hWB : x.regs brWBase = 4 + I.v.length)
    (hM : x.regs brM = I.v.length) (hN : x.regs brN = I.w.length)
    (hBnd : x.regs brBound = I.B) (hW : x.regs brWork = 4 + I.v.length + I.w.length)
    (hAns : x.regs brAns = 0)
    (hMemV : ∀ k (hk : k < I.v.length), x.mem (4 + k) = I.v[k]'hk)
    (hMemW : ∀ k (hk : k < I.w.length), x.mem (4 + I.v.length + k) = I.w[k]'hk)
    (hFit : I.FitsWidth width) :
    ∃ y, ExecWithin width brCoverOuterCode x y
        (1850 * (I.v.length * I.w.length) * (Nat.log 2 I.B + 1) + 40 * I.v.length + 40) ∧
      y.regs brAns = lcsBRLength I.v I.w I.B := by
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  set cv := brTailLoopCount m B; set cw := brTailLoopCount n B
  set blkT := 1800 * (B * B) * (Nat.log 2 B + 1)
  set innerT := (cw + 1) * (blkT + 12) + 20
  set rowVal : ℕ → ℕ := fun i ↦ (Finset.range (cw + 1)).sup fun j ↦
    lcsBRLength (brCoverBlock I.v B i) (brCoverBlock I.w B j) B
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hF2B : Fits width (B + B) := hFitTot.of_le (by
    simp only [brTotalSize_eq, brBlockWorkSize_eq]; rw [ite_eq_left ⟨hBm, hBn⟩]; omega)
  have hTotalTime : (cv + 1) * (innerT + 5) + 20 ≤
      1850 * (m * n) * (Nat.log 2 B + 1) + 40 * m + 40 := by
    have hcvB : (cv + 1) * B ≤ m := brTailLoopCount_succ_mul_le hB1 hBm
    have hcwB : (cw + 1) * B ≤ n := brTailLoopCount_succ_mul_le hB1 hBn
    have hcv_le : cv + 1 ≤ m := (Nat.le_mul_of_pos_right _ hB1).trans hcvB
    have hcw_le : cw + 1 ≤ n := (Nat.le_mul_of_pos_right _ hB1).trans hcwB
    have hBB : (cv + 1) * (cw + 1) * (B * B) ≤ m * n := by
      have hm := Nat.mul_le_mul hcvB hcwB
      rw [show (cv + 1) * B * ((cw + 1) * B) = (cv + 1) * (cw + 1) * (B * B) by ring] at hm
      exact hm
    have hprod_le : (cv + 1) * (cw + 1) ≤ m * n := Nat.mul_le_mul hcv_le hcw_le
    have hL1 : 1 ≤ Nat.log 2 B + 1 := Nat.succ_pos _
    have hexp : (cv + 1) * (innerT + 5) =
        1800 * ((cv + 1) * (cw + 1) * (B * B)) * (Nat.log 2 B + 1) +
        12 * ((cv + 1) * (cw + 1)) + 25 * (cv + 1) := by
      unfold innerT blkT; ring
    have h1 : 1800 * ((cv + 1) * (cw + 1) * (B * B)) * (Nat.log 2 B + 1) ≤
        1800 * (m * n) * (Nat.log 2 B + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1800 hBB)
    have h2 : 12 * ((cv + 1) * (cw + 1)) ≤ 50 * (m * n) * (Nat.log 2 B + 1) := by
      have ha : 12 * ((cv + 1) * (cw + 1)) ≤ 50 * (m * n) := by clear * - hprod_le; omega
      exact ha.trans (Nat.le_mul_of_pos_right _ hL1)
    have hsum : 1800 * (m * n) * (Nat.log 2 B + 1) + 50 * (m * n) * (Nat.log 2 B + 1) =
        1850 * (m * n) * (Nat.log 2 B + 1) := by ring
    rw [hexp]; clear * - h1 h2 hsum hcv_le; omega
  let s0 : Data 30 := x.set brT0 (B + B)
  have hs0 : ExecWithin (B := .standard) width (ram[ brT0 ← brBound + brBound ]) x s0 1 := by
    wram_exec [hBnd]
  have hs0Keep : ∀ r : Fin 30, 18 ≤ r.1 → s0.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s0]; exact cov_set_hi hr (by decide)
  by_cases hgt : 2 * B < m
  · have hsp := brTailLoopCount_spec hB1 hgt
    have hc : (Cond.lt brT0 brM).Holds s0 := by
      rw [Cond.holds_lt, show s0.regs brT0 = B + B from rfl, hs0Keep brM (by decide), hM]; omega
    have hFm2B : Fits width (m - (B + B)) := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
    let s1 : Data 30 := ((s0.set brAux (m - (B + B))).set brLV (B + B)).set brSV 0
    have hs1 : ExecWithin (B := .standard) width
        (ram[ brAux ← brM - brT0; brLV ← brT0; brSV ← #0 ]) s0 s1 3 := by
      wram_exec [hs0Keep brM (by decide), hM, show s0.regs brT0 = B + B from rfl]
    have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAux → r ≠ brLV → r ≠ brSV →
        s1.regs r = x.regs r := fun r hr hAux hLV hSV ↦ by
      simp only [s1, Data.set, Function.update_of_ne hSV, Function.update_of_ne hLV,
        Function.update_of_ne hAux]
      exact hs0Keep r hr
    let VInv (s : Data 30) : Prop :=
      ∃ i ≤ cv, s.regs brSV = i * B ∧ s.regs brAux = m - 2 * B ∧ s.regs brLV = 2 * B ∧
        s.regs brAns = (Finset.range i).sup rowVal ∧
        Modifies (Block.mk workBase (brBlockWorkSize B)).footprint x.mem s.mem ∧
        BrConstEnv s ∧ s.regs brVBase = 4 ∧ s.regs brWBase = 4 + m ∧
        s.regs brM = m ∧ s.regs brN = n ∧ s.regs brBound = B ∧ s.regs brWork = workBase
    let VPhi (s : Data 30) : ℕ := (cv - s.regs brSV / B) * (innerT + 5)
    have hV0 : VInv s1 := ⟨0, Nat.zero_le _, by change 0 = 0 * B; simp,
      by change m - (B + B) = m - 2 * B; omega,
      by change B + B = 2 * B; omega,
      by rw [hs1Keep brAns (by decide) (by decide) (by decide) (by decide), hAns,
           Finset.range_zero, Finset.sup_empty]; rfl,
      fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
      (hs1Keep brVBase (by decide) (by decide) (by decide) (by decide)).trans hVB,
      (hs1Keep brWBase (by decide) (by decide) (by decide) (by decide)).trans hWB,
      (hs1Keep brM (by decide) (by decide) (by decide) (by decide)).trans hM,
      (hs1Keep brN (by decide) (by decide) (by decide) (by decide)).trans hN,
      (hs1Keep brBound (by decide) (by decide) (by decide) (by decide)).trans hBnd,
      (hs1Keep brWork (by decide) (by decide) (by decide) (by decide)).trans hW⟩
    obtain ⟨s2, hs2, ⟨iEnd, _, hs2SV, hs2Aux, hs2LV, hs2Ans, hs2Mod, hs2C, hs2VB, hs2WB, hs2M,
        hs2N, hs2Bnd, hs2W⟩, hstop⟩ :=
      ExecWithin.loop_potential (w := width) (cond := .lt brSV brAux)
        (body := .seq brCoverInnerCode (ram[ brSV ← brSV + brBound ])) VInv VPhi
        (fun s ⟨i, _, hsSV, hsAux, hsLV, hsAns, hsMod, hsC, hsVB, hsWB, hsM, hsN, hsBnd, hsW⟩
            hcV ↦ by
          have hiB_lt : i * B < m - 2 * B := by rw [Cond.holds_lt, hsSV, hsAux] at hcV; exact hcV
          have hi_lt : i < cv := by
            by_contra hge
            have h1 := Nat.mul_le_mul_right B (show cv ≤ i by omega)
            dsimp only [cv] at h1
            have h2 := hsp.2.1; omega
          have hvEq : brCoverBlock I.v B i = (I.v.drop (i * B)).take (2 * B) := by
            unfold brCoverBlock; rw [ite_eq_right (by omega), ite_eq_left hi_lt]
          obtain ⟨sa, hsa, hsaAns, hsaMod, hsaC, hsaKeep⟩ := exec_brCoverInner (x := s)
            hB1 hBm hBn (by omega) le_rfl (by omega) hsC hsVB hsWB hsM hsN hsBnd hsW hsSV hsLV
            hsAns
            (fun k hk ↦ (hsMod _ (by
              simp only [Block.mem_footprint, Block.Owns, workBase]; omega)).trans (hMemV k hk))
            (fun k hk ↦ (hsMod _ (by
              simp only [Block.mem_footprint, Block.Owns, workBase]; omega)).trans (hMemW k hk))
            hFit
          have hFi1B : Fits width (i * B + B) :=
            hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
          let sb : Data 30 := sa.set brSV (i * B + B)
          have hsb : ExecWithin (B := .standard) width (ram[ brSV ← brSV + brBound ]) sa sb 1 := by
            wram_exec [hsaKeep brSV (by decide) (by decide) (by decide) (by decide), hsSV,
              hsaKeep brBound (by decide) (by decide) (by decide) (by decide), hsBnd]
          have hsbAns : sb.regs brAns = (Finset.range (i + 1)).sup rowVal := by
            change sa.regs brAns = _; rw [hsaAns, ← hvEq]
            symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
          refine ⟨sb, innerT + 1, hsa.seq hsb,
            ⟨i + 1, hi_lt, by change i * B + B = (i + 1) * B; ring,
             (hsaKeep brAux (by decide) (by decide) (by decide) (by decide)).trans hsAux,
             (hsaKeep brLV (by decide) (by decide) (by decide) (by decide)).trans hsLV,
             hsbAns, fun z hz ↦ (hsaMod z hz).trans (hsMod z hz),
             ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩,
             (hsaKeep brVBase (by decide) (by decide) (by decide) (by decide)).trans hsVB,
             (hsaKeep brWBase (by decide) (by decide) (by decide) (by decide)).trans hsWB,
             (hsaKeep brM (by decide) (by decide) (by decide) (by decide)).trans hsM,
             (hsaKeep brN (by decide) (by decide) (by decide) (by decide)).trans hsN,
             (hsaKeep brBound (by decide) (by decide) (by decide) (by decide)).trans hsBnd,
             (hsaKeep brWork (by decide) (by decide) (by decide) (by decide)).trans hsW⟩, by
            dsimp only [VPhi]
            rw [hsSV, show sb.regs brSV = (i + 1) * B by change i * B + B = _; ring,
              Nat.mul_div_cancel i (by omega : 0 < B),
              Nat.mul_div_cancel (i + 1) (by omega : 0 < B)]
            have hsub : cv - i = (cv - (i + 1)) + 1 := by omega
            have hmul : (cv - (i + 1) + 1) * (innerT + 5) =
                (cv - (i + 1)) * (innerT + 5) + (innerT + 5) :=
              (Nat.add_mul _ 1 _).trans (by rw [Nat.one_mul])
            rw [hsub, hmul]; clear * -; omega⟩) hV0
    have hiEndEq : iEnd = cv := by
      have hge : m - 2 * B ≤ iEnd * B := by rw [Cond.holds_lt, hs2SV, hs2Aux] at hstop; omega
      by_contra hne
      have hlt : iEnd < cv := by omega
      have := hsp.1 iEnd hlt; omega
    subst hiEndEq
    let s3 : Data 30 := s2.set brSV (m - 2 * B)
    have hs3 : ExecWithin (B := .standard) width (ram[ brSV ← brAux ]) s2 s3 1 := by
      wram_exec [hs2Aux]
    have hvTailEq : brCoverBlock I.v B cv = (I.v.drop (m - 2 * B)).take (2 * B) := by
      unfold brCoverBlock; rw [ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _)]
    obtain ⟨y, hy, hyAns, _, _, _⟩ := exec_brCoverInner (x := s3)
      hB1 hBm hBn (by omega) le_rfl (by omega) ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩
      hs2VB hs2WB hs2M hs2N hs2Bnd hs2W (show s3.regs brSV = m - 2 * B from rfl) hs2LV hs2Ans
      (fun k hk ↦ (hs2Mod _ (by
        simp only [Block.mem_footprint, Block.Owns, workBase]; omega)).trans (hMemV k hk))
      (fun k hk ↦ (hs2Mod _ (by
        simp only [Block.mem_footprint, Block.Owns, workBase]; omega)).trans (hMemW k hk))
      hFit
    have hyAns' : y.regs brAns = lcsBRLength I.v I.w B := by
      rw [hyAns, ← hvTailEq, lcsBRLength_eq_sup_brCoverBlock hB1 hBm hBn]
      symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
    have hVPhi0 : VPhi s1 = cv * (innerT + 5) := by dsimp only [VPhi]; simp [s1]
    have hExec : ExecWithin width brCoverOuterCode x y
        (1 + ((3 + ((VPhi s1 + 2) + (1 + innerT))) + 1)) :=
      hs0.seq (ExecWithin.branch_pos hc (hs1.seq (hs2.seq (hs3.seq hy))))
    have hT : 1 + ((3 + ((VPhi s1 + 2) + (1 + innerT))) + 1) ≤ (cv + 1) * (innerT + 5) + 20 := by
      rw [hVPhi0, Nat.add_mul, Nat.one_mul]; clear * -; omega
    exact ⟨y, hExec.mono (hT.trans hTotalTime), hyAns'⟩
  · have hcv0 : cv = 0 := by unfold cv brTailLoopCount; rw [ite_eq_left (by omega)]
    have hc : ¬(Cond.lt brT0 brM).Holds s0 := by
      rw [Cond.holds_lt, show s0.regs brT0 = B + B from rfl, hs0Keep brM (by decide), hM]; omega
    let s1 : Data 30 := (s0.set brSV 0).set brLV m
    have hs1 : ExecWithin (B := .standard) width (ram[ brSV ← #0; brLV ← brM ]) s0 s1 2 := by
      wram_exec [hs0Keep brM (by decide), hM]
    have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brSV → r ≠ brLV → s1.regs r = x.regs r :=
      fun r hr hSV hLV ↦ by
        simp only [s1, Data.set, Function.update_of_ne hLV, Function.update_of_ne hSV]
        exact hs0Keep r hr
    obtain ⟨y, hy, hyAns, _, _, _⟩ := exec_brCoverInner (x := s1)
      hB1 hBm hBn hBm (by omega) (by omega) ⟨hC.hzero, hC.hone, hC.htwo⟩
      ((hs1Keep brVBase (by decide) (by decide) (by decide)).trans hVB)
      ((hs1Keep brWBase (by decide) (by decide) (by decide)).trans hWB)
      ((hs1Keep brM (by decide) (by decide) (by decide)).trans hM)
      ((hs1Keep brN (by decide) (by decide) (by decide)).trans hN)
      ((hs1Keep brBound (by decide) (by decide) (by decide)).trans hBnd)
      ((hs1Keep brWork (by decide) (by decide) (by decide)).trans hW)
      (show s1.regs brSV = 0 from rfl) (show s1.regs brLV = m from rfl)
      ((hs1Keep brAns (by decide) (by decide) (by decide)).trans hAns)
      hMemV hMemW hFit
    have hExec : ExecWithin width brCoverOuterCode x y (1 + ((2 + innerT) + 2)) :=
      hs0.seq (ExecWithin.branch_neg hc (hs1.seq hy))
    have hT : 1 + ((2 + innerT) + 2) ≤ (cv + 1) * (innerT + 5) + 20 := by
      rw [hcv0, Nat.zero_add, Nat.one_mul]; clear * -; omega
    refine ⟨y, hExec.mono (hT.trans hTotalTime), ?_⟩
    rw [hyAns, max_eq_right (Nat.zero_le _), lcsBRLength_eq_sup_brCoverBlock hB1 hBm hBn,
      show brTailLoopCount I.v.length B = 0 from hcv0,
      Finset.range_one, Finset.sup_singleton]
    have hblk0 : brCoverBlock I.v B 0 = (I.v.drop 0).take m := by
      unfold brCoverBlock; rw [ite_eq_left (by omega)]; simp [m]
    rw [hblk0]

/-! ## Top-Level Exact `O(N log B)` Word-RAM Program (`lcsBRProgram`) -/

/-- Structured Word-RAM code for exact `LCS-BR` (`sec:bwin`, Theorem 5 `thm:lcs_b`,
`main.tex:516-529`). -/
private def lcsBRCode : Code .standard 30 :=
  .seq (ram[
      brZero ← #0; brOne ← #1; brTwo ← #2;
      brM ← *brOne; brN ← *brTwo; brT0 ← #3; brBound ← *brT0; brAns ← #0 ])
    (.branch (.lt brZero brBound)
      (.branch (.lt brZero brM)
        (.branch (.lt brZero brN)
          (.seq (ram[ brVBase ← #4; brWBase ← brVBase + brM; brWork ← brWBase + brN ])
            (.branch (.lt brM brBound)
              (.seq (ram[ brSV ← brVBase; brSW ← brWBase; brLV ← brM; brLW ← brN ])
                brSweepFixedACode)
              (.branch (.lt brN brBound)
                (.seq (ram[ brSV ← brWBase; brSW ← brVBase; brLV ← brN; brLW ← brM ])
                  brSweepFixedACode)
                brCoverOuterCode)))
          (ram[ brT0 ← brZero ]))
        (ram[ brT0 ← brZero ]))
      (ram[ brT0 ← brZero ]))

/-- Standard-basis 30-register Word-RAM program computing `lcsBRLength I.v I.w I.B` in
`O(N * (Nat.log 2 B + 1))` instructions (`sec:bwin`, Theorem 5 `thm:lcs_b`, `main.tex:516-529`). -/
public def lcsBRProgram : Program .standard 30 :=
  lcsBRCode.program brAns

/-- Exact `O(N * (Nat.log 2 B + 1))` execution certificate for `lcsBRProgram`. -/
public theorem computesInTime_lcsBRProgram :
    lcsBRProgram.ComputesInTime
      (fun _ (I : LCSBRInstance) ↦ I.encode)
      (fun I _ ↦ 1900 * (I.v.length * I.w.length) * (Nat.log 2 I.B + 1) +
        60 * (I.v.length + I.w.length) + 120)
      (fun I w ↦ I.FitsWidth w)
      (fun I : LCSBRInstance ↦ lcsBRLength I.v I.w I.B) := by
  unfold lcsBRProgram
  refine lcsBRCode.computesInTime_program
    (encode := fun _ (I : LCSBRInstance) ↦ I.encode)
    (time := fun I _ ↦ 1900 * (I.v.length * I.w.length) * (Nat.log 2 I.B + 1) +
      60 * (I.v.length + I.w.length) + 119)
    (allowed := fun I w ↦ I.FitsWidth w)
    (f := fun I : LCSBRInstance ↦ lcsBRLength I.v I.w I.B)
    brAns fun I width hFit _ ↦ ?_
  set m := I.v.length; set n := I.w.length; set B := I.B; set workBase := 4 + m + n
  have hFitTot : Fits width (brTotalSize m n B) := I.fits_totalSize hFit
  have hF3 : Fits width 3 := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
  have hFm : Fits width m := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
  have hFn : Fits width n := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
  have hFB : Fits width B := I.fits_B hFit
  let s0 : Data 30 := (((((((((Data.init I.encode : Data 30).set brZero 0).set brOne 1).set
    brTwo 2).set brM m).set brN n).set brT0 3).set brBound B).set brAns 0)
  have hs0 : ExecWithin (B := .standard) width (ram[
      brZero ← #0; brOne ← #1; brTwo ← #2;
      brM ← *brOne; brN ← *brTwo; brT0 ← #3; brBound ← *brT0; brAns ← #0 ])
      (.init I.encode) s0 8 := by
    wram_exec [I.init_mem_m (r := 30), I.init_mem_n (r := 30), I.init_mem_B (r := 30)]
  have hs0C : BrConstEnv s0 := ⟨rfl, rfl, rfl⟩
  by_cases hBpos : 0 < B
  · have hcB : (Cond.lt brZero brBound).Holds s0 := by
      rw [Cond.holds_lt, hs0C.hzero, show s0.regs brBound = B from rfl]; exact hBpos
    by_cases hmpos : 0 < m
    · have hcm : (Cond.lt brZero brM).Holds s0 := by
        rw [Cond.holds_lt, hs0C.hzero, show s0.regs brM = m from rfl]; exact hmpos
      by_cases hnpos : 0 < n
      · have hcn : (Cond.lt brZero brN).Holds s0 := by
          rw [Cond.holds_lt, hs0C.hzero, show s0.regs brN = n from rfl]; exact hnpos
        have hF4 : Fits width 4 := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
        have hF4m : Fits width (4 + m) := hFitTot.of_le (by simp only [brTotalSize_eq]; omega)
        have hF4mn : Fits width workBase :=
          hFitTot.of_le (by simp only [workBase, brTotalSize_eq]; omega)
        let s1 : Data 30 := ((s0.set brVBase 4).set brWBase (4 + m)).set brWork workBase
        have hs1 : ExecWithin (B := .standard) width
            (ram[ brVBase ← #4; brWBase ← brVBase + brM; brWork ← brWBase + brN ]) s0 s1 3 := by
          wram_exec [show s0.regs brM = m from rfl, show s0.regs brN = n from rfl]
        by_cases hmB : m < B
        · have hcmB : (Cond.lt brM brBound).Holds s1 := by
            rw [Cond.holds_lt, show s1.regs brM = m from rfl, show s1.regs brBound = B from rfl]
            exact hmB
          let s2 : Data 30 := (((s1.set brSV 4).set brSW (4 + m)).set brLV m).set brLW n
          have hs2 : ExecWithin (B := .standard) width
              (ram[ brSV ← brVBase; brSW ← brWBase; brLV ← brM; brLW ← brN ]) s1 s2 4 := by
            wram_exec [show s1.regs brVBase = 4 from rfl, show s1.regs brWBase = 4 + m from rfl,
              show s1.regs brM = m from rfl, show s1.regs brN = n from rfl]
          obtain ⟨y, hy, hyAns⟩ := exec_brSweepFixedA (x := s2) (a := I.v) (b := I.w)
            hmpos hnpos (Nat.le_of_lt hmB) ⟨rfl, rfl, rfl⟩
            (show s2.regs brSV = 4 from rfl) (show s2.regs brSW = 4 + m from rfl)
            (show s2.regs brLV = m from rfl) (show s2.regs brLW = n from rfl)
            (show s2.regs brBound = B from rfl) (show s2.regs brWork = workBase from rfl)
            (fun i hi ↦ I.init_mem_v (r := 30) hi) (fun j hj ↦ I.init_mem_w (r := 30) hj)
            (by unfold workBase; omega) (by unfold workBase; omega)
            (I.fits_mem_v hFit) (I.fits_mem_w hFit)
            (hFitTot.of_le (by simp only [workBase, brTotalSize_eq]; omega))
          have hExec : ExecWithin width lcsBRCode (.init I.encode) y
              (8 + ((((3 + ((4 + (16 * (m * n) + 18 * m + 50 * n + 50)) + 1)) + 1) + 1) + 1)) :=
            hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
              (ExecWithin.branch_pos hcn (hs1.seq (ExecWithin.branch_pos hcmB (hs2.seq hy))))))
          have h16 : 16 * (m * n) ≤ 1900 * (m * n) * (Nat.log 2 B + 1) :=
            (show 16 * (m * n) ≤ 1900 * (m * n) by omega).trans
              (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
          exact ⟨y, hExec.mono (by clear * - h16; omega), hyAns⟩
        · have hcmB : ¬(Cond.lt brM brBound).Holds s1 := by
            rw [Cond.holds_lt, show s1.regs brM = m from rfl, show s1.regs brBound = B from rfl]
            exact hmB
          by_cases hnB : n < B
          · have hcnB : (Cond.lt brN brBound).Holds s1 := by
              rw [Cond.holds_lt, show s1.regs brN = n from rfl, show s1.regs brBound = B from rfl]
              exact hnB
            let s2 : Data 30 := (((s1.set brSV (4 + m)).set brSW 4).set brLV n).set brLW m
            have hs2 : ExecWithin (B := .standard) width
                (ram[ brSV ← brWBase; brSW ← brVBase; brLV ← brN; brLW ← brM ]) s1 s2 4 := by
              wram_exec [show s1.regs brWBase = 4 + m from rfl, show s1.regs brVBase = 4 from rfl,
                show s1.regs brN = n from rfl, show s1.regs brM = m from rfl]
            obtain ⟨y, hy, hyAns⟩ := exec_brSweepFixedA (x := s2) (a := I.w) (b := I.v)
              hnpos hmpos (Nat.le_of_lt hnB) ⟨rfl, rfl, rfl⟩
              (show s2.regs brSV = 4 + m from rfl) (show s2.regs brSW = 4 from rfl)
              (show s2.regs brLV = n from rfl) (show s2.regs brLW = m from rfl)
              (show s2.regs brBound = B from rfl) (show s2.regs brWork = workBase from rfl)
              (fun j hj ↦ I.init_mem_w (r := 30) hj) (fun i hi ↦ I.init_mem_v (r := 30) hi)
              (by unfold workBase; omega) (by unfold workBase; omega)
              (I.fits_mem_w hFit) (I.fits_mem_v hFit)
              (hFitTot.of_le (by simp only [workBase, brTotalSize_eq]; omega))
            have hExec : ExecWithin width lcsBRCode (.init I.encode) y
                (8 + ((((3 + (((4 + (16 * (n * m) + 18 * n + 50 * m + 50)) + 1) + 2)) + 1) + 1) +
                  1)) :=
              hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
                (ExecWithin.branch_pos hcn (hs1.seq (ExecWithin.branch_neg hcmB
                  (ExecWithin.branch_pos hcnB (hs2.seq hy)))))))
            have h16 : 16 * (n * m) ≤ 1900 * (m * n) * (Nat.log 2 B + 1) := by
              rw [Nat.mul_comm n m]
              exact (show 16 * (m * n) ≤ 1900 * (m * n) by omega).trans
                (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            exact ⟨y, hExec.mono (by clear * - h16; omega), hyAns.trans (lcsBRLength_comm _ _ _)⟩
          · have hcnB : ¬(Cond.lt brN brBound).Holds s1 := by
              rw [Cond.holds_lt, show s1.regs brN = n from rfl, show s1.regs brBound = B from rfl]
              exact hnB
            obtain ⟨y, hy, hyAns⟩ := exec_brCoverOuter (x := s1) hBpos (by omega) (by omega)
              ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
              (fun i hi ↦ I.init_mem_v (r := 30) hi) (fun j hj ↦ I.init_mem_w (r := 30) hj) hFit
            have hExec : ExecWithin width lcsBRCode (.init I.encode) y
                (8 + ((((3 + (((1850 * (m * n) * (Nat.log 2 B + 1) + 40 * m + 40) + 2) + 2)) +
                  1) + 1) + 1)) :=
              hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
                (ExecWithin.branch_pos hcn (hs1.seq (ExecWithin.branch_neg hcmB
                  (ExecWithin.branch_neg hcnB hy))))))
            have h1850 : 1850 * (m * n) * (Nat.log 2 B + 1) ≤ 1900 * (m * n) * (Nat.log 2 B + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            exact ⟨y, hExec.mono (by clear * - h1850; omega), hyAns⟩
      · have hcn : ¬(Cond.lt brZero brN).Holds s0 := by
          rw [Cond.holds_lt, hs0C.hzero, show s0.regs brN = n from rfl]; exact hnpos
        let y : Data 30 := s0.set brT0 0
        have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
          wram_exec [hs0C.hzero]
        exact ⟨y, (hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_pos hcm
          (ExecWithin.branch_neg hcn hnop)))).mono (by omega),
          (lcsBRLength_eq_zero_of_zero (Or.inr (Or.inr (by omega)))).symm⟩
    · have hcm : ¬(Cond.lt brZero brM).Holds s0 := by
        rw [Cond.holds_lt, hs0C.hzero, show s0.regs brM = m from rfl]; exact hmpos
      let y : Data 30 := s0.set brT0 0
      have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
        wram_exec [hs0C.hzero]
      exact ⟨y, (hs0.seq (ExecWithin.branch_pos hcB (ExecWithin.branch_neg hcm hnop))).mono
        (by omega), (lcsBRLength_eq_zero_of_zero (Or.inr (Or.inl (by omega)))).symm⟩
  · have hcB : ¬(Cond.lt brZero brBound).Holds s0 := by
      rw [Cond.holds_lt, hs0C.hzero, show s0.regs brBound = B from rfl]; exact hBpos
    let y : Data 30 := s0.set brT0 0
    have hnop : ExecWithin (B := .standard) width (ram[ brT0 ← brZero ]) s0 y 1 := by
      wram_exec [hs0C.hzero]
    exact ⟨y, (hs0.seq (ExecWithin.branch_neg hcB hnop)).mono (by omega),
      (lcsBRLength_eq_zero_of_zero (Or.inl (by omega))).symm⟩

/-- Theorem 5 (`thm:lcs_b`, `main.tex:526-529`): `LCS-BR` is uniformly computable on the standard
Word-RAM in `O(N * (Nat.log 2 B + 1))` time for all instances `I : LCSBRInstance`. -/
public theorem uniformComputableInTime_lcsBR :
    UniformComputableInTime .standard
      (fun I : LCSBRInstance ↦ lcsBRLength I.v I.w I.B)
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 1900 * (I.v.length * I.w.length) * (Nat.log 2 I.B + 1) +
        60 * (I.v.length + I.w.length) + 120)
      (fun I w ↦ I.FitsWidth w) :=
  ⟨30, lcsBRProgram, computesInTime_lcsBRProgram, LCSBRInstance.inputAdmissible⟩

/-- Clean `O(N * (Nat.log 2 B + 1))` specialization of Theorem 5 (`thm:lcs_b`, `main.tex:526-529`)
for all nonempty instances (`1 ≤ |v|`, `1 ≤ |w|`, `1 ≤ B`). -/
public theorem uniformComputableInTime_lcsBR_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSBRInstance // 1 ≤ I.v.length ∧ 1 ≤ I.w.length ∧ 1 ≤ I.B } ↦
        lcsBRLength I.1.v I.1.w I.1.B)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 2200 * (I.1.v.length * I.1.w.length) * (Nat.log 2 I.1.B + 1))
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨30, lcsBRProgram, ?_, fun I ↦ LCSBRInstance.inputAdmissible I.1⟩
  intro ⟨I, hm1, hn1, _⟩ w hw hif
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsBRProgram I w hw hif
  refine ⟨t, ht, htle.trans ?_⟩
  set m := I.v.length; set n := I.w.length; set B := I.B
  have h1 : 1 ≤ m * n := Nat.mul_le_mul hm1 hn1
  have hm : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
  have hn : n ≤ m * n := Nat.le_mul_of_pos_left n hm1
  have hL : 1 ≤ Nat.log 2 B + 1 := Nat.succ_pos _
  have hmnL : m * n ≤ (m * n) * (Nat.log 2 B + 1) := Nat.le_mul_of_pos_right _ hL
  have h1900 : 1900 * (m * n) * (Nat.log 2 B + 1) + 300 * ((m * n) * (Nat.log 2 B + 1)) =
      2200 * (m * n) * (Nat.log 2 B + 1) := by ring
  change 1900 * (m * n) * (Nat.log 2 B + 1) + 60 * (m + n) + 120 ≤
    2200 * (m * n) * (Nat.log 2 B + 1)
  clear * - h1 hm hn hmnL h1900; omega

/-! ## Subpolynomial Asymptotic Bound `O(N log B) ⊆ O(N B^{o(1)})` (Theorem 5) -/

/-- Asymptotic subsumption completing Theorem 5 (`thm:lcs_b`, `main.tex:526-529`): for every
`ε > 0`, there is an explicit constant `C > 0` (`C = 1 + 1 / (ε * Real.log 2)`) such that
`N * (Nat.log 2 B + 1) ≤ C * N * B ^ ε` for all `N : ℕ` and `1 ≤ B`. -/
public theorem lcsBR_log_subpolynomial :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N B : ℕ, 1 ≤ B →
      ((N * (Nat.log 2 B + 1) : ℕ) : ℝ) ≤ C * (N : ℝ) * (B : ℝ) ^ ε := by
  intro ε hε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom : (0 : ℝ) < ε * Real.log 2 := mul_pos hε hlog2
  refine ⟨1 + 1 / (ε * Real.log 2), by linarith [div_pos one_pos hdenom], fun N B hB1 ↦ ?_⟩
  set L := Nat.log 2 B
  have hpow : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
  have hrpow : ((2 : ℝ) ^ L) ^ ε ≤ (B : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) hpow (le_of_lt hε)
  have hexp_eq : ((2 : ℝ) ^ L) ^ ε = Real.exp (Real.log 2 * ((L : ℝ) * ε)) := by
    rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp_ge : Real.log 2 * ((L : ℝ) * ε) + 1 ≤ (B : ℝ) ^ ε :=
    (Real.add_one_le_exp _).trans (hexp_eq ▸ hrpow)
  have hone_le : (1 : ℝ) ≤ (B : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hB1 : (1 : ℝ) ≤ (B : ℝ)) (le_of_lt hε)
  have hL_le : (L : ℝ) ≤ (1 / (ε * Real.log 2)) * (B : ℝ) ^ ε := by
    have hmul_le : (L : ℝ) * (ε * Real.log 2) ≤ (B : ℝ) ^ ε := by linarith
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hdenom).mpr hmul_le
  have hsum : (L : ℝ) + 1 ≤ (1 + 1 / (ε * Real.log 2)) * (B : ℝ) ^ ε := by
    have h1 : (1 + 1 / (ε * Real.log 2)) * (B : ℝ) ^ ε =
        (B : ℝ) ^ ε + (1 / (ε * Real.log 2)) * (B : ℝ) ^ ε := by ring
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  push_cast
  have hmulN := mul_le_mul_of_nonneg_left hsum hN0
  linarith [show (N : ℝ) * ((1 + 1 / (ε * Real.log 2)) * (B : ℝ) ^ ε) =
    (1 + 1 / (ε * Real.log 2)) * (N : ℝ) * (B : ℝ) ^ ε by ring]

/-! ## Concrete Non-Degenerate Witness for `LCS-BR` -/

/-- Concrete non-degenerate joint non-vacuity witness for Theorem 5 (`lcsBRProgram`): on
`v = [0, 1, 2, 0, 1]`, `w = [2, 0, 1, 2, 1, 0]`, `B = 3` (`1 ≤ B < |v| < |w|`, `width = 16`),
`lcsBRProgram` returns the exact value `lcsBRLength v w 3 = 3` within
`2200 * (5 * 6) * (Nat.log 2 3 + 1)` Word-RAM steps. -/
public theorem lcsBR_nonvacuity_witness :
    let I : LCSBRInstance := ⟨[0, 1, 2, 0, 1], [2, 0, 1, 2, 1, 0], 3⟩
    I.FitsWidth 16 ∧ lcsBRLength I.v I.w I.B = 3 ∧
      ∃ t, Executes 16 lcsBRProgram (.init I.encode) 3 t ∧
        t ≤ 2200 * (I.v.length * I.w.length) * (Nat.log 2 I.B + 1) := by
  intro I
  have hFit : I.FitsWidth 16 := by
    change max (max 3 (brTotalSize 5 6 3))
      (max ([0, 1, 2, 0, 1].foldr max 0) ([2, 0, 1, 2, 1, 0].foldr max 0)) < 2 ^ 16
    simp only [brTotalSize_eq, brBlockWorkSize_eq]; decide
  have hlcs : lcsBRLength I.v I.w I.B = 3 := by
    change lcsBRLength I.v I.w 3 = 3
    apply le_antisymm
    · obtain ⟨⟨p, _, q, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff I.v I.w 3 _).mp rfl
      rw [← hEq]
      have h1 := lcsLength_le_left ((I.v.drop p).take 3) ((I.w.drop q).take 3)
      have h2 : ((I.v.drop p).take 3).length ≤ 3 := List.length_take_le _ _
      omega
    · have h0 := ((lcsBRLength_eq_iff I.v I.w 3 _).mp rfl).2 0 1
      have hmatch : ((I.v.drop 0).take 3) = [0, 1, 2] ∧ ((I.w.drop 1).take 3) = [0, 1, 2] :=
        ⟨rfl, rfl⟩
      rw [hmatch.1, hmatch.2] at h0
      have hself : 3 ≤ lcsLength [0, 1, 2] [0, 1, 2] :=
        length_le_lcsLength (x := [0, 1, 2]) (List.Sublist.refl _) (List.Sublist.refl _)
      omega
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsBRProgram I 16 hFit (I.inputFits_of_fitsWidth hFit)
  dsimp only at ht htle
  rw [hlcs] at ht
  refine ⟨hFit, hlcs, t, ht, htle.trans ?_⟩
  change 1900 * (5 * 6) * (Nat.log 2 3 + 1) + 60 * (5 + 6) + 120 ≤
    2200 * (5 * 6) * (Nat.log 2 3 + 1)
  have hlog : Nat.log 2 3 = 1 := by decide
  rw [hlog]; decide

end Papers.arxiv_2304_05270
