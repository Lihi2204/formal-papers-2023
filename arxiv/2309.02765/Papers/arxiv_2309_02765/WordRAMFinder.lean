module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.WordRAMFinderCore

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# `O(log n)`-Time Word RAM Representation Finder (Section 3, Theorem 4 & Remark 5)

Completes **Theorem 4** and **Remark 5** (`main.tex:325-341`): defines the Phase 3a–4 subprograms
(accepting-state scan, backtracking, and output array reversal) on top of
`Papers.arxiv_2309_02765.WordRAMFinderCore`, composes all phases into `finderCode` /
`finderProgram`, and establishes the `O(Nat.log 2 n + 1)` Word RAM runtime bound for every regular
complete binary Fibonacci representation language.

## Main definitions

- `Papers.arxiv_2309_02765.finderTimeConst`: linear time constant parameterized by a
  `CompDFA Bool`.
- `Papers.arxiv_2309_02765.finderCode`, `Papers.arxiv_2309_02765.finderProgram`:
  structured and flat `Cslib.WordRAM` programs parameterized by a `CompDFA Bool`.

## Main results

- `Papers.arxiv_2309_02765.finderProgram_computesListInTime`: exact `O(Nat.log 2 n + 1)` Word
  RAM runtime and correctness certificate for any complete `CompDFA Bool`.
- `Papers.arxiv_2309_02765.exists_wordRAM_log_time_finder` (**Theorem 4 & Remark 5**): for any
  regular complete `L : Language Bool`, there exists a fixed Word RAM program computing a
  representation in `L` for every `n : ℕ` in `O(Nat.log 2 n + 1)` instructions.
-/

public section

namespace Papers.arxiv_2309_02765

open Cslib.WordRAM

/-- Linear time constant `c` so the total Word RAM instruction count on input `n` is
`≤ finderTimeConst M * (Nat.log 2 n + 1)`. -/
@[expose]
def finderTimeConst (M : CompDFA Bool) : ℕ :=
  400 * (finderWidth M + 6) * (M.numStates + 4)

/-! ## Phase 3a–4 Word RAM subprograms -/

private def scanAcceptBody (M : CompDFA Bool) : Code .standard 16 := ram[
  rT0 ← rL * rLim;
  rT0 ← rT0 + rDPBase;
  rT0 ← rT0 + rS;
  rT0 ← *rT0;
  if rZero < rT0 then [
    rT1 ← #(2 + 6 * finderWidth M);
    rT1 ← rT1 + rS;
    rT1 ← *rT1;
    if rZero < rT1 then [
      rAct ← rS
    ] else [
      rT0 ← #0
    ]
  ] else [
    rT0 ← #0
  ];
  rS ← rS + rOne ]

/-- Phase 3a: scan layer `L` for an accepting reachable state into `rAct`. -/
def scanAcceptCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (ram[ rAct ← #(finderWidth M); rS ← #0 ])
    (.loop (.lt rS rLim) (scanAcceptBody M))

private def backtrackRead : Code .standard 16 := ram[
  rT0 ← rL - rIdx;
  rT0 ← rT0 * rLim;
  rT0 ← rT0 + rDPBase;
  rT0 ← rT0 + rAct;
  rT0 ← *rT0 ]

private def backtrackUnpack : Code .standard 16 := ram[
  rT0 ← rT0 - rOne;
  rT1 ← #3;
  rAct ← rT0 / rT1;
  rT2 ← rT0 % rT1 ]

private def backtrackDecode : Code .standard 16 :=
  .seq backtrackRead backtrackUnpack

private def backtrackEmit : Code .standard 16 := ram[
  rT1 ← #2;
  if rT2 < rT1 then [
    rT0 ← rRevBase + rN;
    *rT0 ← rT2;
    rN ← rN + rOne
  ] else [
    rT0 ← #0
  ];
  rIdx ← rIdx + rOne ]

private def backtrackBody : Code .standard 16 :=
  .seq backtrackDecode backtrackEmit

/-- Phase 3b: backtrack `L` layers from `(L, rAct)` writing reversed bits to `revBase`. -/
def backtrackCode : Code .standard 16 :=
  .seq (ram[ rN ← #0; rIdx ← #0 ]) (.loop (.lt rIdx rL) backtrackBody)

private def reverseOutBody : Code .standard 16 := ram[
  rT0 ← rN - rOne;
  rT0 ← rT0 - rIdx;
  rT0 ← rRevBase + rT0;
  rT0 ← *rT0;
  rT1 ← finderOutReg + rOne;
  rT1 ← rT1 + rIdx;
  *rT1 ← rT0;
  rIdx ← rIdx + rOne ]

/-- Phase 4: write length header `rN` at `finderOutReg` and reverse emitted bits into output. -/
def reverseOutCode : Code .standard 16 :=
  .seq (ram[ *finderOutReg ← rN; rIdx ← #0 ]) (.loop (.lt rIdx rN) reverseOutBody)

/-- Full structured Word RAM program finding a representation in `M.lang` for `n` in
`O(Nat.log 2 n + 1)` instructions (`main.tex:325-341`, Theorem 4 & Remark 5). -/
def finderCode (M : CompDFA Bool) : Code .standard 16 :=
  .seq (initTablesCode M) <|
  .seq (fibGenCode M) <|
  .seq (greedyCode M) <|
  .seq (dpRunCode M) <|
  .seq (scanAcceptCode M) <|
  .seq backtrackCode reverseOutCode

/-- Flat Word RAM program corresponding to `finderCode M`. -/
def finderProgram (M : CompDFA Bool) : Program .standard 16 :=
  (finderCode M).program finderOutReg

/-! ## Phases 3a–4 execution proofs -/

private theorem scanAcceptCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16)
    (hbr : FinderBaseRegs M n x) (hlim : x.regs rLim = finderWidth M)
    (htbl : FinderTablesHold M x.mem)
    (hdp : ∀ t ≤ finderL M n, ∀ u < finderWidth M,
      x.mem (x.regs rDPBase + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) :
    ∃ y, ExecWithin w (scanAcceptCode M) x y (20 * finderWidth M + 4) ∧
      FinderBaseRegs M n y ∧ y.regs rLim = finderWidth M ∧
      y.regs rAct = dpAcceptState M (finderYWord M n) ∧ y.mem = x.mem := by
  have hyw_len := finderYWord_length M n
  have hfit_dp := finderFit_dp M n hw
  have hfK : Fits w (finderWidth M) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf0 : Fits w 0 := hfit_dp.of_le (by omega)
  let x0 := (x.set rAct (finderWidth M)).set rS 0
  have hx0 : ExecWithin w (ram[ rAct ← #(finderWidth M); rS ← #0 ] : Code .standard 16) x x0 2 := by
    wram_exec [hfK, hf0]
  let P (k : ℕ) (s : Data 16) : Prop :=
    FinderBaseRegs M n s ∧ s.regs rLim = finderWidth M ∧
    s.regs rAct = dpScanAccept M (dpLayer M (finderYWord M n) (finderL M n)) k ∧ s.mem = x.mem
  have hx0_P : P 0 x0 := ⟨(hbr.set_of_ge9 (by decide) _).set_of_ge9 (by decide) _,
    by simp +decide [x0, hlim], by simp +decide [x0, dpScanAccept_zero], rfl⟩
  have hbody : ∀ s, P (s.regs rS) s → s.regs rS < finderWidth M →
      ∃ z, ExecWithin w (scanAcceptBody M) s z 18 ∧ P (s.regs rS + 1) z ∧
        z.regs rS = s.regs rS + 1 := by
    intro s ⟨sbr, slim, sact, smem⟩ hlt
    set k := s.regs rS with hk
    have hf_LK : Fits w (finderL M n * finderWidth M) :=
      hfit_dp.of_le (by nlinarith [finderWidth_pos M])
    have hf_row : Fits w (finderL M n * finderWidth M + finderDPBase M n) :=
      hfit_dp.of_le (by nlinarith [finderWidth_pos M])
    have hf_cell : Fits w (finderL M n * finderWidth M + finderDPBase M n + k) :=
      hfit_dp.of_le (by nlinarith [finderWidth_pos M])
    have hread_dp : s.mem (finderL M n * finderWidth M + finderDPBase M n + k) =
        dpLayer M (finderYWord M n) (finderL M n) k := by
      rw [smem, show finderL M n * finderWidth M + finderDPBase M n + k =
        x.regs rDPBase + finderL M n * finderWidth M + k by rw [hbr.dp_eq]; omega]
      exact hdp (finderL M n) le_rfl k hlt
    have hf_acc0 : Fits w (2 + 6 * finderWidth M) :=
      hfit_dp.of_le (by simpa using finderAcc_add_le_dpEnd M n 0 (Nat.zero_le _))
    have hf_acck : Fits w (2 + 6 * finderWidth M + k) :=
      hfit_dp.of_le (finderAcc_add_le_dpEnd M n k (le_of_lt hlt))
    have hread_acc : s.mem (2 + 6 * finderWidth M + k) = (finderAccept M ⟨k, hlt⟩).toNat := by
      rw [smem]; exact htbl.2 ⟨k, hlt⟩
    have hf_k1 : Fits w (k + 1) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
    refine WP.exists_execWithin ?_
    unfold scanAcceptBody
    wram_exec [hk.symm, sbr.l_eq, slim, sbr.dp_eq, sbr.zero_eq, sbr.one_eq, hf_LK, hf_row, hf_cell,
      hread_dp, hf_acc0, hf_acck, hread_acc, hf0, hf_k1]
    · refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [slim], ?_, by wram_simp [smem]⟩, by wram_simp [hk.symm]⟩
      wram_simp
      have hacc_t : finderAccept M ⟨k, hlt⟩ = true := by
        cases h : finderAccept M ⟨k, hlt⟩ <;> simp_all
      have hdp_pos : 0 < dpLayer M (finderYWord M n) (finderL M n) k := by assumption
      exact (dpScanAccept_succ_of_hit M _ hlt hdp_pos hacc_t).symm
    · refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [slim], ?_, by wram_simp [smem]⟩, by wram_simp [hk.symm]⟩
      wram_simp [sact]
      have hacc_f : finderAccept M ⟨k, hlt⟩ = false := by
        cases h : finderAccept M ⟨k, hlt⟩ <;> simp_all
      exact (dpScanAccept_succ_of_not_acc M _ hlt hacc_f).symm
    · refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
        by wram_simp [slim], ?_, by wram_simp [smem]⟩, by wram_simp [hk.symm]⟩
      wram_simp [sact]
      have hdp_zero : ¬ 0 < dpLayer M (finderYWord M n) (finderL M n) k := by assumption
      exact (dpScanAccept_succ_of_not_pos M _ hlt hdp_zero).symm
  have hx0_s : x0.regs rS = 0 := by simp +decide [x0]
  obtain ⟨y, hloop, ⟨ybr, ylim, yact, ymem⟩, _⟩ :=
    ExecWithin.loop_count (index := rS) (limit := rLim) P (fun _ hs ↦ hs.2.1) hbody
      (by rw [hx0_s]; omega) (by rw [hx0_s]; exact hx0_P)
  rw [hx0_s, Nat.sub_zero] at hloop
  refine ⟨y, (hx0.seq hloop).mono (by omega), ybr, ylim, ?_, ymem⟩
  rw [yact, dpAcceptState_eq, hyw_len]

/-- Helper for forward-loop backtracking: state `cur` after `i` backtrack steps from layer `L`. -/
private def btState (M : CompDFA Bool) (y : List Bool) (startCur : ℕ) : ℕ → ℕ
  | 0 => startCur
  | i + 1 => (dpLayer M y (y.length - i) (btState M y startCur i) - 1) / 3

/-- Reversed emitted bits collected during the first `i` backtrack steps. -/
private def btBits (M : CompDFA Bool) (y : List Bool) (startCur : ℕ) : ℕ → List Bool
  | 0 => []
  | i + 1 =>
      let act := (dpLayer M y (y.length - i) (btState M y startCur i) - 1) % 3
      let prev := btBits M y startCur i
      if act = 0 then prev ++ [false]
      else if act = 1 then prev ++ [true]
      else prev

private theorem btBits_eq_dpBacktrackRev (M : CompDFA Bool) (y : List Bool) (startCur : ℕ) :
    ∀ k ≤ y.length,
      dpBacktrackRev M y y.length startCur =
        btBits M y startCur k ++ dpBacktrackRev M y (y.length - k) (btState M y startCur k) := by
  intro k
  induction k with
  | zero => intro _; simp [btBits, btState]
  | succ i ih =>
    intro hle
    have hprev := ih (by omega)
    have hsub : y.length - i = (y.length - (i + 1)) + 1 := by omega
    rw [hprev]
    conv_lhs => rw [hsub]
    rw [dpBacktrackRev_succ]
    simp only [btBits, btState, ← hsub]
    split_ifs <;> simp [List.append_assoc]

private theorem btState_lt_of_pos (M : CompDFA Bool) (y : List Bool) (startCur : ℕ)
    (hstart_lt : startCur < finderWidth M) (hstart_pos : 0 < dpLayer M y y.length startCur) :
    ∀ k ≤ y.length,
      btState M y startCur k < finderWidth M ∧
      0 < dpLayer M y (y.length - k) (btState M y startCur k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hstart_lt, by simpa [btState] using hstart_pos⟩
  | succ i ih =>
    intro hle
    have ⟨hlt, hpos⟩ := ih (by omega)
    have hsub : y.length - i = (y.length - (i + 1)) + 1 := by omega
    rw [hsub] at hpos
    obtain ⟨prev, act, hprev_pos, _, hcode⟩ := (dpStepLayer_spec M _ _).2 _ hpos
    have hdiv : (dpLayer M y (y.length - i) (btState M y startCur i) - 1) / 3 = prev.val := by
      rw [hsub, dpLayer_succ, hcode]; omega
    simp only [btState, hdiv]
    exact ⟨prev.isLt, hprev_pos⟩

private theorem backtrackRead_exec {w : ℕ} (M : CompDFA Bool) (n i cur : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (s : Data 16)
    (hilt : i < finderL M n) (hcur_lt : cur < finderWidth M)
    (hi : s.regs rIdx = i) (sbr : FinderBaseRegs M n s) (slim : s.regs rLim = finderWidth M)
    (sact : s.regs rAct = cur)
    (sdp : ∀ t ≤ finderL M n, ∀ u < finderWidth M,
      s.mem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) :
    ∃ s0, ExecWithin w backtrackRead s s0 5 ∧
      FinderBaseRegs M n s0 ∧ s0.regs rLim = finderWidth M ∧ s0.regs rIdx = i ∧
      s0.regs rN = s.regs rN ∧ s0.regs rT0 = dpLayer M (finderYWord M n) (finderL M n - i) cur ∧
      s0.mem = s.mem := by
  have hfit_dp := finderFit_dp M n hw
  have hLi_le : finderL M n - i ≤ finderL M n := Nat.sub_le _ _
  have hf_Li : Fits w (finderL M n - i) := hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_LiK : Fits w ((finderL M n - i) * finderWidth M) :=
    hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_row : Fits w ((finderL M n - i) * finderWidth M + finderDPBase M n) :=
    hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hf_cell : Fits w ((finderL M n - i) * finderWidth M + finderDPBase M n + cur) :=
    hfit_dp.of_le (by nlinarith [finderWidth_pos M])
  have hread_code : s.mem ((finderL M n - i) * finderWidth M + finderDPBase M n + cur) =
      dpLayer M (finderYWord M n) (finderL M n - i) cur := by
    rw [show (finderL M n - i) * finderWidth M + finderDPBase M n + cur =
      finderDPBase M n + (finderL M n - i) * finderWidth M + cur by omega]
    exact sdp (finderL M n - i) (by omega) cur hcur_lt
  refine WP.exists_execWithin ?_
  unfold backtrackRead
  wram_exec [hi, sbr.l_eq, slim, sbr.dp_eq, sact, hf_Li, hf_LiK, hf_row, hf_cell, hread_code]
  exact ⟨by repeat first | exact sbr | apply FinderBaseRegs.set_of_ge9 _ (by decide),
    by wram_simp [slim], by wram_simp [hi], by wram_simp, by wram_simp, rfl⟩

private theorem backtrackUnpack_exec {w : ℕ} (M : CompDFA Bool) (n i code : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (s0 : Data 16)
    (hcode_le : code ≤ 3 * finderWidth M)
    (s0br : FinderBaseRegs M n s0) (s0lim : s0.regs rLim = finderWidth M)
    (s0idx : s0.regs rIdx = i) (s0t0 : s0.regs rT0 = code) :
    ∃ s1, ExecWithin w backtrackUnpack s0 s1 4 ∧
      FinderBaseRegs M n s1 ∧ s1.regs rLim = finderWidth M ∧ s1.regs rIdx = i ∧
      s1.regs rN = s0.regs rN ∧ s1.regs rAct = (code - 1) / 3 ∧ s1.regs rT2 = (code - 1) % 3 ∧
      s1.mem = s0.mem := by
  have hfq := finderFit_quad M n hw
  have hc1_le : code - 1 ≤ 3 * finderWidth M := by omega
  have hf_c1 : Fits w (code - 1) := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf3 : Fits w 3 := hfq.of_le (by nlinarith [finderWidth_pos M])
  have hf_div : Fits w ((code - 1) / 3) := hfq.of_le (by
    have : (code - 1) / 3 ≤ code - 1 := Nat.div_le_self _ _; nlinarith [finderWidth_pos M])
  have hf_mod : Fits w ((code - 1) % 3) := hfq.of_le (by
    have : (code - 1) % 3 < 3 := Nat.mod_lt _ (by omega); nlinarith [finderWidth_pos M])
  refine WP.exists_execWithin ?_
  unfold backtrackUnpack
  wram_exec [s0t0, s0br.one_eq, hf_c1, hf3, hf_div, hf_mod]
  exact ⟨by repeat first | exact s0br | apply FinderBaseRegs.set_of_ge9 _ (by decide),
    by wram_simp [s0lim], by wram_simp [s0idx], by wram_simp, by wram_simp, by wram_simp, rfl⟩

private theorem backtrackDecode_exec {w : ℕ} (M : CompDFA Bool) (n i : ℕ)
    (hcomp : IsCompleteNat M.lang) (hw : Fits w (finderFitConst M * (n + 2))) (s : Data 16)
    (hilt : i < finderL M n) (hi : s.regs rIdx = i)
    (sbr : FinderBaseRegs M n s) (slim : s.regs rLim = finderWidth M)
    (sact : s.regs rAct = btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i)
    (snc : s.regs rN = (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length)
    (sdp : ∀ t ≤ finderL M n, ∀ u < finderWidth M,
      s.mem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) :
    let code := dpLayer M (finderYWord M n) (finderL M n - i)
      (btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i)
    ∃ s1, ExecWithin w backtrackDecode s s1 9 ∧
      FinderBaseRegs M n s1 ∧ s1.regs rLim = finderWidth M ∧ s1.regs rIdx = i ∧
      s1.regs rN = (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length ∧
      s1.regs rAct = (code - 1) / 3 ∧ s1.regs rT2 = (code - 1) % 3 ∧ s1.mem = s.mem := by
  have hyw_len := finderYWord_length M n
  have ⟨hstart_lt, hstart_pos, _⟩ := dpAcceptState_spec M hcomp n
  have ⟨hbt_lt, _⟩ := btState_lt_of_pos M (finderYWord M n) (dpAcceptState M (finderYWord M n))
    hstart_lt hstart_pos i (by omega)
  set cur := btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i
  set code := dpLayer M (finderYWord M n) (finderL M n - i) cur
  have hcode_le : code ≤ 3 * finderWidth M :=
    dpLayer_bound M (finderYWord M n) (finderL M n - i) cur
  obtain ⟨s0, hs0, s0br, s0lim, s0idx, s0n, s0t0, s0mem⟩ :=
    backtrackRead_exec M n i cur hw s hilt hbt_lt hi sbr slim sact sdp
  obtain ⟨s1, hs1, s1br, s1lim, s1idx, s1n, s1act, s1t2, s1mem⟩ :=
    backtrackUnpack_exec M n i code hw s0 hcode_le s0br s0lim s0idx s0t0
  exact ⟨s1, hs0.seq hs1, s1br, s1lim, s1idx, s1n.trans (s0n.trans snc), s1act, s1t2,
    s1mem.trans s0mem⟩

private theorem backtrackEmit_exec {w : ℕ} (M : CompDFA Bool) (n i : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (s1 : Data 16)
    (hilt : i < finderL M n) (s1br : FinderBaseRegs M n s1) (s1lim : s1.regs rLim = finderWidth M)
    (s1idx : s1.regs rIdx = i)
    (s1n : s1.regs rN = (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length)
    (snle : (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length ≤ i)
    (s1act : s1.regs rAct =
      (dpLayer M (finderYWord M n) (finderL M n - i)
        (btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i) - 1) / 3)
    (s1t2 : s1.regs rT2 =
      (dpLayer M (finderYWord M n) (finderL M n - i)
        (btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i) - 1) % 3)
    (srev : ∀ j
      (hj : j < (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length),
      s1.mem (finderRevBase M n + j) =
        ((btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i)[j]'hj).toNat)
    (sdp : ∀ t ≤ finderL M n, ∀ u < finderWidth M,
      s1.mem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) :
    ∃ z, ExecWithin w backtrackEmit s1 z 9 ∧
      FinderBaseRegs M n z ∧ z.regs rLim = finderWidth M ∧
      z.regs rAct = btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1) ∧
      z.regs rN =
        (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1)).length ∧
      (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1)).length ≤ i + 1 ∧
      (∀ j (hj : j < (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n))
        (i + 1)).length), z.mem (finderRevBase M n + j) =
        ((btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1))[j]'hj).toNat) ∧
      (∀ t ≤ finderL M n, ∀ u < finderWidth M,
        z.mem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) ∧
      z.regs rIdx = i + 1 := by
  have hyw_len := finderYWord_length M n
  set code := dpLayer M (finderYWord M n) (finderL M n - i)
    (btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i) with hcode_def
  have hfit_rev := finderFit_rev M n hw
  have hf0 : Fits w 0 := hfit_rev.of_le (by omega)
  have hf2 : Fits w 2 := (finderFit_quad M n hw).of_le (by nlinarith [finderWidth_pos M])
  have hf_rev : Fits w (finderRevBase M n +
      (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length) :=
    hfit_rev.of_le (by omega)
  have hf_n1 :
      Fits w ((btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length + 1) :=
    hfit_rev.of_le (by omega)
  have hf_i1 : Fits w (i + 1) := hfit_rev.of_le (by omega)
  have hact_bt : btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1) =
      (code - 1) / 3 := by simp only [btState, hyw_len, hcode_def]
  refine WP.exists_execWithin ?_
  unfold backtrackEmit
  wram_exec [s1t2, s1br.rev_eq, s1n, s1br.one_eq, s1idx, hf2, hf_rev, hf_n1, hf0, hf_i1]
  · have hbit_eq : btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1) =
        btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i ++
          [decide ((code - 1) % 3 = 1)] := by
      simp only [btBits, hyw_len, ← hcode_def]
      have hlt2 : (code - 1) % 3 = 0 ∨ (code - 1) % 3 = 1 := by omega
      rcases hlt2 with h0 | h0 <;> simp [h0]
    refine ⟨by repeat first | exact s1br | apply FinderBaseRegs.write_pres |
        apply FinderBaseRegs.set_rN | apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [s1lim], by wram_simp [s1act, hact_bt],
      by wram_simp; rw [hbit_eq, List.length_append, List.length_singleton],
      by rw [hbit_eq]; simp; omega, ?_, ?_, by wram_simp⟩
    · intro j hj
      rw [hbit_eq] at hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hje : j = (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length
      · subst hje
        simp only [Data.set_mem, Data.write_mem, Function.update_self]
        simp only [hbit_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        have hlt2 : (code - 1) % 3 = 0 ∨ (code - 1) % 3 = 1 := by omega
        rcases hlt2 with h0 | h0 <;> simp [h0]
      · have hjlt :
            j < (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length := by
          omega
        simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (show finderRevBase M n + j ≠ finderRevBase M n +
            (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length by omega)]
        simp only [hbit_eq, List.getElem_append_left hjlt]
        exact srev j hjlt
    · intro t ht u hu
      have hne : finderDPBase M n + t * finderWidth M + u ≠
          finderRevBase M n +
            (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length := by
        have := finderDP_add_lt_revBase M n t u ht hu; omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact sdp t ht u hu
  · have hbit_eq : btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (i + 1) =
        btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i := by
      simp only [btBits, hyw_len, ← hcode_def]
      have h2 : (code - 1) % 3 = 2 := by have := Nat.mod_lt (code - 1) (by omega : 0 < 3); omega
      simp [h2]
    refine ⟨by repeat first | exact s1br | apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [s1lim], by wram_simp [s1act, hact_bt],
      by wram_simp [hbit_eq, s1n], by rw [hbit_eq]; omega,
      fun j hj ↦ by simp only [Data.set_mem]; simp only [hbit_eq] at hj ⊢; exact srev j hj,
      fun t ht u hu ↦ by simp only [Data.set_mem]; exact sdp t ht u hu, by wram_simp⟩

private theorem backtrackCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hcomp : IsCompleteNat M.lang) (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16)
    (hbr : FinderBaseRegs M n x) (hlim : x.regs rLim = finderWidth M)
    (hact : x.regs rAct = dpAcceptState M (finderYWord M n))
    (hdp : ∀ t ≤ finderL M n, ∀ u < finderWidth M,
      x.mem (x.regs rDPBase + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u) :
    let rev := dpBacktrackRev M (finderYWord M n) (finderYWord M n).length
      (dpAcceptState M (finderYWord M n))
    ∃ y, ExecWithin w backtrackCode x y (22 * (finderYWord M n).length + 6) ∧
      FinderBaseRegs M n y ∧ y.regs rN = rev.length ∧ rev.length ≤ (finderYWord M n).length ∧
      (∀ j (hj : j < rev.length), y.mem (y.regs rRevBase + j) = (rev[j]'hj).toNat) := by
  have hyw_len := finderYWord_length M n
  have hf0 : Fits w 0 := (finderFit_quad M n hw).of_le (by omega)
  let x0 := (x.set rN 0).set rIdx 0
  have hx0 : ExecWithin w (ram[ rN ← #0; rIdx ← #0 ] : Code .standard 16) x x0 2 := by
    wram_exec [hf0]
  let P (i : ℕ) (s : Data 16) : Prop :=
    FinderBaseRegs M n s ∧ s.regs rLim = finderWidth M ∧
    s.regs rAct = btState M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i ∧
    s.regs rN = (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length ∧
    (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length ≤ i ∧
    (∀ j (hj : j < (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i).length),
      s.mem (finderRevBase M n + j) =
        ((btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) i)[j]'hj).toNat) ∧
    (∀ t ≤ finderL M n, ∀ u < finderWidth M,
      s.mem (finderDPBase M n + t * finderWidth M + u) = dpLayer M (finderYWord M n) t u)
  have hx0_P : P 0 x0 := ⟨(hbr.set_rN 0).set_of_ge9 (by decide) 0,
    by simp +decide [x0, hlim], by simp +decide [x0, hact, btState],
    by simp +decide [x0, btBits], by simp [btBits], fun j hj ↦ by simp [btBits] at hj,
    fun t ht u hu ↦ by have h1 := hdp t ht u hu; rwa [hbr.dp_eq] at h1⟩
  have hbody : ∀ s, P (s.regs rIdx) s → s.regs rIdx < finderL M n →
      ∃ z, ExecWithin w backtrackBody s z 20 ∧ P (s.regs rIdx + 1) z ∧
        z.regs rIdx = s.regs rIdx + 1 := by
    intro s ⟨sbr, slim, sact, snc, snle, srev, sdp⟩ hilt
    obtain ⟨s1, hs1, s1br, s1lim, s1idx, s1n, s1act, s1t2, s1mem⟩ :=
      backtrackDecode_exec M n (s.regs rIdx) hcomp hw s hilt rfl sbr slim sact snc sdp
    obtain ⟨z, hz, zbr, zlim, zact, znc, znle, zrev, zdp, zidx⟩ :=
      backtrackEmit_exec M n (s.regs rIdx) hw s1 hilt s1br s1lim s1idx s1n snle s1act s1t2
        (s1mem ▸ srev) (s1mem ▸ sdp)
    exact ⟨z, (hs1.seq hz).mono (by omega), ⟨zbr, zlim, zact, znc, znle, zrev, zdp⟩, zidx⟩
  have hx0_idx : x0.regs rIdx = 0 := by simp +decide [x0]
  obtain ⟨y, hloop, ⟨ybr, _, _, ync, ynle, yrev, _⟩, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rL) P (fun _ hs ↦ hs.1.l_eq) hbody
      (by rw [hx0_idx]; omega) (by rw [hx0_idx]; exact hx0_P)
  rw [hx0_idx, Nat.sub_zero] at hloop
  have hrev_eq : dpBacktrackRev M (finderYWord M n) (finderYWord M n).length
      (dpAcceptState M (finderYWord M n)) =
      btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)) (finderL M n) := by
    have h := btBits_eq_dpBacktrackRev M (finderYWord M n) (dpAcceptState M (finderYWord M n))
      (finderYWord M n).length le_rfl
    rw [Nat.sub_self, dpBacktrackRev_zero, List.append_nil] at h
    exact h.trans (congrArg (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n)))
      hyw_len)
  refine ⟨y, (hx0.seq hloop).mono (by rw [hyw_len]; omega), ybr,
    by rw [hrev_eq]; exact ync, by rw [hrev_eq, hyw_len]; exact ynle, ?_⟩
  intro j hj
  rw [ybr.rev_eq]
  have hj' : j < (btBits M (finderYWord M n) (dpAcceptState M (finderYWord M n))
      (finderL M n)).length := by rwa [← hrev_eq]
  simp only [hrev_eq]
  exact yrev j hj'

private theorem reverseOutCode_exec {w : ℕ} (M : CompDFA Bool) (n : ℕ)
    (hw : Fits w (finderFitConst M * (n + 2))) (x : Data 16) (rev : List Bool)
    (hbr : FinderBaseRegs M n x) (hnc : x.regs rN = rev.length)
    (hlen : rev.length ≤ finderL M n)
    (hrev : ∀ j (hj : j < rev.length), x.mem (x.regs rRevBase + j) = (rev[j]'hj).toNat) :
    ∃ y, ExecWithin w reverseOutCode x y (10 * rev.length + 4) ∧
      y.regs finderOutReg = x.regs finderOutReg ∧
      outputList y.mem (y.regs finderOutReg) = rev.reverse.map Bool.toNat ∧
      Fits w (y.regs finderOutReg + rev.reverse.length) := by
  have hfit_end := finderFit_out M n hw
  have hf0 : Fits w 0 := hfit_end.of_le (by omega)
  let x0 := (x.write (finderOutBase M n) rev.length).set rIdx 0
  have hx0 : ExecWithin w (ram[ *finderOutReg ← rN; rIdx ← #0 ] : Code .standard 16) x x0 2 := by
    wram_exec [hbr.out_eq, hnc, hf0]
  let P (i : ℕ) (s : Data 16) : Prop :=
    FinderBaseRegs M n s ∧ s.regs rN = rev.length ∧ s.mem (finderOutBase M n) = rev.length ∧
    (∀ j (hj : j < rev.length), s.mem (finderRevBase M n + j) = (rev[j]'hj).toNat) ∧
    (∀ j < i, s.mem (finderOutBase M n + 1 + j) = (rev.reverse.getD j false).toNat)
  have hx0_P : P 0 x0 := by
    refine ⟨(hbr.write_pres _ _).set_of_ge9 (by decide) 0,
      by simp +decide [x0, hnc], by simp [x0, Data.set_mem, Data.write_mem, Function.update_self],
      fun j hj ↦ by
        simp only [x0, Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (ne_of_lt (finderRev_add_lt_outBase M n j (by omega)))]
        have h1 := hrev j hj; rwa [hbr.rev_eq] at h1,
      fun j hj ↦ by omega⟩
  have hbody : ∀ s, P (s.regs rIdx) s → s.regs rIdx < rev.length →
      ∃ z, ExecWithin w reverseOutBody s z 8 ∧ P (s.regs rIdx + 1) z ∧
        z.regs rIdx = s.regs rIdx + 1 := by
    intro s ⟨sbr, snc, shdr, srev, sout⟩ hilt
    set i := s.regs rIdx with hi
    have hidx_rev : rev.length - 1 - i < rev.length := by omega
    have hf_n1 : Fits w (rev.length - 1) := hfit_end.of_le (by omega)
    have hf_j : Fits w (rev.length - 1 - i) := hfit_end.of_le (by omega)
    have hf_src : Fits w (finderRevBase M n + (rev.length - 1 - i)) :=
      hfit_end.of_le (finderRev_add_le_outEnd M n (rev.length - 1 - i) (by omega))
    have hread : s.mem (finderRevBase M n + (rev.length - 1 - i)) =
        (rev[rev.length - 1 - i]'hidx_rev).toNat := srev _ hidx_rev
    have hf_o1 : Fits w (finderOutBase M n + 1) := hfit_end.of_le (by omega)
    have hf_dst : Fits w (finderOutBase M n + 1 + i) := hfit_end.of_le (by omega)
    have hf_i1 : Fits w (i + 1) := hfit_end.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold reverseOutBody
    wram_exec [hi.symm, snc, sbr.one_eq, sbr.rev_eq, sbr.out_eq, hf_n1, hf_j, hf_src, hread,
      hf_o1, hf_dst, hf_i1]
    refine ⟨⟨by repeat first | exact sbr | apply FinderBaseRegs.write_pres |
        apply FinderBaseRegs.set_of_ge9 _ (by decide),
      by wram_simp [snc],
      by simp only [Data.set_mem, Data.write_mem,
           Function.update_of_ne (show finderOutBase M n ≠ finderOutBase M n + 1 + i by omega),
           shdr],
      ?_, ?_⟩, by wram_simp [hi.symm]⟩
    · intro j hj
      have hne : finderRevBase M n + j ≠ finderOutBase M n + 1 + i := by
        have := finderRev_add_lt_outBase M n j (by omega); omega
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact srev j hj
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [Data.set_mem, Data.write_mem, Function.update_self]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hilt), List.getElem_reverse]
        rfl
      · simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (show finderOutBase M n + 1 + j ≠ finderOutBase M n + 1 + i by
            omega)]
        exact sout j (by omega)
  have hx0_idx : x0.regs rIdx = 0 := by simp +decide [x0]
  obtain ⟨y, hloop, ⟨ybr, _, yhdr, _, yout⟩, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rN) P (fun _ hs ↦ hs.2.1) hbody
      (by rw [hx0_idx]; omega) (by rw [hx0_idx]; exact hx0_P)
  rw [hx0_idx, Nat.sub_zero] at hloop
  refine ⟨y, (hx0.seq hloop).mono (by omega), ybr.out_eq.trans hbr.out_eq.symm, ?_, ?_⟩
  · rw [ybr.out_eq, outputList_eq_iff]
    refine ⟨by simp [yhdr], fun i ↦ ?_⟩
    have hi : i.val < rev.length := by simpa using i.isLt
    change y.mem (finderOutBase M n + 1 + i.val) = (rev.reverse.map Bool.toNat)[i.val]
    rw [yout i.val hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hi), Option.getD_some,
      List.getElem_map]
  · rw [ybr.out_eq, List.length_reverse]
    exact hfit_end.of_le (by omega)

/-! ## Theorem 4 and Remark 5 (`main.tex:325-341`) -/

/-- Exact `O(Nat.log 2 n + 1)` Word RAM runtime and correctness certificate for `finderProgram M`
on any complete `CompDFA Bool` `M`. -/
theorem finderProgram_computesListInTime (M : CompDFA Bool) (hcomp : IsCompleteNat M.lang) :
    (finderProgram M).ComputesListInTime
      (fun _ n ↦ [n])
      (fun n _ ↦ finderTimeConst M * (Nat.log 2 n + 1))
      (fun n w ↦ Fits w (finderFitConst M * (n + 2)))
      (fun n ↦ (dpFindRep M n).map Bool.toNat) := by
  have hcode : (finderCode M).program finderOutReg = finderProgram M := rfl
  rw [← hcode]
  apply Program.ComputesListInTime.mono
    (Code.computesListInTime_program (finderCode M) finderOutReg
      (encode := fun _ n ↦ [n])
      (time := fun n _ ↦ finderTimeConst M * (Nat.log 2 n + 1) - 1)
      (allowed := fun n w ↦ Fits w (finderFitConst M * (n + 2)))
      (f := fun n ↦ (dpFindRep M n).map Bool.toNat) ?_)
  · intro n _
    have h1 : 1 ≤ (finderWidth M + 6) * (M.numStates + 4) := by nlinarith [finderWidth_pos M]
    have hpos : 1 ≤ finderTimeConst M * (Nat.log 2 n + 1) := by
      calc 1 ≤ 400 * ((finderWidth M + 6) * (M.numStates + 4)) := by nlinarith
        _ ≤ 400 * ((finderWidth M + 6) * (M.numStates + 4)) * (Nat.log 2 n + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = finderTimeConst M * (Nat.log 2 n + 1) := by unfold finderTimeConst; ring
    omega
  · intro _ _ h; exact h
  · intro n w hw _
    obtain ⟨y0, h0, y0z, y0o, y0n, y0tbl, y0zero⟩ := initTablesCode_exec M n hw
    obtain ⟨y1, h1, y1z, y1o, y1n, y1m, y1tbl, y1fib, y1zero⟩ :=
      fibGenCode_exec M n hw y0 y0z y0o y0n y0tbl y0zero
    obtain ⟨y2, h2, y2br, y2tbl, y2y, y2zero⟩ :=
      greedyCode_exec M n hw y1 y1z y1o y1n y1m y1tbl y1fib y1zero
    obtain ⟨y3, h3, y3br, y3lim, y3tbl, y3dp, _⟩ :=
      dpRunCode_exec M n hw y2 y2br y2tbl y2y y2zero
    have hyw_len := finderYWord_length M n
    obtain ⟨y4, h4, y4br, y4lim, y4act, y4mem⟩ :=
      scanAcceptCode_exec M n hw y3 y3br y3lim y3tbl (by
        intro t ht u hu; exact y3dp t (by rw [hyw_len]; exact ht) u hu)
    obtain ⟨y5, h5, y5br, y5nc, y5len, y5rev⟩ :=
      backtrackCode_exec M n hcomp hw y4 y4br y4lim y4act (by
        intro t ht u hu
        rw [y4mem, y4br.dp_eq, ← y3br.dp_eq]
        exact y3dp t (by rw [hyw_len]; exact ht) u hu)
    obtain ⟨y6, h6, _, y6out, y6fit⟩ :=
      reverseOutCode_exec M n hw y5 _ y5br y5nc (by rw [← hyw_len]; exact y5len) y5rev
    refine ⟨y6, ?_, by rw [dpFindRep_eq]; exact y6out,
      by rw [List.length_map, dpFindRep_eq]; exact y6fit⟩
    have htot := h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))))
    apply htot.mono
    have hm_log : fibLen n ≤ 2 * Nat.log 2 n + 2 := fibLen_le_two_log_add_two n
    have hq : M.numStates + fibLen n + 4 ≤ 2 * (M.numStates + 4) * (Nat.log 2 n + 1) := by
      nlinarith
    have htime_quad : 200 * (finderWidth M + 6) * (M.numStates + fibLen n + 4) ≤
        finderTimeConst M * (Nat.log 2 n + 1) := by
      calc 200 * (finderWidth M + 6) * (M.numStates + fibLen n + 4)
        _ ≤ 200 * (finderWidth M + 6) * (2 * (M.numStates + 4) * (Nat.log 2 n + 1)) :=
            Nat.mul_le_mul_left _ hq
        _ = finderTimeConst M * (Nat.log 2 n + 1) := by unfold finderTimeConst; ring
    have hL_eq : finderL M n = M.numStates + fibLen n := rfl
    rw [hyw_len] at h3 h5 y5len ⊢
    have hsum_le :
        21 * finderWidth M + 4 + (9 * fibLen n + 6 + (17 * fibLen n + 13 +
          (finderL M n * (finderWidth M * 80 + 12) + 8 +
            (20 * finderWidth M + 4 + (22 * finderL M n + 6 +
              (10 * (dpBacktrackRev M (finderYWord M n) (finderL M n)
                (dpAcceptState M (finderYWord M n))).length + 4)))))) + 1 ≤
        200 * (finderWidth M + 6) * (M.numStates + fibLen n + 4) := by
      nlinarith [finderWidth_pos M, hL_eq]
    omega

/-- **Theorem 4 & Remark 5** (`main.tex:325-341`): if `L : Language Bool` is a regular language
that is complete (`IsCompleteNat L`), then there exist constants `c, C : ℕ`, a fixed Word RAM
program `p : Cslib.WordRAM.Program .standard 16`, and a representation selector
`rep : ℕ → List Bool` such that:
1. For every `n : ℕ`, `rep n ∈ L` and `fibVal (rep n) = n`;
2. `p` computes `(rep n).map Bool.toNat` from `[n]` in at most `c * (Nat.log 2 n + 1)` Word RAM
   instructions whenever words fit `C * (n + 2)`. -/
theorem exists_wordRAM_log_time_finder (L : Language Bool) (hreg : L.IsRegular)
    (hcomp : IsCompleteNat L) :
    ∃ (c C : ℕ) (p : Program .standard 16) (rep : ℕ → List Bool),
      (∀ n : ℕ, rep n ∈ L ∧ fibVal (rep n) = n) ∧
      p.ComputesListInTime
        (fun _ n ↦ [n])
        (fun n _ ↦ c * (Nat.log 2 n + 1))
        (fun n w ↦ Fits w (C * (n + 2)))
        (fun n ↦ (rep n).map Bool.toNat) := by
  obtain ⟨σ, hfin, D, hacc⟩ := hreg
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let M := CompDFA.ofEquiv e D
  have hlang : M.lang = L := by rw [CompDFA.lang_ofEquiv, hacc]
  have hcompM : IsCompleteNat M.lang := hlang.symm ▸ hcomp
  refine ⟨finderTimeConst M, finderFitConst M, finderProgram M, dpFindRep M, ?_,
    finderProgram_computesListInTime M hcompM⟩
  intro n
  have ⟨hmem, hfv⟩ := dpFindRep_spec M hcompM n
  exact ⟨hlang ▸ hmem, hfv⟩

end Papers.arxiv_2309_02765
