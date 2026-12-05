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
public import Papers.arxiv_2304_05270.LCSBRMonge
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 4 Two-Pointer Row Evaluator and Block Header Initializer (`O(B)`)

Provides the `B`-factor characterization `lcsBRLength_eq_sup_block_factors`, the `O(B)` two-pointer
objective evaluator `brTwoPtrEvalCode`, and the `O(1)` block-workspace header initializer
`brBlockInitHdrCode` used by `LCSBRBlock` and `LCSBR` for Theorem 5 (`thm:lcs_b`,
`main.tex:516-529`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `brTwoPtrEvalCode`: `O(B)` two-pointer evaluator updating `brAns` across all `q ∈ [0, Q]`.
* `brBlockInitHdrCode`: `O(1)` header initializer populating `BrBlockHdr` slots `0..13, 19`.

## Main results

* `lcsBRLength_eq_sup_block_factors`: exact characterization of `lcsBRLength vBlk wBlk B` over
  full `B`-factors when `B ≤ |vBlk|, |wBlk|`.
* `exec_brTwoPtrEval`: exact `O(B)` certificate for `brTwoPtrEvalCode`.
* `exec_brBlockInitHdr`: exact `O(1)` certificate for `brBlockInitHdrCode`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM
open Cslib.Algorithms.Lean.EditDistance

/-! ## Pure Mathematical Helpers -/

/-- Register preservation helper for scratch writes (`a < 18`) and caller registers (`r ≥ 18`). -/
private theorem blk_set_hi {d : Data 30} {a r : Fin 30} {v : ℕ}
    (hr : 18 ≤ r.1) (ha : a.1 < 18) : (d.set a v).regs r = d.regs r :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Memory writes preserve all register values. -/
private theorem blk_write_regs (d : Data 30) (a v : ℕ) : (d.write a v).regs = d.regs := rfl

/-- `seaweedDeficit` is bounded above by the right endpoint `j₂`. -/
private theorem seaweedDeficit_le_right (a b : List ℕ) (r j₁ j₂ : ℕ) :
    seaweedDeficit a b r j₁ j₂ ≤ j₂ :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- `blockF` is always bounded above by `2 * wBlk.length` whenever `q + B ≤ wBlk.length`. -/
private theorem blockF_le_two_K {vTop vBot wBlk : List ℕ} {p q k : ℕ}
    (hqK : q + vTop.length ≤ wBlk.length) :
    blockF vTop vBot wBlk p q k ≤ 2 * wBlk.length := by
  simp only [blockF_eq]
  have h1 := seaweedDeficit_le_right vTop.reverse wBlk.reverse (vTop.length - p)
    (wBlk.length - k) (wBlk.length - q)
  have h2 := seaweedDeficit_le_right vBot wBlk p k (q + vTop.length)
  omega

/-- Every `B`-factor `(u.drop pos).take B` is a sublist of
`(u.drop (min pos (u.length - B))).take B` whenever `B ≤ u.length`. -/
private theorem factor_sublist_clamped {α : Type*} (u : List α) {B pos : ℕ} (hB : B ≤ u.length) :
    List.Sublist ((u.drop pos).take B) ((u.drop (min pos (u.length - B))).take B) := by
  by_cases hle : pos ≤ u.length - B
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega)]
    have h1 : (u.drop pos).take B = u.drop pos := List.take_of_length_le (by simp; omega)
    have h2 : (u.drop (u.length - B)).take B = u.drop (u.length - B) :=
      List.take_of_length_le (by simp; omega)
    rw [h1, h2]
    have hdrop : u.drop pos = (u.drop (u.length - B)).drop (pos - (u.length - B)) := by
      rw [List.drop_drop, show u.length - B + (pos - (u.length - B)) = pos by omega]
    rw [hdrop]
    exact List.drop_sublist _ _

/-- When `B ≤ vBlk.length` and `B ≤ wBlk.length`, `lcsBRLength vBlk wBlk B` equals the supremum
over all full `B`-factor starting positions `p ≤ vBlk.length - B` and `q ≤ wBlk.length - B`. -/
public theorem lcsBRLength_eq_sup_block_factors {vBlk wBlk : List ℕ} {B : ℕ}
    (hV : B ≤ vBlk.length) (hW : B ≤ wBlk.length) :
    lcsBRLength vBlk wBlk B =
      (Finset.range (vBlk.length - B + 1)).sup fun p ↦
        (Finset.range (wBlk.length - B + 1)).sup fun q ↦
          lcsLength ((vBlk.drop p).take B) ((wBlk.drop q).take B) := by
  apply le_antisymm
  · obtain ⟨⟨p0, _, q0, _, hEq⟩, _⟩ := (lcsBRLength_eq_iff vBlk wBlk B _).mp rfl
    rw [← hEq]
    set p := min p0 (vBlk.length - B)
    set q := min q0 (wBlk.length - B)
    have hle : lcsLength ((vBlk.drop p0).take B) ((wBlk.drop q0).take B) ≤
        lcsLength ((vBlk.drop p).take B) ((wBlk.drop q).take B) := by
      obtain ⟨s, hs1, hs2, hl⟩ :=
        (isGreatest_lcsLength ((vBlk.drop p0).take B) ((wBlk.drop q0).take B)).1
      exact hl ▸ length_le_lcsLength
        (hs1.trans (factor_sublist_clamped vBlk hV))
        (hs2.trans (factor_sublist_clamped wBlk hW))
    have hpMem : p ∈ Finset.range (vBlk.length - B + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
    have hqMem : q ∈ Finset.range (wBlk.length - B + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
    exact hle.trans ((Finset.le_sup hqMem).trans (Finset.le_sup (f := fun p ↦
      (Finset.range (wBlk.length - B + 1)).sup fun q ↦
        lcsLength ((vBlk.drop p).take B) ((wBlk.drop q).take B)) hpMem))
  · refine Finset.sup_le fun p _ ↦ Finset.sup_le fun q _ ↦ ?_
    exact ((lcsBRLength_eq_iff vBlk wBlk B _).mp rfl).2 p q

/-! ## Subroutine 1: `brTwoPtrEvalCode` (`O(B)` per Row) -/

/-- Updates `brAns ← max brAns (brT2 - brG)` (`B - curF`). -/
private def brTwoPtrUpdateAnsCode : Code .standard 30 :=
  .seq (ram[ brT5 ← brT2 - brG ])
    (.branch (.lt brAns brT5) (ram[ brAns ← brT5 ]) (ram[ brT6 ← brZero ]))

/-- Execution certificate for `brTwoPtrUpdateAnsCode`. -/
private theorem exec_brTwoPtrUpdateAns {B curF ans width : ℕ} {x : Data 30}
    (hC : BrConstEnv x) (hT2 : x.regs brT2 = B) (hG : x.regs brG = curF)
    (hAns : x.regs brAns = ans) (hFB : Fits width B) :
    ∃ y, ExecWithin width brTwoPtrUpdateAnsCode x y 4 ∧
      y.regs brAns = max ans (B - curF) ∧ y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, r ≠ brT5 → r ≠ brT6 → r ≠ brAns → y.regs r = x.regs r) := by
  have hFsub : Fits width (B - curF) := hFB.of_le (Nat.sub_le B curF)
  let s1 : Data 30 := x.set brT5 (B - curF)
  have hs1 : ExecWithin (B := .standard) width (ram[ brT5 ← brT2 - brG ]) x s1 1 := by
    wram_exec [hT2, hG]
  by_cases hlt : ans < B - curF
  · have hc : (Cond.lt brAns brT5).Holds s1 := by
      rw [Cond.holds_lt, show s1.regs brAns = ans from hAns, show s1.regs brT5 = B - curF from rfl]
      exact hlt
    let y : Data 30 := s1.set brAns (B - curF)
    have hst : ExecWithin (B := .standard) width (ram[ brAns ← brT5 ]) s1 y 1 := by
      wram_exec [show s1.regs brT5 = B - curF from rfl]
    refine ⟨y, (hs1.seq (ExecWithin.branch_pos hc hst)).mono (by omega),
      by simp [y, max_eq_right (Nat.le_of_lt hlt)], rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
      fun r h5 _ hA ↦ by simp only [y, s1, Data.set, Function.update_of_ne hA,
        Function.update_of_ne h5]⟩
  · have hc : ¬(Cond.lt brAns brT5).Holds s1 := by
      rw [Cond.holds_lt, show s1.regs brAns = ans from hAns, show s1.regs brT5 = B - curF from rfl]
      exact hlt
    let y : Data 30 := s1.set brT6 0
    have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) s1 y 1 := by
      wram_exec [show s1.regs brZero = 0 from hC.hzero]
    refine ⟨y, (hs1.seq (ExecWithin.branch_neg hc hst)).mono (by omega),
      by simp [y, s1, hAns, max_eq_left (Nat.le_of_not_lt hlt)], rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
      fun r h5 h6 _ ↦ by simp only [y, s1, Data.set, Function.update_of_ne h6,
        Function.update_of_ne h5]⟩

/-- Advances `q → q + 1` at fixed `k = brE` using `blockF_step_q`, loading `opt[q + 1]` into
`brT4`. -/
private def brTwoPtrQStepCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← brF + brT2; brT4 ← brB + brT4; brT4 ← *brT4;
      brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brE ])
    (.seq (.branch (.lt brT4 brT5) (ram[ brT6 ← brZero ]) (ram[ brG ← brG + brOne ]))
      (.seq (ram[
          brT4 ← brT3 - brOne; brT4 ← brT4 - brF; brT4 ← brA + brT4; brT4 ← *brT4;
          brT5 ← brT3 - brE; brT5 ← brT2 + brT5 ])
        (.seq (.branch (.lt brT4 brT5) (ram[ brT6 ← brZero ]) (ram[ brG ← brG - brOne ]))
          (ram[ brF ← brF + brOne; brT4 ← brT0 + brF; brT4 ← *brT4 ]))))

/-- Execution certificate for `brTwoPtrQStepCode`. -/
private theorem exec_brTwoPtrQStep {hdrBase vBotBase wBlkBase curTop1Base p q k nextK width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hKB : wBlk.length ≤ 2 * vTop.length)
    (hqlt : q < wBlk.length - vTop.length) (hkK : k ≤ wBlk.length) (hnext : nextK ≤ wBlk.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hA : x.regs brA = curTop1Base) (hB : x.regs brB = brTop2Base hdrBase vTop.length)
    (hE : x.regs brE = k) (hF : x.regs brF = q)
    (hG : x.regs brG = blockF vTop vBot wBlk p q k)
    (hT0 : x.regs brT0 = brOptBase hdrBase vTop.length)
    (hT2 : x.regs brT2 = vTop.length) (hT3 : x.regs brT3 = wBlk.length)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hTop1 : ∀ j < wBlk.length,
      x.mem (curTop1Base + j) = seaweedTop vTop.reverse wBlk.reverse (vTop.length - p) j)
    (hTop2 : ∀ j < wBlk.length,
      x.mem (brTop2Base hdrBase vTop.length + j) = seaweedTop vBot wBlk p j)
    (hNextOpt : x.mem (brOptBase hdrBase vTop.length + (q + 1)) = nextK)
    (hTop1Bound : curTop1Base + wBlk.length ≤ hdrBase + brBlockWorkSize vTop.length)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    ∃ y, ExecWithin width brTwoPtrQStepCode x y 21 ∧
      y.regs brF = q + 1 ∧ y.regs brG = blockF vTop vBot wBlk p (q + 1) k ∧
      y.regs brT4 = nextK ∧ y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, r ≠ brF → r ≠ brG → r ≠ brT4 → r ≠ brT5 → r ≠ brT6 → y.regs r = x.regs r) := by
  set B := vTop.length; set P := vBot.length; set K := wBlk.length
  set t2 := seaweedTop vBot wBlk p (q + B)
  set t1 := seaweedTop vTop.reverse wBlk.reverse (B - p) (K - 1 - q)
  have ht2_lt : t2 < P + K := by
    have := ((seaweedTop_props vBot wBlk p hpBot).1 (q + B) (by omega)).2; omega
  have ht1_lt : t1 < B + K := by
    have := ((seaweedTop_props vTop.reverse wBlk.reverse (B - p)
      (by rw [List.length_reverse]; omega)).1 (K - 1 - q) (by rw [List.length_reverse]; omega)).2
    simp only [List.length_reverse] at this; omega
  have hstep := blockF_step_q (vTop := vTop) (vBot := vBot) (wBlk := wBlk) (p := p) (q := q)
    (k := k) (by omega)
  have hcur_le : blockF vTop vBot wBlk p q k ≤ 2 * K := blockF_le_two_K (by omega)
  have hF_qB : Fits width (q + B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_a2 : Fits width (brTop2Base hdrBase B + (q + B)) :=
    hFit.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
  have hF_t2 : Fits width t2 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh1 : Fits width (hdrBase + 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFPk : Fits width (P + k) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s1 : Data 30 := ((((((x.set brT4 (q + B)).set brT4 (brTop2Base hdrBase B + (q + B))).set
    brT4 t2).set brT5 (hdrBase + 1)).set brT5 P).set brT5 (P + k))
  have hs1 : ExecWithin (B := .standard) width (ram[
      brT4 ← brF + brT2; brT4 ← brB + brT4; brT4 ← *brT4;
      brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brE ]) x s1 6 := by
    have hm2 : x.mem (brTop2Base hdrBase B + (q + B)) = t2 := hTop2 (q + B) (by omega)
    have hP1 : x.mem (hdrBase + 1) = P := hHdr.h1
    wram_exec [hF, hT2, hB, hm2, hW, hC.hone, hP1, hE]
  set b2 := if P + k ≤ t2 then 1 else 0
  have hF_Gb2 : Fits width (blockF vTop vBot wBlk p q k + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width
      (.branch (.lt brT4 brT5) (ram[ brT6 ← brZero ]) (ram[ brG ← brG + brOne ])) s1 s2 3 ∧
      s2.regs brG = blockF vTop vBot wBlk p q k + b2 ∧ s2.mem = x.mem ∧ BrConstEnv s2 ∧
      (∀ r : Fin 30, r ≠ brG → r ≠ brT4 → r ≠ brT5 → r ≠ brT6 → s2.regs r = x.regs r) := by
    have hs1Keep : ∀ r : Fin 30, r ≠ brT4 → r ≠ brT5 → s1.regs r = x.regs r := fun r h4 h5 ↦ by
      simp only [s1, Data.set, Function.update_of_ne h5, Function.update_of_ne h4]
    by_cases hlt : t2 < P + k
    · have hc : (Cond.lt brT4 brT5).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT4 = t2 from rfl, show s1.regs brT5 = P + k from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brT6 0
      have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) s1 s2 1 := by
        wram_exec [show s1.regs brZero = 0 from hC.hzero]
      refine ⟨s2, (ExecWithin.branch_pos hc hst).mono (by omega),
        by simp [s2, s1, hG, b2, ite_eq_right (by omega : ¬P + k ≤ t2)], rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r _ h4 h5 h6 ↦ by
          simp only [s2, Data.set, Function.update_of_ne h6]; exact hs1Keep r h4 h5⟩
    · have hc : ¬(Cond.lt brT4 brT5).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT4 = t2 from rfl, show s1.regs brT5 = P + k from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brG (blockF vTop vBot wBlk p q k + 1)
      have hst : ExecWithin (B := .standard) width (ram[ brG ← brG + brOne ]) s1 s2 1 := by
        wram_exec [show s1.regs brG = blockF vTop vBot wBlk p q k from hG,
          show s1.regs brOne = 1 from hC.hone]
      refine ⟨s2, (ExecWithin.branch_neg hc hst).mono (by omega),
        by simp [s2, b2, ite_eq_left (by omega : P + k ≤ t2)], rfl,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hGne h4 h5 _ ↦ by
          simp only [s2, Data.set, Function.update_of_ne hGne]; exact hs1Keep r h4 h5⟩
  obtain ⟨s2, hs2, hs2G, hs2mem, hs2C, hs2Keep⟩ := hs2_ex
  have hFK1 : Fits width (K - 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFK1q : Fits width (K - 1 - q) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_a1 : Fits width (curTop1Base + (K - 1 - q)) := hFit.of_le (by omega)
  have hF_t1 : Fits width t1 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_Kk : Fits width (K - k) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_BKk : Fits width (B + (K - k)) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s3 : Data 30 := ((((((s2.set brT4 (K - 1)).set brT4 (K - 1 - q)).set brT4
    (curTop1Base + (K - 1 - q))).set brT4 t1).set brT5 (K - k)).set brT5 (B + (K - k)))
  have hs3 : ExecWithin (B := .standard) width (ram[
      brT4 ← brT3 - brOne; brT4 ← brT4 - brF; brT4 ← brA + brT4; brT4 ← *brT4;
      brT5 ← brT3 - brE; brT5 ← brT2 + brT5 ]) s2 s3 6 := by
    have hm1 : x.mem (curTop1Base + (K - 1 - q)) = t1 := hTop1 (K - 1 - q) (by omega)
    wram_exec [hs2Keep brT3 (by decide) (by decide) (by decide) (by decide), hT3, hs2C.hone,
      hs2Keep brF (by decide) (by decide) (by decide) (by decide), hF,
      hs2Keep brA (by decide) (by decide) (by decide) (by decide), hA, hs2mem, hm1,
      hs2Keep brE (by decide) (by decide) (by decide) (by decide), hE,
      hs2Keep brT2 (by decide) (by decide) (by decide) (by decide), hT2]
  set b1 := if B + (K - k) ≤ t1 then 1 else 0
  have hnewF : blockF vTop vBot wBlk p q k + b2 - b1 = blockF vTop vBot wBlk p (q + 1) k := by
    dsimp only [b1, b2, t1, t2, B, P, K]
    simp only [blockF_eq] at hstep ⊢; clear * - hstep; omega
  have hF_sub1 : Fits width (blockF vTop vBot wBlk p q k + b2 - 1) :=
    hFit.of_le (by
      have hb2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
      simp only [brBlockWorkSize_eq]; clear * - hcur_le hKB hb2; omega)
  have hs4_ex : ∃ s4, ExecWithin (B := .standard) width
      (.branch (.lt brT4 brT5) (ram[ brT6 ← brZero ]) (ram[ brG ← brG - brOne ])) s3 s4 3 ∧
      s4.regs brG = blockF vTop vBot wBlk p (q + 1) k ∧ s4.mem = x.mem ∧ BrConstEnv s4 ∧
      (∀ r : Fin 30, r ≠ brG → r ≠ brT4 → r ≠ brT5 → r ≠ brT6 → s4.regs r = x.regs r) := by
    have hs3Keep : ∀ r : Fin 30, r ≠ brG → r ≠ brT4 → r ≠ brT5 → r ≠ brT6 →
        s3.regs r = x.regs r := fun r hGne h4 h5 h6 ↦ by
      simp only [s3, Data.set, Function.update_of_ne h5, Function.update_of_ne h4]
      exact hs2Keep r hGne h4 h5 h6
    by_cases hlt : t1 < B + (K - k)
    · have hc : (Cond.lt brT4 brT5).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT4 = t1 from rfl,
          show s3.regs brT5 = B + (K - k) from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brT6 0
      have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) s3 s4 1 := by
        wram_exec [show s3.regs brZero = 0 from hs2C.hzero]
      refine ⟨s4, (ExecWithin.branch_pos hc hst).mono (by omega),
        by simpa [s4, s3, hs2G, b1, ite_eq_right (by omega : ¬B + (K - k) ≤ t1)] using hnewF,
        hs2mem, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hGne h4 h5 h6 ↦ by
          simp only [s4, Data.set, Function.update_of_ne h6]; exact hs3Keep r hGne h4 h5 h6⟩
    · have hc : ¬(Cond.lt brT4 brT5).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT4 = t1 from rfl,
          show s3.regs brT5 = B + (K - k) from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brG (blockF vTop vBot wBlk p q k + b2 - 1)
      have hst : ExecWithin (B := .standard) width (ram[ brG ← brG - brOne ]) s3 s4 1 := by
        wram_exec [show s3.regs brG = blockF vTop vBot wBlk p q k + b2 from hs2G,
          show s3.regs brOne = 1 from hs2C.hone]
      refine ⟨s4, (ExecWithin.branch_neg hc hst).mono (by omega),
        by simpa [s4, b1, ite_eq_left (by omega : B + (K - k) ≤ t1)] using hnewF,
        hs2mem, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hGne h4 h5 h6 ↦ by
          simp only [s4, Data.set, Function.update_of_ne hGne]; exact hs3Keep r hGne h4 h5 h6⟩
  obtain ⟨s4, hs4, hs4G, hs4mem, hs4C, hs4Keep⟩ := hs4_ex
  have hFq1 : Fits width (q + 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFopt1 : Fits width (brOptBase hdrBase B + (q + 1)) :=
    hFit.of_le (by simp only [brOptBase_eq, brBlockWorkSize_eq]; omega)
  have hFnext : Fits width nextK := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s5 : Data 30 := (((s4.set brF (q + 1)).set brT4 (brOptBase hdrBase B + (q + 1))).set brT4
    nextK)
  have hs5 : ExecWithin (B := .standard) width
      (ram[ brF ← brF + brOne; brT4 ← brT0 + brF; brT4 ← *brT4 ]) s4 s5 3 := by
    wram_exec [hs4Keep brF (by decide) (by decide) (by decide) (by decide), hF, hs4C.hone,
      hs4Keep brT0 (by decide) (by decide) (by decide) (by decide), hT0, hs4mem, hNextOpt]
  refine ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))).mono (by omega), rfl, hs4G, rfl,
    hs4mem, ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, fun r hFne hGne h4 h5 h6 ↦ ?_⟩
  simp only [s5, Data.set, Function.update_of_ne h4, Function.update_of_ne hFne]
  exact hs4Keep r hGne h4 h5 h6

/-- Advances `k → k + 1` at fixed `q' = brF` using `blockF_step_k`. -/
private def brTwoPtrKStepCode : Code .standard 30 :=
  .seq (ram[
      brT5 ← brE + brOne; brT5 ← brT3 - brT5; brT5 ← brT2 + brT5;
      brT5 ← brC + brT5; brT5 ← *brT5; brT6 ← brT3 - brF ])
    (.seq (.branch (.lt brT5 brT6) (ram[ brG ← brG + brOne ]) (ram[ brT7 ← brZero ]))
      (.seq (ram[
          brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brE;
          brT5 ← brD + brT5; brT5 ← *brT5; brT6 ← brF + brT2 ])
        (.seq (.branch (.lt brT5 brT6) (ram[ brG ← brG - brOne ]) (ram[ brT7 ← brZero ]))
          (ram[ brE ← brE + brOne ]))))

/-- Execution certificate for `brTwoPtrKStepCode`. -/
private theorem exec_brTwoPtrKStep {hdrBase vBotBase wBlkBase p q' k width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hKB : wBlk.length ≤ 2 * vTop.length)
    (hqK : q' + vTop.length ≤ wBlk.length) (hkB : k < q' + vTop.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hCreg : x.regs brC = brPos1Base hdrBase vTop.length)
    (hDreg : x.regs brD = brPos2Base hdrBase vTop.length)
    (hE : x.regs brE = k) (hF : x.regs brF = q')
    (hG : x.regs brG = blockF vTop vBot wBlk p q' k)
    (hT2 : x.regs brT2 = vTop.length) (hT3 : x.regs brT3 = wBlk.length)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p x.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    ∃ y, ExecWithin width brTwoPtrKStepCode x y 19 ∧
      y.regs brE = k + 1 ∧ y.regs brG = blockF vTop vBot wBlk p q' (k + 1) ∧
      y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, r ≠ brE → r ≠ brG → r ≠ brT5 → r ≠ brT6 → r ≠ brT7 → y.regs r = x.regs r) := by
  set B := vTop.length; set P := vBot.length; set K := wBlk.length
  set p1 := invPosOf (seaweedTop vTop.reverse wBlk.reverse (B - p)) K (B + (K - (k + 1)))
  set p2 := invPosOf (seaweedTop vBot wBlk p) K (P + k)
  have hp1_le : p1 ≤ K := invPosOf_le _ K _
  have hp2_le : p2 ≤ K := invPosOf_le _ K _
  have hstep := blockF_step_k (vTop := vTop) (vBot := vBot) (wBlk := wBlk) (p := p) (q := q')
    (k := k) hpB hpBot hkB hqK
  have hcur_le : blockF vTop vBot wBlk p q' k ≤ 2 * K := blockF_le_two_K hqK
  have hFk1 : Fits width (k + 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFKk1 : Fits width (K - (k + 1)) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFidx1 : Fits width (B + (K - (k + 1))) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFa1 : Fits width (brPos1Base hdrBase B + (B + (K - (k + 1)))) :=
    hFit.of_le (by simp only [brPos1Base_eq, brBlockWorkSize_eq]; omega)
  have hFp1 : Fits width p1 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFKq : Fits width (K - q') := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s1 : Data 30 := ((((((x.set brT5 (k + 1)).set brT5 (K - (k + 1))).set brT5
    (B + (K - (k + 1)))).set brT5 (brPos1Base hdrBase B + (B + (K - (k + 1))))).set brT5 p1).set
    brT6 (K - q'))
  have hs1 : ExecWithin (B := .standard) width (ram[
      brT5 ← brE + brOne; brT5 ← brT3 - brT5; brT5 ← brT2 + brT5;
      brT5 ← brC + brT5; brT5 ← *brT5; brT6 ← brT3 - brF ]) x s1 6 := by
    have hm1 : x.mem (brPos1Base hdrBase B + (B + (K - (k + 1)))) = p1 := hPos.hpos1 _ (by omega)
    wram_exec [hE, hC.hone, hT3, hT2, hCreg, hm1, hF]
  set b1 := if p1 < K - q' then 1 else 0
  have hFG1 : Fits width (blockF vTop vBot wBlk p q' k + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width
      (.branch (.lt brT5 brT6) (ram[ brG ← brG + brOne ]) (ram[ brT7 ← brZero ])) s1 s2 3 ∧
      s2.regs brG = blockF vTop vBot wBlk p q' k + b1 ∧ s2.mem = x.mem ∧ BrConstEnv s2 ∧
      (∀ r : Fin 30, r ≠ brG → r ≠ brT5 → r ≠ brT6 → r ≠ brT7 → s2.regs r = x.regs r) := by
    have hs1Keep : ∀ r : Fin 30, r ≠ brT5 → r ≠ brT6 → s1.regs r = x.regs r := fun r h5 h6 ↦ by
      simp only [s1, Data.set, Function.update_of_ne h6, Function.update_of_ne h5]
    by_cases hlt : p1 < K - q'
    · have hc : (Cond.lt brT5 brT6).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT5 = p1 from rfl, show s1.regs brT6 = K - q' from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brG (blockF vTop vBot wBlk p q' k + 1)
      have hst : ExecWithin (B := .standard) width (ram[ brG ← brG + brOne ]) s1 s2 1 := by
        wram_exec [show s1.regs brG = blockF vTop vBot wBlk p q' k from hG,
          show s1.regs brOne = 1 from hC.hone]
      refine ⟨s2, (ExecWithin.branch_pos hc hst).mono (by omega),
        by simp [s2, b1, ite_eq_left hlt], rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
        fun r hGne h5 h6 _ ↦ by
          simp only [s2, Data.set, Function.update_of_ne hGne]; exact hs1Keep r h5 h6⟩
    · have hc : ¬(Cond.lt brT5 brT6).Holds s1 := by
        rw [Cond.holds_lt, show s1.regs brT5 = p1 from rfl, show s1.regs brT6 = K - q' from rfl]
        exact hlt
      let s2 : Data 30 := s1.set brT7 0
      have hst : ExecWithin (B := .standard) width (ram[ brT7 ← brZero ]) s1 s2 1 := by
        wram_exec [show s1.regs brZero = 0 from hC.hzero]
      refine ⟨s2, (ExecWithin.branch_neg hc hst).mono (by omega),
        by simp [s2, s1, hG, b1, ite_eq_right hlt], rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
        fun r _ h5 h6 h7 ↦ by
          simp only [s2, Data.set, Function.update_of_ne h7]; exact hs1Keep r h5 h6⟩
  obtain ⟨s2, hs2, hs2G, hs2mem, hs2C, hs2Keep⟩ := hs2_ex
  have hFh1 : Fits width (hdrBase + 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFPk : Fits width (P + k) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFa2 : Fits width (brPos2Base hdrBase B + (P + k)) :=
    hFit.of_le (by simp only [brPos2Base_eq, brBlockWorkSize_eq]; omega)
  have hFp2 : Fits width p2 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFqB : Fits width (q' + B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s3 : Data 30 := ((((((s2.set brT5 (hdrBase + 1)).set brT5 P).set brT5 (P + k)).set brT5
    (brPos2Base hdrBase B + (P + k))).set brT5 p2).set brT6 (q' + B))
  have hs3 : ExecWithin (B := .standard) width (ram[
      brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brE;
      brT5 ← brD + brT5; brT5 ← *brT5; brT6 ← brF + brT2 ]) s2 s3 6 := by
    have hm2 : x.mem (brPos2Base hdrBase B + (P + k)) = p2 := hPos.hpos2 _ (by omega)
    have hP1 : x.mem (hdrBase + 1) = P := hHdr.h1
    wram_exec [hs2Keep brWork (by decide) (by decide) (by decide) (by decide), hW, hs2C.hone,
      hs2mem, hP1, hs2Keep brE (by decide) (by decide) (by decide) (by decide), hE,
      hs2Keep brD (by decide) (by decide) (by decide) (by decide), hDreg, hm2,
      hs2Keep brF (by decide) (by decide) (by decide) (by decide), hF,
      hs2Keep brT2 (by decide) (by decide) (by decide) (by decide), hT2]
  set b2 := if p2 < q' + B then 1 else 0
  have hnewF : blockF vTop vBot wBlk p q' k + b1 - b2 = blockF vTop vBot wBlk p q' (k + 1) := by
    dsimp only [b1, b2, p1, p2, B, P, K] at hstep ⊢; clear * - hstep; omega
  have hFsub1 : Fits width (blockF vTop vBot wBlk p q' k + b1 - 1) :=
    hFit.of_le (by
      have hb1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
      simp only [brBlockWorkSize_eq]; clear * - hcur_le hKB hb1; omega)
  have hs4_ex : ∃ s4, ExecWithin (B := .standard) width
      (.branch (.lt brT5 brT6) (ram[ brG ← brG - brOne ]) (ram[ brT7 ← brZero ])) s3 s4 3 ∧
      s4.regs brG = blockF vTop vBot wBlk p q' (k + 1) ∧ s4.mem = x.mem ∧ BrConstEnv s4 ∧
      (∀ r : Fin 30, r ≠ brG → r ≠ brT5 → r ≠ brT6 → r ≠ brT7 → s4.regs r = x.regs r) := by
    have hs3Keep : ∀ r : Fin 30, r ≠ brG → r ≠ brT5 → r ≠ brT6 → r ≠ brT7 →
        s3.regs r = x.regs r := fun r hGne h5 h6 h7 ↦ by
      simp only [s3, Data.set, Function.update_of_ne h6, Function.update_of_ne h5]
      exact hs2Keep r hGne h5 h6 h7
    by_cases hlt : p2 < q' + B
    · have hc : (Cond.lt brT5 brT6).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT5 = p2 from rfl, show s3.regs brT6 = q' + B from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brG (blockF vTop vBot wBlk p q' k + b1 - 1)
      have hst : ExecWithin (B := .standard) width (ram[ brG ← brG - brOne ]) s3 s4 1 := by
        wram_exec [show s3.regs brG = blockF vTop vBot wBlk p q' k + b1 from hs2G,
          show s3.regs brOne = 1 from hs2C.hone]
      refine ⟨s4, (ExecWithin.branch_pos hc hst).mono (by omega),
        by simpa [s4, b2, ite_eq_left hlt] using hnewF, hs2mem,
        ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hGne h5 h6 h7 ↦ by
          simp only [s4, Data.set, Function.update_of_ne hGne]; exact hs3Keep r hGne h5 h6 h7⟩
    · have hc : ¬(Cond.lt brT5 brT6).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT5 = p2 from rfl, show s3.regs brT6 = q' + B from rfl]
        exact hlt
      let s4 : Data 30 := s3.set brT7 0
      have hst : ExecWithin (B := .standard) width (ram[ brT7 ← brZero ]) s3 s4 1 := by
        wram_exec [show s3.regs brZero = 0 from hs2C.hzero]
      refine ⟨s4, (ExecWithin.branch_neg hc hst).mono (by omega),
        by simpa [s4, s3, hs2G, b2, ite_eq_right hlt] using hnewF, hs2mem,
        ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, fun r hGne h5 h6 h7 ↦ by
          simp only [s4, Data.set, Function.update_of_ne h7]; exact hs3Keep r hGne h5 h6 h7⟩
  obtain ⟨s4, hs4, hs4G, hs4mem, hs4C, hs4Keep⟩ := hs4_ex
  let s5 : Data 30 := s4.set brE (k + 1)
  have hs5 : ExecWithin (B := .standard) width (ram[ brE ← brE + brOne ]) s4 s5 1 := by
    wram_exec [hs4Keep brE (by decide) (by decide) (by decide) (by decide), hE, hs4C.hone]
  refine ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))).mono (by omega), rfl, hs4G, hs4mem,
    ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, fun r hEne hGne h5 h6 h7 ↦ ?_⟩
  simp only [s5, Data.set, Function.update_of_ne hEne]
  exact hs4Keep r hGne h5 h6 h7

/-- Setup prefix of `brTwoPtrEvalCode` up to (and including) the `q = 0` answer update. -/
private def brTwoPtrSetupCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #10; brT4 ← brWork + brT4; brT4 ← *brT4; brE ← *brT4 ])
    (.seq (ram[
        brT4 ← brWork + brTwo; brC ← *brT4; brT5 ← *brWork;
        brB ← brC - brE; brB ← brT5 + brB ])
      (.seq brCountDeficitCode
        (.seq (ram[
            brD ← brG; brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
            brT4 ← brWork + brOne; brB ← *brT4; brB ← brB + brE; brC ← *brWork ])
          (.seq brCountDeficitCode
            (.seq (ram[
                brG ← brD + brG; brF ← #0; brT2 ← *brWork;
                brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4 ])
              (.seq (ram[
                  brT4 ← #7; brT4 ← brWork + brT4; brB ← *brT4;
                  brT4 ← #8; brT4 ← brWork + brT4; brC ← *brT4;
                  brT4 ← #9; brT4 ← brWork + brT4; brD ← *brT4 ])
                (.seq (ram[
                    brT4 ← #10; brT4 ← brWork + brT4; brT0 ← *brT4;
                    brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4;
                    brT4 ← brWork + brTwo; brT3 ← *brT4 ])
                  brTwoPtrUpdateAnsCode)))))))

/-- Full `O(B)` two-pointer evaluator for row `p`: computes `D1(0, opt 0)` and `D2(opt 0, B)` via
`brCountDeficitCode`, then sweeps `q = 0 .. Q` advancing `k` monotonically from `opt 0` to `opt Q`,
updating `brAns` to `max brAns (sup_{q ≤ Q} (B - blockF p q (opt q)))`. -/
public def brTwoPtrEvalCode : Code .standard 30 :=
  .seq brTwoPtrSetupCode
    (.loop (.lt brF brT1)
      (.seq brTwoPtrQStepCode
        (.seq (.loop (.lt brE brT4) brTwoPtrKStepCode) brTwoPtrUpdateAnsCode)))

/-- Execution certificate for `brTwoPtrSetupCode`. -/
private theorem exec_brTwoPtrSetup {hdrBase vBotBase wBlkBase curTop1Base p ans width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hKB : wBlk.length ≤ 2 * vTop.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hAns : x.regs brAns = ans)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hCurTop1 : x.mem (hdrBase + 14) = curTop1Base)
    (hTop1 : ∀ j < wBlk.length,
      x.mem (curTop1Base + j) = seaweedTop vTop.reverse wBlk.reverse (vTop.length - p) j)
    (hTop2 : ∀ j < wBlk.length,
      x.mem (brTop2Base hdrBase vTop.length + j) = seaweedTop vBot wBlk p j)
    (hOpt0 : x.mem (brOptBase hdrBase vTop.length) =
      leftmostMin (blockF vTop vBot wBlk p 0) 0 vTop.length)
    (hTop1Bound : curTop1Base + wBlk.length ≤ hdrBase + brBlockWorkSize vTop.length)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let K := wBlk.length
    let k0 := leftmostMin (blockF vTop vBot wBlk p 0) 0 B
    ∃ s, ExecWithin width brTwoPtrSetupCode x s (24 * B + 56) ∧
      s.mem = x.mem ∧ BrConstEnv s ∧
      s.regs brA = curTop1Base ∧ s.regs brB = brTop2Base hdrBase B ∧
      s.regs brC = brPos1Base hdrBase B ∧ s.regs brD = brPos2Base hdrBase B ∧
      s.regs brE = k0 ∧ s.regs brF = 0 ∧ s.regs brG = blockF vTop vBot wBlk p 0 k0 ∧
      s.regs brT0 = brOptBase hdrBase B ∧ s.regs brT1 = K - B ∧
      s.regs brT2 = B ∧ s.regs brT3 = K ∧
      s.regs brAns = max ans (B - blockF vTop vBot wBlk p 0 k0) ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s.regs r = x.regs r) := by
  set B := vTop.length; set P := vBot.length; set K := wBlk.length; set Q := K - B
  set k0 := leftmostMin (blockF vTop vBot wBlk p 0) 0 B
  have hk0_le : k0 ≤ B := (leftmostMin_spec (blockF vTop vBot wBlk p 0) (Nat.zero_le B)).2.1
  have hF14 : Fits width 14 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh14 : Fits width (hdrBase + 14) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFcur1 : Fits width curTop1Base := hFit.of_le (by omega)
  have hF10 : Fits width 10 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh10 : Fits width (hdrBase + 10) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFoptB : Fits width (brOptBase hdrBase B) :=
    hFit.of_le (by simp only [brOptBase_eq, brBlockWorkSize_eq]; omega)
  have hFk0 : Fits width k0 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s1 : Data 30 := (((((((x.set brT4 14).set brT4 (hdrBase + 14)).set brA curTop1Base).set
    brT4 10).set brT4 (hdrBase + 10)).set brT4 (brOptBase hdrBase B)).set brE k0)
  have hs1 : ExecWithin (B := .standard) width (ram[
      brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #10; brT4 ← brWork + brT4; brT4 ← *brT4; brE ← *brT4 ]) x s1 7 := by
    have h10 : x.mem (hdrBase + 10) = brOptBase hdrBase B := hHdr.h10
    have hopt0' : x.mem (brOptBase hdrBase B) = k0 := hOpt0
    wram_exec [hW, hCurTop1, h10, hopt0']
  have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → s1.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s1]; repeat rw [blk_set_hi hr (by decide)]
  have hFh2 : Fits width (hdrBase + 2) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFK : Fits width K := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFB : Fits width B := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFKk0 : Fits width (K - k0) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFBKk0 : Fits width (B + (K - k0)) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s2 : Data 30 := (((((s1.set brT4 (hdrBase + 2)).set brC K).set brT5 B).set brB
    (K - k0)).set brB (B + (K - k0)))
  have hs2 : ExecWithin (B := .standard) width (ram[
      brT4 ← brWork + brTwo; brC ← *brT4; brT5 ← *brWork;
      brB ← brC - brE; brB ← brT5 + brB ]) s1 s2 5 := by
    have hm2 : s1.mem (hdrBase + 2) = K := hHdr.h2
    have hm0 : s1.mem hdrBase = B := hHdr.h0
    wram_exec [hs1Keep brWork (by decide), hW, show s1.regs brTwo = 2 from hC.htwo, hm2,
      hm0, show s1.regs brE = k0 from rfl]
  have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2, s1]
    repeat rw [blk_set_hi hr (by decide)]
  obtain ⟨s3, hs3, hs3G, hs3mem, hs3C, hs3Keep⟩ := exec_brCountDeficit (x := s2)
    (top := seaweedTop vTop.reverse wBlk.reverse (B - p))
    ⟨hC.hzero, hC.hone, hC.htwo⟩
    (show s2.regs brA = curTop1Base from rfl) (show s2.regs brB = B + (K - k0) from rfl)
    (show s2.regs brC = K from rfl) hTop1 (hFit.of_le (by omega))
    (fun j hj ↦ hFit.of_le (by
      have := ((seaweedTop_props vTop.reverse wBlk.reverse (B - p)
        (by rw [List.length_reverse]; omega)).1 j (by rw [List.length_reverse]; omega)).2
      simp only [List.length_reverse] at this; simp only [brBlockWorkSize_eq]; omega))
  set D1 := seaweedDeficit vTop.reverse wBlk.reverse (B - p) (K - k0) K
  have hD1_eq : s3.regs brG = D1 := by
    rw [hs3G]; simp only [D1, seaweedDeficit_eq]; simp only [List.length_reverse]; rfl
  have hD1_le : D1 ≤ K := seaweedDeficit_le_right _ _ _ _ _
  have hF7 : Fits width 7 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh7 : Fits width (hdrBase + 7) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFtop2 : Fits width (brTop2Base hdrBase B) :=
    hFit.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
  have hFh1 : Fits width (hdrBase + 1) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFPk0 : Fits width (P + k0) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s4 : Data 30 := ((((((((s3.set brD D1).set brT4 7).set brT4 (hdrBase + 7)).set brA
    (brTop2Base hdrBase B)).set brT4 (hdrBase + 1)).set brB P).set brB (P + k0)).set brC B)
  have hs4 : ExecWithin (B := .standard) width (ram[
      brD ← brG; brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← brWork + brOne; brB ← *brT4; brB ← brB + brE; brC ← *brWork ]) s3 s4 8 := by
    have hm7 : s3.mem (hdrBase + 7) = brTop2Base hdrBase B := hs3mem.symm ▸ hHdr.h7
    have hm1 : s3.mem (hdrBase + 1) = P := hs3mem.symm ▸ hHdr.h1
    have hm0 : s3.mem hdrBase = B := hs3mem.symm ▸ hHdr.h0
    wram_exec [hD1_eq, hs3Keep brWork (Or.inr (by decide)), hs2Keep brWork (by decide), hW,
      hm7, hs3C.hone, hm1, hs3Keep brE (Or.inl (by decide)),
      show s2.regs brE = k0 from rfl, hm0]
  have hs4Keep : ∀ r : Fin 30, 18 ≤ r.1 → s4.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s4]
    repeat rw [blk_set_hi hr (by decide)]
    exact (hs3Keep r (Or.inr hr)).trans (hs2Keep r hr)
  obtain ⟨s5, hs5, hs5G, hs5mem, hs5C, hs5Keep⟩ := exec_brCountDeficit (x := s4)
    (top := seaweedTop vBot wBlk p)
    ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩
    (show s4.regs brA = brTop2Base hdrBase B from rfl) (show s4.regs brB = P + k0 from rfl)
    (show s4.regs brC = B from rfl)
    (fun j hj ↦ (hs3mem ▸ hTop2 j (by omega)))
    (hFit.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega))
    (fun j hj ↦ hFit.of_le (by
      have := ((seaweedTop_props vBot wBlk p hpBot).1 j (by omega)).2
      simp only [brBlockWorkSize_eq]; omega))
  set D2 := seaweedDeficit vBot wBlk p k0 B
  have hD2_eq : s5.regs brG = D2 := hs5G
  have hD1D2 : D1 + D2 = blockF vTop vBot wBlk p 0 k0 := by
    dsimp only [D1, D2, B, K]; simp only [blockF_eq]; simp
  have hFD12 : Fits width (D1 + D2) :=
    hFit.of_le (by
      have := seaweedDeficit_le_right vBot wBlk p k0 B
      simp only [brBlockWorkSize_eq]; clear * - hD1_le this hKB; omega)
  have hs5mem' : s5.mem = x.mem := hs5mem.trans hs3mem
  let s6 : Data 30 := ((((((s5.set brG (D1 + D2)).set brF 0).set brT2 B).set brT4 14).set brT4
    (hdrBase + 14)).set brA curTop1Base)
  have hs6 : ExecWithin (B := .standard) width (ram[
      brG ← brD + brG; brF ← #0; brT2 ← *brWork;
      brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4 ]) s5 s6 6 := by
    have hm0 : s5.mem hdrBase = B := hs5mem'.symm ▸ hHdr.h0
    have hm14 : s5.mem (hdrBase + 14) = curTop1Base := hs5mem'.symm ▸ hCurTop1
    wram_exec [hs5Keep brD (Or.inl (by decide)), show s4.regs brD = D1 from rfl, hD2_eq,
      hs5Keep brWork (Or.inr (by decide)), hs4Keep brWork (by decide), hW, hm0, hm14]
  have hs6Keep : ∀ r : Fin 30, 18 ≤ r.1 → s6.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s6]
    repeat rw [blk_set_hi hr (by decide)]
    exact (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
  have hF8 : Fits width 8 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh8 : Fits width (hdrBase + 8) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFp1 : Fits width (brPos1Base hdrBase B) :=
    hFit.of_le (by simp only [brPos1Base_eq, brBlockWorkSize_eq]; omega)
  have hF9 : Fits width 9 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh9 : Fits width (hdrBase + 9) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFp2 : Fits width (brPos2Base hdrBase B) :=
    hFit.of_le (by simp only [brPos2Base_eq, brBlockWorkSize_eq]; omega)
  let s7 : Data 30 := (((((((((s6.set brT4 7).set brT4 (hdrBase + 7)).set brB
    (brTop2Base hdrBase B)).set brT4 8).set brT4 (hdrBase + 8)).set brC
    (brPos1Base hdrBase B)).set brT4 9).set brT4 (hdrBase + 9)).set brD (brPos2Base hdrBase B))
  have hs7 : ExecWithin (B := .standard) width (ram[
      brT4 ← #7; brT4 ← brWork + brT4; brB ← *brT4;
      brT4 ← #8; brT4 ← brWork + brT4; brC ← *brT4;
      brT4 ← #9; brT4 ← brWork + brT4; brD ← *brT4 ]) s6 s7 9 := by
    have hm7 : s6.mem (hdrBase + 7) = brTop2Base hdrBase B := hs5mem'.symm ▸ hHdr.h7
    have hm8 : s6.mem (hdrBase + 8) = brPos1Base hdrBase B := hs5mem'.symm ▸ hHdr.h8
    have hm9 : s6.mem (hdrBase + 9) = brPos2Base hdrBase B := hs5mem'.symm ▸ hHdr.h9
    wram_exec [hs6Keep brWork (by decide), hW, hm7, hm8, hm9]
  have hs7Keep : ∀ r : Fin 30, 18 ≤ r.1 → s7.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s7, s6]
    repeat rw [blk_set_hi hr (by decide)]
    exact (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
  have hF3 : Fits width 3 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh3 : Fits width (hdrBase + 3) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFQ : Fits width Q := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s8 : Data 30 := ((((((((s7.set brT4 10).set brT4 (hdrBase + 10)).set brT0
    (brOptBase hdrBase B)).set brT4 3).set brT4 (hdrBase + 3)).set brT1 Q).set brT4
    (hdrBase + 2)).set brT3 K)
  have hs8 : ExecWithin (B := .standard) width (ram[
      brT4 ← #10; brT4 ← brWork + brT4; brT0 ← *brT4;
      brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4;
      brT4 ← brWork + brTwo; brT3 ← *brT4 ]) s7 s8 8 := by
    have hm10 : s7.mem (hdrBase + 10) = brOptBase hdrBase B := hs5mem'.symm ▸ hHdr.h10
    have hm3 : s7.mem (hdrBase + 3) = Q := hs5mem'.symm ▸ hHdr.h3
    have hm2 : s7.mem (hdrBase + 2) = K := hs5mem'.symm ▸ hHdr.h2
    wram_exec [hs7Keep brWork (by decide), hW, hm10, hm3,
      show s7.regs brTwo = 2 from hs5C.htwo, hm2]
  have hs8Keep : ∀ r : Fin 30, 18 ≤ r.1 → s8.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s8, s7, s6]
    repeat rw [blk_set_hi hr (by decide)]
    exact (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
  have hs8E : s8.regs brE = k0 := by
    change s5.regs brE = k0
    rw [hs5Keep brE (Or.inl (by decide))]; change s3.regs brE = k0
    rw [hs3Keep brE (Or.inl (by decide))]; rfl
  obtain ⟨s9, hs9, hs9Ans, hs9mem, hs9C, hs9Keep⟩ := exec_brTwoPtrUpdateAns (x := s8)
    ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩ rfl (by change D1 + D2 = _; exact hD1D2)
    ((hs8Keep brAns (by decide)).trans hAns) hFB
  have hExec : ExecWithin width _ x s9
      (7 + (5 + ((8 * K + 4) + (8 + ((8 * B + 4) + (6 + (9 + (8 + 4)))))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq hs9)))))))
  refine ⟨s9, hExec.mono (by clear * - hKB; omega), hs9mem.trans hs5mem', hs9C,
    hs9Keep brA (by decide) (by decide) (by decide),
    hs9Keep brB (by decide) (by decide) (by decide),
    hs9Keep brC (by decide) (by decide) (by decide),
    hs9Keep brD (by decide) (by decide) (by decide),
    (hs9Keep brE (by decide) (by decide) (by decide)).trans hs8E,
    hs9Keep brF (by decide) (by decide) (by decide),
    (hs9Keep brG (by decide) (by decide) (by decide)).trans hD1D2,
    hs9Keep brT0 (by decide) (by decide) (by decide),
    hs9Keep brT1 (by decide) (by decide) (by decide),
    hs9Keep brT2 (by decide) (by decide) (by decide),
    hs9Keep brT3 (by decide) (by decide) (by decide),
    hs9Ans, fun r hr hne ↦ ?_⟩
  have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
  have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
  exact (hs9Keep r h5 h6 hne).trans (hs8Keep r hr)

/-- Exact `O(B)` execution certificate for `brTwoPtrEvalCode`. -/
public theorem exec_brTwoPtrEval {hdrBase vBotBase wBlkBase curTop1Base p ans width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hKB : wBlk.length ≤ 2 * vTop.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hAns : x.regs brAns = ans)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p x.mem)
    (hCurTop1 : x.mem (hdrBase + 14) = curTop1Base)
    (hTop1 : ∀ j < wBlk.length,
      x.mem (curTop1Base + j) = seaweedTop vTop.reverse wBlk.reverse (vTop.length - p) j)
    (hTop2 : ∀ j < wBlk.length,
      x.mem (brTop2Base hdrBase vTop.length + j) = seaweedTop vBot wBlk p j)
    (hOpt : ∀ q ≤ wBlk.length - vTop.length,
      x.mem (brOptBase hdrBase vTop.length + q) =
        leftmostMin (blockF vTop vBot wBlk p q) q (q + vTop.length))
    (hTop1Bound : curTop1Base + wBlk.length ≤ hdrBase + brBlockWorkSize vTop.length)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    ∃ y, ExecWithin width brTwoPtrEvalCode x y (120 * B + 60) ∧
      y.regs brAns = max ans ((Finset.range (Q + 1)).sup fun q ↦
        lcsLength (((vTop ++ vBot).drop p).take B) ((wBlk.drop q).take B)) ∧
      y.mem = x.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → y.regs r = x.regs r) := by
  set B := vTop.length; set K := wBlk.length; set Q := K - B
  set opt : ℕ → ℕ := fun q ↦ leftmostMin (blockF vTop vBot wBlk p q) q (q + B)
  set rowVal : ℕ → ℕ := fun q ↦ lcsLength (((vTop ++ vBot).drop p).take B) ((wBlk.drop q).take B)
  have hrowVal_eq : ∀ q ≤ Q, rowVal q = B - blockF vTop vBot wBlk p q (opt q) := fun q hq ↦
    lcsLength_block_eq_sub_min hpB hpBot (by omega)
  have hopt_spec : ∀ q ≤ Q, q ≤ opt q ∧ opt q ≤ q + B := fun q _ ↦
    let h := leftmostMin_spec (blockF vTop vBot wBlk p q) (Nat.le_add_right q B)
    ⟨h.1, h.2.1⟩
  have hopt_mono : ∀ q₁ q₂, q₁ ≤ q₂ → q₂ ≤ Q → opt q₁ ≤ opt q₂ := fun q₁ q₂ h12 h2Q ↦
    leftmostMin_blockF_mono hpB hpBot h12 (by omega)
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0A, hs0B, hs0Creg, hs0D, hs0E, hs0F, hs0G, hs0T0, hs0T1,
    hs0T2, hs0T3, hs0Ans, hs0Keep⟩ := exec_brTwoPtrSetup hpB hpBot hBotB hBK hKB hC hW hAns hHdr
    hCurTop1 hTop1 hTop2 (by simpa [opt] using hOpt 0 (Nat.zero_le Q)) hTop1Bound hFit
  have hFB : Fits width B := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let Inv (s : Data 30) : Prop :=
    ∃ q ≤ Q, s.regs brF = q ∧ s.regs brE = opt q ∧
      s.regs brG = blockF vTop vBot wBlk p q (opt q) ∧
      s.regs brAns = max ans ((Finset.range (q + 1)).sup rowVal) ∧
      s.mem = x.mem ∧ BrConstEnv s ∧
      s.regs brA = curTop1Base ∧ s.regs brB = brTop2Base hdrBase B ∧
      s.regs brC = brPos1Base hdrBase B ∧ s.regs brD = brPos2Base hdrBase B ∧
      s.regs brT0 = brOptBase hdrBase B ∧ s.regs brT1 = Q ∧
      s.regs brT2 = B ∧ s.regs brT3 = K ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (Q - s.regs brF) * 30 + (opt Q - s.regs brE) * 21
  have hI0 : Inv s0 := ⟨0, Nat.zero_le Q, hs0F, by simpa [opt] using hs0E,
    by simpa [opt] using hs0G, by
      rw [hs0Ans, Finset.range_one, Finset.sup_singleton, hrowVal_eq 0 (Nat.zero_le Q)]
      simp [opt, B],
    hs0mem, hs0C, hs0A, hs0B, hs0Creg, hs0D, hs0T0, hs0T1, hs0T2, hs0T3, hs0Keep⟩
  obtain ⟨y, hy, ⟨qEnd, hqEndLe, hyF, _, _, hyAns, hymem, hyC, _, _, _, _, _, hyT1, _, _, hyKeep⟩,
      hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brF brT1)
      (body := .seq brTwoPtrQStepCode
        (.seq (.loop (.lt brE brT4) brTwoPtrKStepCode) brTwoPtrUpdateAnsCode)) Inv Φ
      (fun s ⟨q, hqle, hsF, hsE, hsG, hsAns, hsmem, hsC, hsA, hsB, hsCreg, hsD, hsT0, hsT1,
          hsT2, hsT3, hsKeep⟩ hc ↦ by
        have hqlt : q < Q := by rw [Cond.holds_lt, hsF, hsT1] at hc; exact hc
        have hopt_next_le : opt (q + 1) ≤ K := by have := (hopt_spec (q + 1) hqlt).2; omega
        have hopt_cur_le : opt q ≤ K := by have := (hopt_spec q hqle).2; omega
        have hmono_step : opt q ≤ opt (q + 1) := hopt_mono q (q + 1) (Nat.le_succ q) hqlt
        have hmono_Q : opt (q + 1) ≤ opt Q := hopt_mono (q + 1) Q hqlt le_rfl
        obtain ⟨sa, hsa, hsaF, hsaG, hsaT4, hsamem, hsaC, hsaKeep⟩ :=
          exec_brTwoPtrQStep hpB hpBot hBotB hKB hqlt hopt_cur_le hopt_next_le hsC
            ((hsKeep brWork (by decide) (by decide)).trans hW) hsA hsB hsE hsF hsG hsT0 hsT2 hsT3
            (hsmem.symm ▸ hHdr) (hsmem.symm ▸ hTop1) (hsmem.symm ▸ hTop2)
            (hsmem.symm ▸ hOpt (q + 1) hqlt) hTop1Bound hFit
        have hsamem' : sa.mem = x.mem := hsamem.trans hsmem
        let KInv (u : Data 30) : Prop :=
          ∃ k, k ≤ opt (q + 1) ∧ u.regs brE = k ∧ u.regs brF = q + 1 ∧
            u.regs brG = blockF vTop vBot wBlk p (q + 1) k ∧
            u.regs brT4 = opt (q + 1) ∧ u.mem = x.mem ∧ BrConstEnv u ∧
            u.regs brA = curTop1Base ∧ u.regs brB = brTop2Base hdrBase B ∧
            u.regs brC = brPos1Base hdrBase B ∧ u.regs brD = brPos2Base hdrBase B ∧
            u.regs brT0 = brOptBase hdrBase B ∧ u.regs brT1 = Q ∧
            u.regs brT2 = B ∧ u.regs brT3 = K ∧ u.regs brAns = s.regs brAns ∧
            (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → u.regs r = x.regs r)
        let KPhi (u : Data 30) : ℕ := (opt (q + 1) - u.regs brE) * 21
        have hK0 : KInv sa := ⟨opt q, hmono_step,
          (hsaKeep brE (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsE,
          hsaF, hsaG, hsaT4, hsamem', hsaC,
          (hsaKeep brA (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsA,
          (hsaKeep brB (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsB,
          (hsaKeep brC (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsCreg,
          (hsaKeep brD (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsD,
          (hsaKeep brT0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsT0,
          (hsaKeep brT1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsT1,
          (hsaKeep brT2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsT2,
          (hsaKeep brT3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsT3,
          hsaKeep brAns (by decide) (by decide) (by decide) (by decide) (by decide),
          fun r hr hne ↦ (hsaKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 8; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 9; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 14; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega))).trans (hsKeep r hr hne)⟩
        obtain ⟨sb, hsb, ⟨kEnd, hkEndLe, hsbE, hsbF, hsbG, hsbT4, hsbmem, hsbC, hsbA, hsbB,
            hsbCreg, hsbD, hsbT0, hsbT1, hsbT2, hsbT3, hsbAns, hsbKeep⟩, hstopK⟩ :=
          ExecWithin.loop_potential (w := width) (cond := .lt brE brT4)
            (body := brTwoPtrKStepCode) KInv KPhi
            (fun u ⟨k, hkle, huE, huF, huG, huT4, humem, huC, huA, huB, huCreg, huD, huT0, huT1,
                huT2, huT3, huAns, huKeep⟩ hck ↦ by
              have hklt : k < opt (q + 1) := by rw [Cond.holds_lt, huE, huT4] at hck; exact hck
              have hkB : k < (q + 1) + B := by have := (hopt_spec (q + 1) hqlt).2; omega
              obtain ⟨u', hu', hu'E, hu'G, hu'mem, hu'C, hu'Keep⟩ :=
                exec_brTwoPtrKStep hpB hpBot hBotB hKB (by omega) hkB huC
                  ((huKeep brWork (by decide) (by decide)).trans hW) huCreg huD huE huF huG
                  huT2 huT3 (humem.symm ▸ hHdr) (humem.symm ▸ hPos) hFit
              exact ⟨u', 19, hu', ⟨k + 1, hklt, hu'E,
                (hu'Keep brF (by decide) (by decide) (by decide) (by decide) (by decide)).trans huF,
                hu'G,
                (hu'Keep brT4 (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huT4,
                hu'mem.trans humem, hu'C,
                (hu'Keep brA (by decide) (by decide) (by decide) (by decide) (by decide)).trans huA,
                (hu'Keep brB (by decide) (by decide) (by decide) (by decide) (by decide)).trans huB,
                (hu'Keep brC (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huCreg,
                (hu'Keep brD (by decide) (by decide) (by decide) (by decide) (by decide)).trans huD,
                (hu'Keep brT0 (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huT0,
                (hu'Keep brT1 (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huT1,
                (hu'Keep brT2 (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huT2,
                (hu'Keep brT3 (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huT3,
                (hu'Keep brAns (by decide) (by decide) (by decide) (by decide)
                  (by decide)).trans huAns,
                fun r hr hne ↦ (hu'Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 7; omega))
                  (Fin.ne_of_val_ne (by change r.1 ≠ 9; omega))
                  (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
                  (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega))
                  (Fin.ne_of_val_ne (by change r.1 ≠ 17; omega))).trans (huKeep r hr hne)⟩, by
                dsimp only [KPhi]; rw [huE, hu'E]; clear * - hklt; omega⟩) hK0
        have hkEndEq : kEnd = opt (q + 1) := by rw [Cond.holds_lt, hsbE, hsbT4] at hstopK; omega
        rw [hkEndEq] at hsbE hsbG
        obtain ⟨sc, hsc, hscAns, hscmem, hscC, hscKeep⟩ :=
          exec_brTwoPtrUpdateAns hsbC hsbT2 hsbG (hsbAns.trans hsAns) hFB
        have hscAns' : sc.regs brAns = max ans ((Finset.range (q + 1 + 1)).sup rowVal) := by
          rw [hscAns, max_assoc, ← hrowVal_eq (q + 1) hqlt,
            max_comm ((Finset.range (q + 1)).sup rowVal), ← Finset.sup_insert,
            ← Finset.range_add_one]
        have hKP0 : KPhi sa = (opt (q + 1) - opt q) * 21 := by
          dsimp only [KPhi]
          rw [(hsaKeep brE (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsE]
        have hExecStep : ExecWithin width
            (.seq brTwoPtrQStepCode
              (.seq (.loop (.lt brE brT4) brTwoPtrKStepCode) brTwoPtrUpdateAnsCode))
            s sc (21 + (KPhi sa + 2 + 4)) := hsa.seq (hsb.seq hsc)
        refine ⟨sc, 21 + ((opt (q + 1) - opt q) * 21 + 2 + 4), hKP0 ▸ hExecStep,
          ⟨q + 1, hqlt,
           (hscKeep brF (by decide) (by decide) (by decide)).trans hsbF,
           (hscKeep brE (by decide) (by decide) (by decide)).trans hsbE,
           (hscKeep brG (by decide) (by decide) (by decide)).trans hsbG,
           hscAns', hscmem.trans hsbmem, hscC,
           (hscKeep brA (by decide) (by decide) (by decide)).trans hsbA,
           (hscKeep brB (by decide) (by decide) (by decide)).trans hsbB,
           (hscKeep brC (by decide) (by decide) (by decide)).trans hsbCreg,
           (hscKeep brD (by decide) (by decide) (by decide)).trans hsbD,
           (hscKeep brT0 (by decide) (by decide) (by decide)).trans hsbT0,
           (hscKeep brT1 (by decide) (by decide) (by decide)).trans hsbT1,
           (hscKeep brT2 (by decide) (by decide) (by decide)).trans hsbT2,
           (hscKeep brT3 (by decide) (by decide) (by decide)).trans hsbT3,
           fun r hr hne ↦ (hscKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
             (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)) hne).trans (hsbKeep r hr hne)⟩, by
          dsimp only [Φ]
          rw [hsF, hsE, (hscKeep brF (by decide) (by decide) (by decide)).trans hsbF,
            (hscKeep brE (by decide) (by decide) (by decide)).trans hsbE]
          clear * - hqlt hmono_step hmono_Q; omega⟩) hI0
  have hqEndEq : qEnd = Q := by rw [Cond.holds_lt, hyF, hyT1] at hstop; omega
  rw [hqEndEq] at hyAns
  have hPhi0 : Φ s0 ≤ 72 * B := by
    dsimp only [Φ]; rw [hs0F, hs0E]
    have h1 : Q ≤ B := by omega
    have h2 : opt Q ≤ 2 * B := by have := (hopt_spec Q le_rfl).2; omega
    clear * - h1 h2; omega
  have hExec : ExecWithin width brTwoPtrEvalCode x y ((24 * B + 56) + (Φ s0 + 2)) := by
    unfold brTwoPtrEvalCode; exact hs0.seq hy
  exact ⟨y, hExec.mono (by clear * - hPhi0; omega), hyAns, hymem, hyC, hyKeep⟩

/-! ## Subroutine 2: `brBlockInitHdrCode` (`O(1)`) -/

/-- Initializes block header slots `0..13` and `19` (`Nat.log 2 Q = 0` placeholder) plus
`pow2[0] = 1` at `brWork = hdrBase` from `brBound = B`, `brA = vBlkBase`, `brB = wBlkBase`,
`brC = L_v`, `brD = K`. Modifies only `(Block.mk hdrBase 20).footprint ∪ {brPowBase hdrBase B}`. -/
public def brBlockInitHdrCode : Code .standard 30 :=
  .seq (ram[
      brT0 ← brWork; *brT0 ← brBound;
      brT1 ← brC - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1;
      brT0 ← brT0 + brOne; *brT0 ← brD;
      brT1 ← brD - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ])
    (.seq (ram[
        brT2 ← #20; brT2 ← brWork + brT2;
        brT0 ← brT0 + brOne; *brT0 ← brT2;
        brT2 ← brT2 + brBound; brT0 ← brT0 + brOne; *brT0 ← brT2 ])
      (.seq (ram[
          brT3 ← brBound + brBound; brT2 ← brT2 + brT3;
          brT0 ← brT0 + brTwo; *brT0 ← brT2;
          brT2 ← brT2 + brT3; brT0 ← brT0 + brOne; *brT0 ← brT2 ])
        (.seq (ram[
            brT4 ← brT3 + brBound; brT2 ← brT2 + brT4;
            brT0 ← brT0 + brOne; *brT0 ← brT2;
            brT2 ← brT2 + brT4; brT0 ← brT0 + brOne; *brT0 ← brT2 ])
          (.seq (ram[
              brT2 ← brT2 + brBound; brT2 ← brT2 + brOne;
              brT0 ← brT0 + brOne; *brT0 ← brT2; *brT2 ← brOne;
              brT2 ← brT2 + brBound; brT2 ← brT2 + brOne ])
            (.seq (ram[
                brT5 ← #6; brT5 ← brWork + brT5; *brT5 ← brT2;
                brT1 ← brA + brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ])
              (ram[
                brT0 ← brT0 + brOne; *brT0 ← brB;
                brT5 ← #19; brT5 ← brWork + brT5; *brT5 ← brZero ]))))))

/-- Exact `O(1)` execution certificate for `brBlockInitHdrCode`. -/
public theorem exec_brBlockInitHdr {hdrBase vBlkBase wBlkBase B L_v K width : ℕ}
    {x : Data 30}
    (hBLv : B ≤ L_v) (hLvB : L_v ≤ 2 * B) (hBK : B ≤ K) (hKB : K ≤ 2 * B)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hBnd : x.regs brBound = B)
    (hA : x.regs brA = vBlkBase) (hB : x.regs brB = wBlkBase)
    (hCreg : x.regs brC = L_v) (hDreg : x.regs brD = K)
    (hFvBot : Fits width (vBlkBase + B))
    (hFit : Fits width (hdrBase + brBlockWorkSize B + 8)) :
    ∃ y, ExecWithin width brBlockInitHdrCode x y 49 ∧
      (∀ a, a < hdrBase + 14 → hdrBase ≤ a →
        y.mem a = match a - hdrBase with
          | 0 => B | 1 => L_v - B | 2 => K | 3 => K - B
          | 4 => brVRevBase hdrBase | 5 => brWRevBase hdrBase B
          | 6 => brTop1Base hdrBase B | 7 => brTop2Base hdrBase B
          | 8 => brPos1Base hdrBase B | 9 => brPos2Base hdrBase B
          | 10 => brOptBase hdrBase B | 11 => brPowBase hdrBase B
          | 12 => vBlkBase + B | _ => wBlkBase) ∧
      y.mem (hdrBase + 19) = 0 ∧ y.mem (brPowBase hdrBase B) = 1 ∧
      Modifies ((Block.mk hdrBase 20).footprint ∪ {brPowBase hdrBase B}) x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → y.regs r = x.regs r) := by
  have hF20 : Fits width 20 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF19 : Fits width 19 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF6 : Fits width 6 := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFB : Fits width B := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF2B : Fits width (B + B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF3B : Fits width (B + B + B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width (L_v - B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFQ : Fits width (K - B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_off : ∀ c ≤ 19, Fits width (hdrBase + c) := fun c hc ↦
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_vrev : Fits width (hdrBase + 20) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_wrev : Fits width (hdrBase + 20 + B) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_top2 : Fits width (hdrBase + 20 + B + (B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_pos1 : Fits width (hdrBase + 20 + B + (B + B) + (B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_pos2 : Fits width (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_opt : Fits width (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B) + (B + B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_pow0 : Fits width
      (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B) + (B + B + B) + B) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_pow : Fits width
      (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B) + (B + B + B) + B + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_top1a : Fits width
      (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B) + (B + B + B) + B + 1 + B) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_top1 : Fits width
      (hdrBase + 20 + B + (B + B) + (B + B) + (B + B + B) + (B + B + B) + B + 1 + B + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh0 : Fits width hdrBase := hF_off 0 (by omega)
  have hFh1 : Fits width (hdrBase + 1) := hF_off 1 (by omega)
  have hFh2 : Fits width (hdrBase + 1 + 1) := hF_off 2 (by omega)
  have hFh3 : Fits width (hdrBase + 1 + 1 + 1) := hF_off 3 (by omega)
  have hFh4 : Fits width (hdrBase + 1 + 1 + 1 + 1) := hF_off 4 (by omega)
  have hFh5 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1) := hF_off 5 (by omega)
  have hFh6 : Fits width (hdrBase + 6) := hF_off 6 (by omega)
  have hFh7 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2) := hF_off 7 (by omega)
  have hFh8 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1) := hF_off 8 (by omega)
  have hFh9 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) := hF_off 9 (by omega)
  have hFh10 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) := hF_off 10 (by omega)
  have hFh11 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1) := hF_off 11 (by omega)
  have hFh12 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) :=
    hF_off 12 (by omega)
  have hFh13 : Fits width (hdrBase + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) :=
    hF_off 13 (by omega)
  have hFh19 : Fits width (hdrBase + 19) := hF_off 19 (by omega)
  have hS_hdr : ∀ c < 20, hdrBase + c ∈ (Block.mk hdrBase 20).footprint ∪ {brPowBase hdrBase B} :=
    fun c hc ↦ Finset.mem_union_left _ (by simp only [Block.mem_footprint, Block.Owns]; omega)
  let S := (Block.mk hdrBase 20).footprint ∪ {brPowBase hdrBase B}
  have hs1_ex : ∃ s1, ExecWithin (B := .standard) width (ram[
      brT0 ← brWork; *brT0 ← brBound;
      brT1 ← brC - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1;
      brT0 ← brT0 + brOne; *brT0 ← brD;
      brT1 ← brD - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ]) x s1 10 ∧
      s1.regs brT0 = hdrBase + 3 ∧
      s1.mem hdrBase = B ∧ s1.mem (hdrBase + 1) = L_v - B ∧
      s1.mem (hdrBase + 2) = K ∧ s1.mem (hdrBase + 3) = K - B ∧
      Modifies S x.mem s1.mem ∧ (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s1.regs r = x.regs r) := by
    let s1 : Data 30 := ((((((((((x.set brT0 hdrBase).write hdrBase B).set brT1 (L_v - B)).set
      brT0 (hdrBase + 1)).write (hdrBase + 1) (L_v - B)).set brT0 (hdrBase + 1 + 1)).write
      (hdrBase + 1 + 1) K).set brT1 (K - B)).set brT0 (hdrBase + 1 + 1 + 1)).write
      (hdrBase + 1 + 1 + 1) (K - B))
    have hst : ExecWithin (B := .standard) width (ram[
        brT0 ← brWork; *brT0 ← brBound;
        brT1 ← brC - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1;
        brT0 ← brT0 + brOne; *brT0 ← brD;
        brT1 ← brD - brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ]) x s1 10 := by
      wram_exec [hW, hBnd, hCreg, hC.hone, hDreg]
    refine ⟨s1, hst, by change hdrBase + 1 + 1 + 1 = hdrBase + 3; omega,
      by simp only [s1, Data.set, Data.write,
           show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega,
           show hdrBase + 1 + 1 = hdrBase + 2 by omega,
           Function.update_of_ne (by omega : hdrBase ≠ hdrBase + 3),
           Function.update_of_ne (by omega : hdrBase ≠ hdrBase + 2),
           Function.update_of_ne (by omega : hdrBase ≠ hdrBase + 1), Function.update_self],
      by simp only [s1, Data.set, Data.write,
           show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega,
           show hdrBase + 1 + 1 = hdrBase + 2 by omega,
           Function.update_of_ne (by omega : hdrBase + 1 ≠ hdrBase + 3),
           Function.update_of_ne (by omega : hdrBase + 1 ≠ hdrBase + 2), Function.update_self],
      by simp only [s1, Data.set, Data.write,
           show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega,
           show hdrBase + 1 + 1 = hdrBase + 2 by omega,
           Function.update_of_ne (by omega : hdrBase + 2 ≠ hdrBase + 3), Function.update_self],
      by simp only [s1, Data.set, Data.write,
           show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega, Function.update_self],
      fun a ha ↦ by
        simp only [s1, Data.set, Data.write,
          show hdrBase + 1 + 1 + 1 = hdrBase + 3 by omega,
          show hdrBase + 1 + 1 = hdrBase + 2 by omega]
        rw [Function.update_of_ne (fun h ↦ ha (by rw [h]; exact hS_hdr 3 (by omega))),
          Function.update_of_ne (fun h ↦ ha (by rw [h]; exact hS_hdr 2 (by omega))),
          Function.update_of_ne (fun h ↦ ha (by rw [h]; exact hS_hdr 1 (by omega))),
          Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simpa only [Nat.add_zero] using hS_hdr 0 (by omega)))],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        simp only [s1, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h1]⟩
  obtain ⟨s1, hs1, hs10, hs1m0, hs1m1, hs1m2, hs1m3, hs1Mod, hs1Keep⟩ := hs1_ex
  have hF_4a : Fits width (hdrBase + 3 + 1) := hF_off 4 (by omega)
  have hF_5a : Fits width (hdrBase + 3 + 1 + 1) := hF_off 5 (by omega)
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width (ram[
      brT2 ← #20; brT2 ← brWork + brT2;
      brT0 ← brT0 + brOne; *brT0 ← brT2;
      brT2 ← brT2 + brBound; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s1 s2 7 ∧
      s2.regs brT0 = hdrBase + 5 ∧ s2.regs brT2 = hdrBase + 20 + B ∧
      s2.mem (hdrBase + 4) = brVRevBase hdrBase ∧ s2.mem (hdrBase + 5) = brWRevBase hdrBase B ∧
      (∀ a, a ≠ hdrBase + 4 → a ≠ hdrBase + 5 → s2.mem a = s1.mem a) ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s2.regs r = x.regs r) := by
    let s2 : Data 30 := (((((((s1.set brT2 20).set brT2 (hdrBase + 20)).set brT0
      (hdrBase + 3 + 1)).write (hdrBase + 3 + 1) (hdrBase + 20)).set brT2 (hdrBase + 20 + B)).set
      brT0 (hdrBase + 3 + 1 + 1)).write (hdrBase + 3 + 1 + 1) (hdrBase + 20 + B))
    have hst : ExecWithin (B := .standard) width (ram[
        brT2 ← #20; brT2 ← brWork + brT2;
        brT0 ← brT0 + brOne; *brT0 ← brT2;
        brT2 ← brT2 + brBound; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s1 s2 7 := by
      wram_exec [hs1Keep brWork (Or.inr (by decide)), hW, hs10,
        hs1Keep brOne (Or.inl (by decide)), hC.hone, hs1Keep brBound (Or.inr (by decide)), hBnd]
    refine ⟨s2, hst, by change hdrBase + 3 + 1 + 1 = hdrBase + 5; omega, rfl,
      by simp only [s2, Data.set, Data.write, brVRevBase_eq,
           show hdrBase + 3 + 1 + 1 = hdrBase + 5 by omega,
           show hdrBase + 3 + 1 = hdrBase + 4 by omega,
           Function.update_of_ne (by omega : hdrBase + 4 ≠ hdrBase + 5), Function.update_self],
      by simp only [s2, Data.set, Data.write, brWRevBase_eq,
           show hdrBase + 3 + 1 + 1 = hdrBase + 5 by omega, Function.update_self],
      fun a h4 h5 ↦ by
        simp only [s2, Data.set, Data.write,
          show hdrBase + 3 + 1 + 1 = hdrBase + 5 by omega,
          show hdrBase + 3 + 1 = hdrBase + 4 by omega,
          Function.update_of_ne h5, Function.update_of_ne h4],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        simp only [s2, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h2]
        exact hs1Keep r hr⟩
  obtain ⟨s2, hs2, hs20, hs22, hs2m4, hs2m5, hs2keep, hs2Keep⟩ := hs2_ex
  have hF_7a : Fits width (hdrBase + 5 + 2) := hF_off 7 (by omega)
  have hF_8a : Fits width (hdrBase + 5 + 2 + 1) := hF_off 8 (by omega)
  have hs3_ex : ∃ s3, ExecWithin (B := .standard) width (ram[
      brT3 ← brBound + brBound; brT2 ← brT2 + brT3;
      brT0 ← brT0 + brTwo; *brT0 ← brT2;
      brT2 ← brT2 + brT3; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s2 s3 7 ∧
      s3.regs brT0 = hdrBase + 8 ∧ s3.regs brT2 = hdrBase + 20 + 5 * B ∧
      s3.regs brT3 = 2 * B ∧
      s3.mem (hdrBase + 7) = brTop2Base hdrBase B ∧ s3.mem (hdrBase + 8) = brPos1Base hdrBase B ∧
      (∀ a, a ≠ hdrBase + 7 → a ≠ hdrBase + 8 → s3.mem a = s2.mem a) ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s3.regs r = x.regs r) := by
    let s3 : Data 30 := (((((((s2.set brT3 (B + B)).set brT2 (hdrBase + 20 + B + (B + B))).set
      brT0 (hdrBase + 5 + 2)).write (hdrBase + 5 + 2) (hdrBase + 20 + B + (B + B))).set brT2
      (hdrBase + 20 + B + (B + B) + (B + B))).set brT0 (hdrBase + 5 + 2 + 1)).write
      (hdrBase + 5 + 2 + 1) (hdrBase + 20 + B + (B + B) + (B + B)))
    have hst : ExecWithin (B := .standard) width (ram[
        brT3 ← brBound + brBound; brT2 ← brT2 + brT3;
        brT0 ← brT0 + brTwo; *brT0 ← brT2;
        brT2 ← brT2 + brT3; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s2 s3 7 := by
      wram_exec [hs2Keep brBound (Or.inr (by decide)), hBnd, hs22, hs20,
        hs2Keep brTwo (Or.inl (by decide)), hC.htwo, hs2Keep brOne (Or.inl (by decide)), hC.hone]
    refine ⟨s3, hst, by change hdrBase + 5 + 2 + 1 = hdrBase + 8; omega,
      by change hdrBase + 20 + B + (B + B) + (B + B) = hdrBase + 20 + 5 * B; omega,
      by change B + B = 2 * B; omega,
      by simp only [s3, Data.set, Data.write, brTop2Base_eq,
           show hdrBase + 5 + 2 + 1 = hdrBase + 8 by omega,
           show hdrBase + 5 + 2 = hdrBase + 7 by omega,
           Function.update_of_ne (by omega : hdrBase + 7 ≠ hdrBase + 8), Function.update_self]
         omega,
      by simp only [s3, Data.set, Data.write, brPos1Base_eq,
           show hdrBase + 5 + 2 + 1 = hdrBase + 8 by omega, Function.update_self]; omega,
      fun a h7 h8 ↦ by
        simp only [s3, Data.set, Data.write,
          show hdrBase + 5 + 2 + 1 = hdrBase + 8 by omega,
          show hdrBase + 5 + 2 = hdrBase + 7 by omega,
          Function.update_of_ne h8, Function.update_of_ne h7],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        have h3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
        simp only [s3, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h2,
          Function.update_of_ne h3]
        exact hs2Keep r hr⟩
  obtain ⟨s3, hs3, hs30, hs32, hs33, hs3m7, hs3m8, hs3keep, hs3Keep⟩ := hs3_ex
  have hF_3B' : Fits width (2 * B + B) := hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_8B : Fits width (hdrBase + 20 + 5 * B + (2 * B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_11B : Fits width (hdrBase + 20 + 5 * B + (2 * B + B) + (2 * B + B)) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_9a : Fits width (hdrBase + 8 + 1) := hF_off 9 (by omega)
  have hF_10a : Fits width (hdrBase + 8 + 1 + 1) := hF_off 10 (by omega)
  have hs4_ex : ∃ s4, ExecWithin (B := .standard) width (ram[
      brT4 ← brT3 + brBound; brT2 ← brT2 + brT4;
      brT0 ← brT0 + brOne; *brT0 ← brT2;
      brT2 ← brT2 + brT4; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s3 s4 7 ∧
      s4.regs brT0 = hdrBase + 10 ∧ s4.regs brT2 = hdrBase + 20 + 11 * B ∧
      s4.mem (hdrBase + 9) = brPos2Base hdrBase B ∧ s4.mem (hdrBase + 10) = brOptBase hdrBase B ∧
      (∀ a, a ≠ hdrBase + 9 → a ≠ hdrBase + 10 → s4.mem a = s3.mem a) ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s4.regs r = x.regs r) := by
    let s4 : Data 30 := (((((((s3.set brT4 (2 * B + B)).set brT2
      (hdrBase + 20 + 5 * B + (2 * B + B))).set brT0 (hdrBase + 8 + 1)).write (hdrBase + 8 + 1)
      (hdrBase + 20 + 5 * B + (2 * B + B))).set brT2
      (hdrBase + 20 + 5 * B + (2 * B + B) + (2 * B + B))).set brT0 (hdrBase + 8 + 1 + 1)).write
      (hdrBase + 8 + 1 + 1) (hdrBase + 20 + 5 * B + (2 * B + B) + (2 * B + B)))
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← brT3 + brBound; brT2 ← brT2 + brT4;
        brT0 ← brT0 + brOne; *brT0 ← brT2;
        brT2 ← brT2 + brT4; brT0 ← brT0 + brOne; *brT0 ← brT2 ]) s3 s4 7 := by
      wram_exec [hs33, hs3Keep brBound (Or.inr (by decide)), hBnd, hs32, hs30,
        hs3Keep brOne (Or.inl (by decide)), hC.hone]
    refine ⟨s4, hst, by change hdrBase + 8 + 1 + 1 = hdrBase + 10; omega,
      by change hdrBase + 20 + 5 * B + (2 * B + B) + (2 * B + B) = hdrBase + 20 + 11 * B; omega,
      by simp only [s4, Data.set, Data.write, brPos2Base_eq,
           show hdrBase + 8 + 1 + 1 = hdrBase + 10 by omega,
           show hdrBase + 8 + 1 = hdrBase + 9 by omega,
           Function.update_of_ne (by omega : hdrBase + 9 ≠ hdrBase + 10), Function.update_self]
         omega,
      by simp only [s4, Data.set, Data.write, brOptBase_eq,
           show hdrBase + 8 + 1 + 1 = hdrBase + 10 by omega, Function.update_self]; omega,
      fun a h9 h10 ↦ by
        simp only [s4, Data.set, Data.write,
          show hdrBase + 8 + 1 + 1 = hdrBase + 10 by omega,
          show hdrBase + 8 + 1 = hdrBase + 9 by omega,
          Function.update_of_ne h10, Function.update_of_ne h9],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
        simp only [s4, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h2,
          Function.update_of_ne h4]
        exact hs3Keep r hr⟩
  obtain ⟨s4, hs4, hs40, hs42, hs4m9, hs4m10, hs4keep, hs4Keep⟩ := hs4_ex
  have hF_12B : Fits width (hdrBase + 20 + 11 * B + B) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_pow' : Fits width (hdrBase + 20 + 11 * B + B + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_13Ba : Fits width (hdrBase + 20 + 11 * B + B + 1 + B) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_13Bb : Fits width (hdrBase + 20 + 11 * B + B + 1 + B + 1) :=
    hFit.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hF_11a : Fits width (hdrBase + 10 + 1) := hF_off 11 (by omega)
  have hs5_ex : ∃ s5, ExecWithin (B := .standard) width (ram[
      brT2 ← brT2 + brBound; brT2 ← brT2 + brOne;
      brT0 ← brT0 + brOne; *brT0 ← brT2; *brT2 ← brOne;
      brT2 ← brT2 + brBound; brT2 ← brT2 + brOne ]) s4 s5 7 ∧
      s5.regs brT0 = hdrBase + 11 ∧ s5.regs brT2 = brTop1Base hdrBase B ∧
      s5.mem (hdrBase + 11) = brPowBase hdrBase B ∧ s5.mem (brPowBase hdrBase B) = 1 ∧
      (∀ a, a ≠ hdrBase + 11 → a ≠ brPowBase hdrBase B → s5.mem a = s4.mem a) ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s5.regs r = x.regs r) := by
    let s5 : Data 30 := (((((((s4.set brT2 (hdrBase + 20 + 11 * B + B)).set brT2
      (hdrBase + 20 + 11 * B + B + 1)).set brT0 (hdrBase + 10 + 1)).write (hdrBase + 10 + 1)
      (hdrBase + 20 + 11 * B + B + 1)).write (hdrBase + 20 + 11 * B + B + 1) 1).set brT2
      (hdrBase + 20 + 11 * B + B + 1 + B)).set brT2 (hdrBase + 20 + 11 * B + B + 1 + B + 1))
    have hst : ExecWithin (B := .standard) width (ram[
        brT2 ← brT2 + brBound; brT2 ← brT2 + brOne;
        brT0 ← brT0 + brOne; *brT0 ← brT2; *brT2 ← brOne;
        brT2 ← brT2 + brBound; brT2 ← brT2 + brOne ]) s4 s5 7 := by
      wram_exec [hs42, hs4Keep brBound (Or.inr (by decide)), hBnd,
        hs4Keep brOne (Or.inl (by decide)), hC.hone, hs40]
    refine ⟨s5, hst, by change hdrBase + 10 + 1 = hdrBase + 11; omega,
      by change hdrBase + 20 + 11 * B + B + 1 + B + 1 = brTop1Base hdrBase B
         simp only [brTop1Base_eq]; omega,
      by simp only [s5, Data.set, Data.write, brPowBase_eq,
           show hdrBase + 20 + 11 * B + B + 1 = hdrBase + 21 + 12 * B by omega,
           show hdrBase + 10 + 1 = hdrBase + 11 by omega,
           Function.update_of_ne (by omega : hdrBase + 11 ≠ hdrBase + 21 + 12 * B),
           Function.update_self],
      by simp only [s5, Data.set, Data.write, brPowBase_eq,
           show hdrBase + 20 + 11 * B + B + 1 = hdrBase + 21 + 12 * B by omega,
           Function.update_self],
      fun a h11 hp ↦ by
        simp only [s5, Data.set, Data.write,
          show hdrBase + 20 + 11 * B + B + 1 =
            brPowBase hdrBase B by simp only [brPowBase_eq]; omega,
          show hdrBase + 10 + 1 = hdrBase + 11 by omega,
          Function.update_of_ne hp, Function.update_of_ne h11],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        simp only [s5, Data.set, Data.write, Function.update_of_ne h2, Function.update_of_ne h0]
        exact hs4Keep r hr⟩
  obtain ⟨s5, hs5, hs50, hs52, hs5m11, hs5mpow, hs5keep, hs5Keep⟩ := hs5_ex
  have hF_12a : Fits width (hdrBase + 11 + 1) := hF_off 12 (by omega)
  have hs6_ex : ∃ s6, ExecWithin (B := .standard) width (ram[
      brT5 ← #6; brT5 ← brWork + brT5; *brT5 ← brT2;
      brT1 ← brA + brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ]) s5 s6 6 ∧
      s6.regs brT0 = hdrBase + 12 ∧
      s6.mem (hdrBase + 6) = brTop1Base hdrBase B ∧ s6.mem (hdrBase + 12) = vBlkBase + B ∧
      (∀ a, a ≠ hdrBase + 6 → a ≠ hdrBase + 12 → s6.mem a = s5.mem a) ∧
      (∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → s6.regs r = x.regs r) := by
    let s6 : Data 30 := ((((((s5.set brT5 6).set brT5 (hdrBase + 6)).write (hdrBase + 6)
      (brTop1Base hdrBase B)).set brT1 (vBlkBase + B)).set brT0 (hdrBase + 11 + 1)).write
      (hdrBase + 11 + 1) (vBlkBase + B))
    have hst : ExecWithin (B := .standard) width (ram[
        brT5 ← #6; brT5 ← brWork + brT5; *brT5 ← brT2;
        brT1 ← brA + brBound; brT0 ← brT0 + brOne; *brT0 ← brT1 ]) s5 s6 6 := by
      wram_exec [hs5Keep brWork (Or.inr (by decide)), hW, hs52,
        hs5Keep brA (Or.inl (by decide)), hA, hs5Keep brBound (Or.inr (by decide)), hBnd,
        hs50, hs5Keep brOne (Or.inl (by decide)), hC.hone]
    refine ⟨s6, hst, by change hdrBase + 11 + 1 = hdrBase + 12; omega,
      by simp only [s6, Data.set, Data.write,
           show hdrBase + 11 + 1 = hdrBase + 12 by omega,
           Function.update_of_ne (by omega : hdrBase + 6 ≠ hdrBase + 12), Function.update_self],
      by simp only [s6, Data.set, Data.write,
           show hdrBase + 11 + 1 = hdrBase + 12 by omega, Function.update_self],
      fun a h6 h12 ↦ by
        simp only [s6, Data.set, Data.write,
          show hdrBase + 11 + 1 = hdrBase + 12 by omega,
          Function.update_of_ne h12, Function.update_of_ne h6],
      fun r hr ↦ by
        have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
        have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
        simp only [s6, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h1,
          Function.update_of_ne h5]
        exact hs5Keep r hr⟩
  obtain ⟨s6, hs6, hs60, hs6m6, hs6m12, hs6keep, hs6Keep⟩ := hs6_ex
  have hF_13a : Fits width (hdrBase + 12 + 1) := hF_off 13 (by omega)
  let y : Data 30 := (((((s6.set brT0 (hdrBase + 12 + 1)).write (hdrBase + 12 + 1) wBlkBase).set
    brT5 19).set brT5 (hdrBase + 19)).write (hdrBase + 19) 0)
  have hs7 : ExecWithin (B := .standard) width (ram[
      brT0 ← brT0 + brOne; *brT0 ← brB;
      brT5 ← #19; brT5 ← brWork + brT5; *brT5 ← brZero ]) s6 y 5 := by
    wram_exec [hs60, hs6Keep brOne (Or.inl (by decide)), hC.hone,
      hs6Keep brB (Or.inl (by decide)), hB, hs6Keep brWork (Or.inr (by decide)), hW,
      hs6Keep brZero (Or.inl (by decide)), hC.hzero]
  have hykeep : ∀ a, a ≠ hdrBase + 13 → a ≠ hdrBase + 19 → y.mem a = s6.mem a := fun a h13 h19 ↦ by
    simp only [y, Data.set, Data.write, show hdrBase + 12 + 1 = hdrBase + 13 by omega,
      Function.update_of_ne h19, Function.update_of_ne h13]
  have hExec : ExecWithin width brBlockInitHdrCode x y (10 + (7 + (7 + (7 + (7 + (6 + 5)))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))
  have hyKeep : ∀ r : Fin 30, r.1 < 10 ∨ 18 ≤ r.1 → y.regs r = x.regs r := fun r hr ↦ by
    have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
    have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
    simp only [y, Data.set, Data.write, Function.update_of_ne h5, Function.update_of_ne h0]
    exact hs6Keep r hr
  refine ⟨y, hExec.mono (by omega), fun a ha1 ha2 ↦ ?_,
    by simp only [y, Data.set, Data.write, Function.update_self],
    by rw [hykeep _ (by simp only [brPowBase_eq]; omega) (by simp only [brPowBase_eq]; omega),
         hs6keep _ (by simp only [brPowBase_eq]; omega)
           (by simp only [brPowBase_eq]; omega)]; exact hs5mpow,
    fun a ha ↦ ?_,
    ⟨(hyKeep brZero (Or.inl (by decide))).trans hC.hzero,
     (hyKeep brOne (Or.inl (by decide))).trans hC.hone,
     (hyKeep brTwo (Or.inl (by decide))).trans hC.htwo⟩, hyKeep⟩
  · have hd : a - hdrBase < 14 := by omega
    have ha_eq : a = hdrBase + (a - hdrBase) := by omega
    rw [ha_eq]
    generalize a - hdrBase = d at hd ⊢
    simp only [Nat.add_sub_cancel_left]
    match d, hd with
    | 0, _ =>
      rw [Nat.add_zero, hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega), hs2keep _ (by omega) (by omega)]; exact hs1m0
    | 1, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega), hs2keep _ (by omega) (by omega)]; exact hs1m1
    | 2, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega), hs2keep _ (by omega) (by omega)]; exact hs1m2
    | 3, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega), hs2keep _ (by omega) (by omega)]; exact hs1m3
    | 4, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega)]; exact hs2m4
    | 5, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega),
        hs3keep _ (by omega) (by omega)]; exact hs2m5
    | 6, _ => rw [hykeep _ (by omega) (by omega)]; exact hs6m6
    | 7, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega)]
      exact hs3m7
    | 8, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega), hs4keep _ (by omega) (by omega)]
      exact hs3m8
    | 9, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega)]; exact hs4m9
    | 10, _ =>
      rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega),
        hs5keep _ (by omega) (by simp only [brPowBase_eq]; omega)]; exact hs4m10
    | 11, _ => rw [hykeep _ (by omega) (by omega), hs6keep _ (by omega) (by omega)]; exact hs5m11
    | 12, _ => rw [hykeep _ (by omega) (by omega)]; exact hs6m12
    | 13, _ =>
      simp only [y, Data.set, Data.write, show hdrBase + 12 + 1 = hdrBase + 13 by omega,
        Function.update_of_ne (by omega : hdrBase + 13 ≠ hdrBase + 19), Function.update_self]
    | _ + 14, h => omega
  · rw [hykeep a (fun h ↦ ha (h ▸ hS_hdr 13 (by omega)))
        (fun h ↦ ha (h ▸ hS_hdr 19 (by omega))),
      hs6keep a (fun h ↦ ha (h ▸ hS_hdr 6 (by omega)))
        (fun h ↦ ha (h ▸ hS_hdr 12 (by omega))),
      hs5keep a (fun h ↦ ha (h ▸ hS_hdr 11 (by omega)))
        (fun h ↦ ha (Finset.mem_union_right _ (by simpa using h))),
      hs4keep a (fun h ↦ ha (h ▸ hS_hdr 9 (by omega)))
        (fun h ↦ ha (h ▸ hS_hdr 10 (by omega))),
      hs3keep a (fun h ↦ ha (h ▸ hS_hdr 7 (by omega)))
        (fun h ↦ ha (h ▸ hS_hdr 8 (by omega))),
      hs2keep a (fun h ↦ ha (h ▸ hS_hdr 4 (by omega)))
        (fun h ↦ ha (h ▸ hS_hdr 5 (by omega)))]
    exact hs1Mod a ha

end Papers.arxiv_2304_05270
