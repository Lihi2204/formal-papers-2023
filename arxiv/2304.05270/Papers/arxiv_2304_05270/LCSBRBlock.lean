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
public import Papers.arxiv_2304_05270.LCSBRTwoPtr
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 4 Word-RAM `2B × 2B` Block Solver (`O(B^2 log B)`)

Combines the seaweed combing kernels (`LCSBRKernels`), doubling-stride monotone minima engine
(`LCSBRMonge`), and two-pointer evaluator (`LCSBRTwoPtr`) to solve `LCS-BR` on any pair of blocks
`(vBlk, wBlk)` of lengths `B ≤ |vBlk|, |wBlk| ≤ 2 * B` in `O(B^2 * (log B + 1))` Word-RAM
instructions for Theorem 5 (`thm:lcs_b`, `main.tex:516-529`) of Adamson, Kosche, Koß, Manea, and
Siemer (`arXiv:2304.05270`).

## Main definitions

* `brBlockSolveCode`: full `O(B^2 * (log B + 1))` block-pair solver updating
  `brAns ← max brAns (lcsBRLength vBlk wBlk B)`.

## Main results

* `exec_brBlockSolve`: exact `O(B^2 * (Nat.log 2 B + 1))` certificate for `brBlockSolveCode`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM
open Cslib.Algorithms.Lean.EditDistance

/-- Register preservation helper for scratch writes (`a < 18`) and caller registers (`r ≥ 18`). -/
private theorem blk_set_hi {d : Data 30} {a r : Fin 30} {v : ℕ}
    (hr : 18 ≤ r.1) (ha : a.1 < 18) : (d.set a v).regs r = d.regs r :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Memory writes preserve all register values. -/
private theorem blk_write_regs (d : Data 30) (a v : ℕ) : (d.write a v).regs = d.regs := rfl

/-! ## Subroutine 3: Full `O(B^2 * (log B + 1))` Block Solver (`brBlockSolveCode`) -/

/-- Setup phase of `brBlockSolveCode`: initializes header, copies `vTop.reverse` and `wBlk.reverse`,
computes all `B + 1` seaweed rows of `(vTop.reverse, wBlk.reverse)`, initializes `top2`, and builds
the `pow2` table when `0 < Q`. -/
private def brBlockSetupCode : Code .standard 30 :=
  .seq brBlockInitHdrCode
    (.seq (ram[ brT4 ← #4; brT4 ← brWork + brT4; brB ← *brT4; brC ← brBound ])
      (.seq brCopyRevCode
        (.seq (ram[
            brT4 ← #13; brT4 ← brWork + brT4; brA ← *brT4;
            brT4 ← #5; brT4 ← brWork + brT4; brB ← *brT4;
            brT4 ← brWork + brTwo; brC ← *brT4 ])
          (.seq brCopyRevCode
            (.seq (ram[
                brT4 ← #4; brT4 ← brWork + brT4; brG ← *brT4;
                brT4 ← #5; brT4 ← brWork + brT4; brE ← *brT4;
                brT6 ← *brWork ])
              (.seq (ram[
                  brT4 ← brWork + brTwo; brF ← *brT4;
                  brT4 ← #6; brT4 ← brWork + brT4; brA ← *brT4 ])
                (.seq brSeaweedAllRowsCode
                  (.seq (ram[ brT4 ← #14; brT4 ← brWork + brT4; *brT4 ← brA ])
                    (.seq (ram[
                        brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
                        brT4 ← brWork + brOne; brB ← *brT4;
                        brT4 ← brWork + brTwo; brC ← *brT4; brT0 ← #0 ])
                      (.seq (.loop (.lt brT0 brC)
                          (ram[
                            brT1 ← brB + brT0; brT2 ← brA + brT0; *brT2 ← brT1;
                            brT0 ← brT0 + brOne ]))
                        (.seq (ram[ brT4 ← #3; brT4 ← brWork + brT4; brB ← *brT4 ])
                          (.branch (.lt brZero brB)
                            (.seq (ram[ brT4 ← #11; brT4 ← brWork + brT4; brA ← *brT4 ])
                              (.seq brPow2TabCode
                                (ram[ brT4 ← #19; brT4 ← brWork + brT4; *brT4 ← brG ])))
                            (ram[ brT4 ← brZero ])))))))))))))

/-- One row `p → p + 1` (`0 ≤ p ≤ P`) of `brBlockSolveCode`: builds `pos1` and `pos2`, runs
`brMonotoneMinCode` and `brTwoPtrEvalCode`, and advances `curTop1Base` and `top2` when `p < P`. -/
private def brBlockRowStepCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #8; brT4 ← brWork + brT4; brB ← *brT4;
      brC ← *brWork; brT4 ← brWork + brTwo; brD ← *brT4 ])
    (.seq brInvPosCode
      (.seq (ram[
          brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
          brT4 ← #9; brT4 ← brWork + brT4; brB ← *brT4;
          brT4 ← brWork + brOne; brC ← *brT4;
          brT4 ← brWork + brTwo; brD ← *brT4 ])
        (.seq brInvPosCode
          (.seq brMonotoneMinCode
            (.seq brTwoPtrEvalCode
              (.seq (ram[
                  brT4 ← #15; brT4 ← brWork + brT4; brT0 ← *brT4;
                  brT4 ← brWork + brOne; brT1 ← *brT4 ])
                (.seq (.branch (.lt brT0 brT1)
                    (.seq (ram[
                        brT4 ← #14; brT4 ← brWork + brT4; brT2 ← *brT4;
                        brT5 ← brWork + brTwo; brF ← *brT5;
                        brT2 ← brT2 - brF; *brT4 ← brT2 ])
                      (.seq (ram[
                          brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4; brB ← brA;
                          brT4 ← #12; brT4 ← brWork + brT4; brT5 ← *brT4;
                          brT5 ← brT5 + brT0; brC ← *brT5 ])
                        (.seq (ram[
                            brD ← brT1 - brOne; brD ← brD - brT0;
                            brT4 ← #13; brT4 ← brWork + brT4; brE ← *brT4 ])
                          brSeaweedRowStepCode)))
                    (ram[ brT4 ← brZero ]))
                  (.seq (ram[
                      brT4 ← #15; brT4 ← brWork + brT4; brT0 ← *brT4;
                      brT0 ← brT0 + brOne; *brT4 ← brT0 ])
                    (ram[ brT4 ← brWork + brOne; brT1 ← *brT4; brT1 ← brT1 + brOne ])))))))))

/-- Full `O(B^2 * (Nat.log 2 B + 1))` Word-RAM solver for any block pair `(vBlk, wBlk)` of
lengths `B ≤ |vBlk|, |wBlk| ≤ 2 * B` (`brA = vBlkBase`, `brB = wBlkBase`, `brC = |vBlk|`,
`brD = |wBlk|`, `brBound = B`, `brWork = hdrBase`, `brAns = runningMax`). -/
public def brBlockSolveCode : Code .standard 30 :=
  .seq brBlockSetupCode
    (.seq (ram[ brT4 ← #15; brT4 ← brWork + brT4; *brT4 ← brZero; brT0 ← #0 ])
      (.seq (ram[ brT4 ← brWork + brOne; brT1 ← *brT4; brT1 ← brT1 + brOne ])
        (.loop (.lt brT0 brT1) brBlockRowStepCode)))

/-- Execution certificate for `brBlockSetupCode`. -/
private theorem exec_brBlockSetup {hdrBase vBlkBase wBlkBase B width : ℕ}
    {vBlk wBlk : List ℕ} {x : Data 30}
    (hB1 : 1 ≤ B) (hVlo : B ≤ vBlk.length) (hVhi : vBlk.length ≤ 2 * B)
    (hWlo : B ≤ wBlk.length) (hWhi : wBlk.length ≤ 2 * B)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hBnd : x.regs brBound = B)
    (hA : x.regs brA = vBlkBase) (hB : x.regs brB = wBlkBase)
    (hCreg : x.regs brC = vBlk.length) (hDreg : x.regs brD = wBlk.length)
    (hMemV : ∀ i (hi : i < vBlk.length), x.mem (vBlkBase + i) = vBlk[i]'hi)
    (hMemW : ∀ j (hj : j < wBlk.length), x.mem (wBlkBase + j) = wBlk[j]'hj)
    (hDisjV : vBlkBase + vBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ vBlkBase)
    (hDisjW : wBlkBase + wBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ wBlkBase)
    (hFitV : ∀ c ∈ vBlk, Fits width c) (hFitW : ∀ c ∈ wBlk, Fits width c)
    (hFit : Fits width (max (max (vBlkBase + vBlk.length + 4) (wBlkBase + wBlk.length + 4))
      (hdrBase + brBlockWorkSize B + 4 * B + 16))) :
    let vTop := vBlk.take B
    let vBot := vBlk.drop B
    let K := wBlk.length
    let Q := K - B
    ∃ y, ExecWithin width brBlockSetupCode x y (32 * (B * B) + 90 * B + 130) ∧
      BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk y.mem ∧
      (∀ r ≤ B, ∀ j < K, y.mem (brTop1Base hdrBase B + r * K + j) =
        seaweedTop vTop.reverse wBlk.reverse r j) ∧
      y.mem (hdrBase + 14) = brTop1Base hdrBase B + B * K ∧
      (∀ j < K, y.mem (brTop2Base hdrBase B + j) = seaweedTop vBot wBlk 0 j) ∧
      (∀ t ≤ Nat.log 2 Q, y.mem (brPowBase hdrBase B + t) = 2 ^ t) ∧
      Modifies (Block.mk hdrBase (brBlockWorkSize B)).footprint x.mem y.mem ∧
      BrConstEnv y ∧ (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set vTop := vBlk.take B; set vBot := vBlk.drop B
  set L_v := vBlk.length; set K := wBlk.length; set P := L_v - B; set Q := K - B
  have hvTopLen : vTop.length = B := List.length_take_of_le hVlo
  have hvBotLen : vBot.length = P := List.length_drop
  set WBlk := (Block.mk hdrBase (brBlockWorkSize B)).footprint
  have hFitW0 : Fits width (hdrBase + brBlockWorkSize B + 8) :=
    hFit.of_le (le_trans (by omega) (le_max_right _ _))
  have hMod_sub : ∀ {a len}, hdrBase ≤ a → a + len ≤ hdrBase + brBlockWorkSize B →
      ∀ x1 x2, Modifies (Block.mk a len).footprint x1 x2 → Modifies WBlk x1 x2 :=
    fun ha hlen _ _ hM z hz ↦ hM z fun hzm ↦ hz (by
      simp only [WBlk, Block.mem_footprint, Block.Owns] at hzm ⊢; omega)
  obtain ⟨s1, hs1, hs1hdr, hs1m19, hs1mpow, hs1Mod0, hs1C, hs1Keep⟩ :=
    exec_brBlockInitHdr hVlo hVhi hWlo hWhi hC hW hBnd hA hB hCreg hDreg
      (hFit.of_le (le_trans (le_trans (by omega) (le_max_left _ _)) (le_max_left _ _))) hFitW0
  have hs1Mod : Modifies WBlk x.mem s1.mem := fun z hz ↦ hs1Mod0 z fun hzm ↦ hz (by
    simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint, Block.Owns,
      brPowBase_eq, brBlockWorkSize_eq, WBlk] at hzm ⊢; rcases hzm with h | h <;> omega)
  have hF4 : Fits width 4 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh4 : Fits width (hdrBase + 4) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFvrev : Fits width (brVRevBase hdrBase) :=
    hFitW0.of_le (by simp only [brVRevBase_eq, brBlockWorkSize_eq]; omega)
  have hs1m : ∀ c < 14, s1.mem (hdrBase + c) = match c with
      | 0 => B | 1 => P | 2 => K | 3 => Q
      | 4 => brVRevBase hdrBase | 5 => brWRevBase hdrBase B
      | 6 => brTop1Base hdrBase B | 7 => brTop2Base hdrBase B
      | 8 => brPos1Base hdrBase B | 9 => brPos2Base hdrBase B
      | 10 => brOptBase hdrBase B | 11 => brPowBase hdrBase B
      | 12 => vBlkBase + B | _ => wBlkBase := fun c hc ↦ by
    have h := hs1hdr (hdrBase + c) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h; exact h
  let s2 : Data 30 := ((((s1.set brT4 4).set brT4 (hdrBase + 4)).set brB
    (brVRevBase hdrBase)).set brC B)
  have hs2 : ExecWithin (B := .standard) width
      (ram[ brT4 ← #4; brT4 ← brWork + brT4; brB ← *brT4; brC ← brBound ]) s1 s2 4 := by
    wram_exec [hs1Keep brWork (Or.inr (by decide)), hW, hs1m 4 (by omega),
      hs1Keep brBound (Or.inr (by decide)), hBnd]
  have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2]
    repeat rw [blk_set_hi hr (by decide)]
    exact hs1Keep r (Or.inr hr)
  obtain ⟨s3, hs3, hs3vrev, hs3Mod0, hs3C, hs3Keep⟩ := exec_brCopyRev (x := s2) (l := vTop)
    ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩
    (show s2.regs brA = vBlkBase from (hs1Keep brA (Or.inl (by decide))).trans hA)
    (show s2.regs brB = brVRevBase hdrBase from rfl)
    (show s2.regs brC = vTop.length from hvTopLen.symm)
    (fun i hi ↦ by
      have hiB : i < B := by omega
      change s1.mem (vBlkBase + i) = _
      rw [hs1Mod _ (by simp only [WBlk, Block.mem_footprint, Block.Owns]; omega),
        hMemV i (by omega)]
      simp [vTop])
    (by simp only [brBlockWorkSize_eq] at hDisjV; simp only [brVRevBase_eq]; rw [hvTopLen]; omega)
    (hFit.of_le (by
      rw [hvTopLen]; simp only [brVRevBase_eq, brBlockWorkSize_eq]
      clear * - hVlo hVhi hWhi; omega))
    (fun c hc ↦ hFitV c (List.mem_of_mem_take hc))
  have hs3Mod : Modifies WBlk x.mem s3.mem := fun z hz ↦
    (hMod_sub (by simp only [brVRevBase_eq]; omega)
      (by rw [hvTopLen]; simp only [brVRevBase_eq, brBlockWorkSize_eq]; omega)
      _ _ hs3Mod0 z hz).trans (hs1Mod z hz)
  have hs3hdr : ∀ a < hdrBase + 20, s3.mem a = s1.mem a := fun a ha ↦
    hs3Mod0 a (by simp only [Block.mem_footprint, Block.Owns, brVRevBase_eq]; omega)
  have hF13 : Fits width 13 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh13 : Fits width (hdrBase + 13) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFwB : Fits width wBlkBase :=
    hFit.of_le (le_trans (le_trans (by omega) (le_max_right _ _)) (le_max_left _ _))
  have hF5 : Fits width 5 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh5 : Fits width (hdrBase + 5) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFwrev : Fits width (brWRevBase hdrBase B) :=
    hFitW0.of_le (by simp only [brWRevBase_eq, brBlockWorkSize_eq]; omega)
  have hFh2 : Fits width (hdrBase + 2) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFK : Fits width K := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s4 : Data 30 := ((((((((s3.set brT4 13).set brT4 (hdrBase + 13)).set brA wBlkBase).set
    brT4 5).set brT4 (hdrBase + 5)).set brB (brWRevBase hdrBase B)).set brT4 (hdrBase + 2)).set
    brC K)
  have hs4 : ExecWithin (B := .standard) width (ram[
      brT4 ← #13; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #5; brT4 ← brWork + brT4; brB ← *brT4;
      brT4 ← brWork + brTwo; brC ← *brT4 ]) s3 s4 8 := by
    wram_exec [hs3Keep brWork (Or.inr (by decide)), hs2Keep brWork (by decide), hW,
      (hs3hdr _ (by omega)).trans (hs1m 13 (by omega)),
      (hs3hdr _ (by omega)).trans (hs1m 5 (by omega)), hs3C.htwo,
      (hs3hdr _ (by omega)).trans (hs1m 2 (by omega))]
  have hs4Keep : ∀ r : Fin 30, 18 ≤ r.1 → s4.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s4]; repeat rw [blk_set_hi hr (by decide)]
    exact (hs3Keep r (Or.inr hr)).trans (hs2Keep r hr)
  obtain ⟨s5, hs5, hs5wrev, hs5Mod0, hs5C, hs5Keep⟩ := exec_brCopyRev (x := s4) (l := wBlk)
    ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩
    (show s4.regs brA = wBlkBase from rfl) (show s4.regs brB = brWRevBase hdrBase B from rfl)
    (show s4.regs brC = wBlk.length from rfl)
    (fun j hj ↦ (hs3Mod _ (by simp only [WBlk, Block.mem_footprint, Block.Owns]; omega)).trans
      (hMemW j hj))
    (by simp only [brBlockWorkSize_eq] at hDisjW; simp only [brWRevBase_eq]; omega)
    (hFit.of_le (by simp only [brWRevBase_eq, brBlockWorkSize_eq]; clear * - hWhi; omega)) hFitW
  have hs5Mod : Modifies WBlk x.mem s5.mem := fun z hz ↦
    (hMod_sub (by simp only [brWRevBase_eq]; omega)
      (by simp only [brWRevBase_eq, brBlockWorkSize_eq]; omega)
      _ _ hs5Mod0 z hz).trans (hs3Mod z hz)
  have hs5hdr : ∀ a < hdrBase + 20, s5.mem a = s1.mem a := fun a ha ↦
    (hs5Mod0 a (by simp only [Block.mem_footprint, Block.Owns, brWRevBase_eq]; omega)).trans
      (hs3hdr a ha)
  have hs5vrev : ∀ i (hi : i < vTop.reverse.length), s5.mem (brVRevBase hdrBase + i) =
      vTop.reverse[i]'hi := fun i hi ↦
    (hs5Mod0 _ (by
      simp only [Block.mem_footprint, Block.Owns, brVRevBase_eq, brWRevBase_eq]
      have : i < B := by simpa [hvTopLen] using hi
      omega)).trans (hs3vrev i hi)
  have hFB : Fits width B := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s6 : Data 30 := (((((((s5.set brT4 4).set brT4 (hdrBase + 4)).set brG
    (brVRevBase hdrBase)).set brT4 5).set brT4 (hdrBase + 5)).set brE
    (brWRevBase hdrBase B)).set brT6 B)
  have hs6 : ExecWithin (B := .standard) width (ram[
      brT4 ← #4; brT4 ← brWork + brT4; brG ← *brT4;
      brT4 ← #5; brT4 ← brWork + brT4; brE ← *brT4; brT6 ← *brWork ]) s5 s6 7 := by
    have hm0 : s5.mem hdrBase = B := by
      rw [← Nat.add_zero hdrBase, hs5hdr _ (by omega)]; exact hs1m 0 (by omega)
    wram_exec [hs5Keep brWork (Or.inr (by decide)), hs4Keep brWork (by decide), hW,
      (hs5hdr _ (by omega)).trans (hs1m 4 (by omega)),
      (hs5hdr _ (by omega)).trans (hs1m 5 (by omega)), hm0]
  have hs6Keep : ∀ r : Fin 30, 18 ≤ r.1 → s6.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s6]; repeat rw [blk_set_hi hr (by decide)]
    exact (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
  have hF6 : Fits width 6 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh6 : Fits width (hdrBase + 6) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFtop1 : Fits width (brTop1Base hdrBase B) :=
    hFitW0.of_le (by simp only [brTop1Base_eq, brBlockWorkSize_eq]; omega)
  let s7 : Data 30 := (((((s6.set brT4 (hdrBase + 2)).set brF K).set brT4 6).set brT4
    (hdrBase + 6)).set brA (brTop1Base hdrBase B))
  have hs7 : ExecWithin (B := .standard) width (ram[
      brT4 ← brWork + brTwo; brF ← *brT4;
      brT4 ← #6; brT4 ← brWork + brT4; brA ← *brT4 ]) s6 s7 5 := by
    have hm2 : s6.mem (hdrBase + 2) = K := (hs5hdr _ (by omega)).trans (hs1m 2 (by omega))
    have hm6 : s6.mem (hdrBase + 6) = brTop1Base hdrBase B :=
      (hs5hdr _ (by omega)).trans (hs1m 6 (by omega))
    wram_exec [hs6Keep brWork (by decide), hW, show s6.regs brTwo = 2 from hs5C.htwo, hm2, hm6]
  have hs7Keep : ∀ r : Fin 30, 18 ≤ r.1 → s7.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s7, s6]
    repeat rw [blk_set_hi hr (by decide)]
    exact (hs5Keep r (Or.inr hr)).trans (hs4Keep r hr)
  have hFitAllRows : Fits width (max (max (brVRevBase hdrBase + vTop.reverse.length)
      (brWRevBase hdrBase B + wBlk.reverse.length))
      (brTop1Base hdrBase B + (vTop.reverse.length + 2) * wBlk.reverse.length +
        vTop.reverse.length) + 4) := hFit.of_le (by
    rw [List.length_reverse, List.length_reverse, hvTopLen]
    have hmul : (B + 2) * wBlk.length ≤ (B + 2) * (2 * B) := Nat.mul_le_mul_left _ hWhi
    have hmul2 : (B + 2) * (2 * B) = 2 * B * B + 4 * B := by ring
    simp only [brVRevBase_eq, brWRevBase_eq, brTop1Base_eq, brBlockWorkSize_eq]
    exact le_trans (by clear * - hmul hmul2 hWhi; omega) (le_max_right _ _))
  obtain ⟨s8, hs8, hs8tbl, hs8A, hs8Mod0, hs8C, hs8Keep⟩ :=
    exec_brSeaweedAllRows (x := s7) (a := vTop.reverse) (b := wBlk.reverse)
      ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩
      (show s7.regs brG = brVRevBase hdrBase from rfl)
      (show s7.regs brE = brWRevBase hdrBase B from rfl)
      (show s7.regs brT6 = vTop.reverse.length from by rw [List.length_reverse, hvTopLen]; rfl)
      (show s7.regs brF = wBlk.reverse.length from by rw [List.length_reverse]; rfl)
      (show s7.regs brA = brTop1Base hdrBase B from rfl) hs5vrev hs5wrev
      (Or.inl (by rw [List.length_reverse, hvTopLen]; simp only [brVRevBase_eq,
        brTop1Base_eq]; omega))
      (Or.inl (by rw [List.length_reverse]; simp only [brWRevBase_eq, brTop1Base_eq]; omega))
      hFitAllRows (fun c hc ↦ hFitV c (List.mem_of_mem_take (List.mem_reverse.mp hc)))
      (fun c hc ↦ hFitW c (List.mem_reverse.mp hc))
  have htop1_len : (vTop.reverse.length + 1) * wBlk.reverse.length ≤ 2 * B * B + 2 * B := by
    rw [List.length_reverse, List.length_reverse, hvTopLen]
    have h1 : (B + 1) * wBlk.length ≤ (B + 1) * (2 * B) := Nat.mul_le_mul_left _ hWhi
    have h2 : (B + 1) * (2 * B) = 2 * B * B + 2 * B := by ring
    clear * - h1 h2; omega
  have hs8Mod : Modifies WBlk x.mem s8.mem := fun z hz ↦
    (hMod_sub (by simp only [brTop1Base_eq]; omega)
      (by
        simp only [brTop1Base_eq, brBlockWorkSize_eq]
        clear * - htop1_len; omega) _ _ hs8Mod0 z hz).trans
      (hs5Mod z hz)
  have hs8hdr : ∀ a < brTop1Base hdrBase B, s8.mem a = s5.mem a := fun a ha ↦
    hs8Mod0 a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hF14 : Fits width 14 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh14 : Fits width (hdrBase + 14) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFtop1End : Fits width (brTop1Base hdrBase B + B * K) :=
    hFitW0.of_le (by
      have h1 : B * K ≤ 2 * B * B := by
        have := Nat.mul_le_mul_left B hWhi; rw [show B * (2 * B) = 2 * B * B by ring] at this
        exact this
      simp only [brTop1Base_eq, brBlockWorkSize_eq]; clear * - h1; omega)
  let s9 : Data 30 := (((s8.set brT4 14).set brT4 (hdrBase + 14)).write (hdrBase + 14)
    (brTop1Base hdrBase B + B * K))
  have hs9 : ExecWithin (B := .standard) width
      (ram[ brT4 ← #14; brT4 ← brWork + brT4; *brT4 ← brA ]) s8 s9 3 := by
    wram_exec [hs8Keep brWork (by decide), hs7Keep brWork (by decide), hW,
      by simpa [List.length_reverse, hvTopLen] using hs8A]
  have hs9Keep : ∀ r : Fin 30, 18 ≤ r.1 → s9.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s9]; repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
    exact (hs8Keep r hr).trans (hs7Keep r hr)
  have hs9Mod : Modifies WBlk x.mem s9.mem := fun z hz ↦ by
    change Function.update s8.mem (hdrBase + 14) _ z = x.mem z
    rw [Function.update_of_ne (fun h ↦ hz (by
      rw [h]; simp only [WBlk, Block.mem_footprint, Block.Owns, brBlockWorkSize_eq]; omega))]
    exact hs8Mod z hz
  have hF7 : Fits width 7 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh7 : Fits width (hdrBase + 7) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFtop2 : Fits width (brTop2Base hdrBase B) :=
    hFitW0.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
  have hFh1 : Fits width (hdrBase + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hs9hdr : ∀ a < hdrBase + 20, a ≠ hdrBase + 14 → s9.mem a = s1.mem a := fun a ha hne ↦ by
    change Function.update s8.mem (hdrBase + 14) _ a = s1.mem a
    rw [Function.update_of_ne hne, hs8hdr a (by simp only [brTop1Base_eq]; omega), hs5hdr a ha]
  let s10 : Data 30 := ((((((((s9.set brT4 7).set brT4 (hdrBase + 7)).set brA
    (brTop2Base hdrBase B)).set brT4 (hdrBase + 1)).set brB P).set brT4 (hdrBase + 2)).set brC
    K).set brT0 0)
  have hs10 : ExecWithin (B := .standard) width (ram[
      brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← brWork + brOne; brB ← *brT4;
      brT4 ← brWork + brTwo; brC ← *brT4; brT0 ← #0 ]) s9 s10 8 := by
    have hm7 : s9.mem (hdrBase + 7) = brTop2Base hdrBase B :=
      (hs9hdr _ (by omega) (by omega)).trans (hs1m 7 (by omega))
    have hm1 : s9.mem (hdrBase + 1) = P :=
      (hs9hdr _ (by omega) (by omega)).trans (hs1m 1 (by omega))
    have hm2 : s9.mem (hdrBase + 2) = K :=
      (hs9hdr _ (by omega) (by omega)).trans (hs1m 2 (by omega))
    wram_exec [hs9Keep brWork (by decide), hW, hm7, show s9.regs brOne = 1 from hs8C.hone, hm1,
      show s9.regs brTwo = 2 from hs8C.htwo, hm2]
  have hs10Keep : ∀ r : Fin 30, 18 ≤ r.1 → s10.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s10, s9]
    repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
    exact (hs8Keep r hr).trans (hs7Keep r hr)
  let T2Inv (s : Data 30) : Prop :=
    ∃ j ≤ K, s.regs brT0 = j ∧
      (∀ c < j, s.mem (brTop2Base hdrBase B + c) = P + c) ∧
      Modifies (Block.mk (brTop2Base hdrBase B) K).footprint s9.mem s.mem ∧
      BrConstEnv s ∧ s.regs brA = brTop2Base hdrBase B ∧ s.regs brB = P ∧ s.regs brC = K ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s.regs r = x.regs r)
  let T2Phi (s : Data 30) : ℕ := (K - s.regs brT0) * 6
  have hT2_0 : T2Inv s10 := ⟨0, Nat.zero_le K, rfl, fun _ hc ↦ by omega, fun _ _ ↦ rfl,
    ⟨hs8C.hzero, hs8C.hone, hs8C.htwo⟩, rfl, rfl, rfl, hs10Keep⟩
  obtain ⟨s11, hs11, ⟨jEnd, _, hs11_0, hs11top2, hs11Mod0, hs11C, _, _, hs11Creg, hs11Keep⟩,
      hstop2⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brC)
      (body := ram[
        brT1 ← brB + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ]) T2Inv T2Phi
      (fun s ⟨j, hjle, h0, hdone, hMod, hC', hA', hB', hCreg', hKeep⟩ hc ↦ by
        have hj : j < K := by rw [Cond.holds_lt, h0, hCreg'] at hc; exact hc
        have hF1 : Fits width (P + j) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
        have hF2 : Fits width (brTop2Base hdrBase B + j) :=
          hFitW0.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
        have hF3 : Fits width (j + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
        let s' : Data 30 := ((((s.set brT1 (P + j)).set brT2 (brTop2Base hdrBase B + j)).write
          (brTop2Base hdrBase B + j) (P + j)).set brT0 (j + 1))
        have hst : ExecWithin (B := .standard) width (ram[
            brT1 ← brB + brT0; brT2 ← brA + brT0; *brT2 ← brT1; brT0 ← brT0 + brOne ]) s s' 4 :=
          by wram_exec [hB', h0, hA', hC'.hone]
        refine ⟨s', 4, hst, ⟨j + 1, hj, rfl, fun c hc ↦ ?_, fun a ha ↦ ?_,
          ⟨hC'.hzero, hC'.hone, hC'.htwo⟩, hA', hB', hCreg', fun r hr ↦ by
            dsimp only [s']
            repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
            exact hKeep r hr⟩, by
          dsimp only [T2Phi]; rw [h0]; simp only [s', Data.set, Data.write, Function.update_self]
          clear * - hj; omega⟩
        · change Function.update s.mem (brTop2Base hdrBase B + j) (P + j)
            (brTop2Base hdrBase B + c) = P + c
          by_cases hcj : c = j
          · subst hcj; simp
          · rw [Function.update_of_ne (by omega)]; exact hdone c (by omega)
        · change Function.update s.mem (brTop2Base hdrBase B + j) _ a = s9.mem a
          rw [Function.update_of_ne (fun h ↦ ha (by
            rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
          exact hMod a ha) hT2_0
  have hjEnd : jEnd = K := by rw [Cond.holds_lt, hs11_0, hs11Creg] at hstop2; omega
  subst hjEnd
  have hs11Mod : Modifies WBlk x.mem s11.mem := fun z hz ↦
    (hMod_sub (by simp only [brTop2Base_eq]; omega)
      (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
      _ _ hs11Mod0 z hz).trans (hs9Mod z hz)
  have hF3 : Fits width 3 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh3 : Fits width (hdrBase + 3) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFQ : Fits width Q := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hs11_hdr : ∀ a < hdrBase + 20, s11.mem a = s9.mem a := fun a ha ↦
    hs11Mod0 a (by simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq]; omega)
  let s12 : Data 30 := (((s11.set brT4 3).set brT4 (hdrBase + 3)).set brB Q)
  have hs12 : ExecWithin (B := .standard) width
      (ram[ brT4 ← #3; brT4 ← brWork + brT4; brB ← *brT4 ]) s11 s12 3 := by
    wram_exec [hs11Keep brWork (by decide), hW,
      (hs11_hdr _ (by omega)).trans ((hs9hdr _ (by omega) (by omega)).trans (hs1m 3 (by omega)))]
  have hs12Keep : ∀ r : Fin 30, 18 ≤ r.1 → s12.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s12]
    repeat rw [blk_set_hi hr (by decide)]
    exact hs11Keep r hr
  have hs13_ex : ∃ y, ExecWithin (B := .standard) width
      (.branch (.lt brZero brB)
        (.seq (ram[ brT4 ← #11; brT4 ← brWork + brT4; brA ← *brT4 ])
          (.seq brPow2TabCode (ram[ brT4 ← #19; brT4 ← brWork + brT4; *brT4 ← brG ])))
        (ram[ brT4 ← brZero ])) s12 y (7 * B + 16) ∧
      y.mem (hdrBase + 19) = Nat.log 2 Q ∧
      (∀ t ≤ Nat.log 2 Q, y.mem (brPowBase hdrBase B + t) = 2 ^ t) ∧
      Modifies ((Block.mk (brPowBase hdrBase B) (Nat.log 2 Q + 1)).footprint ∪ {hdrBase + 19})
        s11.mem y.mem ∧
      BrConstEnv y ∧ (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
    by_cases hQpos : 0 < Q
    · have hcQ : (Cond.lt brZero brB).Holds s12 := by
        rw [Cond.holds_lt, show s12.regs brZero = 0 from hs11C.hzero, show s12.regs brB =
          Q from rfl]
        exact hQpos
      have hF11 : Fits width 11 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFh11 : Fits width (hdrBase + 11) :=
        hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFpow : Fits width (brPowBase hdrBase B) :=
        hFitW0.of_le (by simp only [brPowBase_eq, brBlockWorkSize_eq]; omega)
      let sa : Data 30 := (((s12.set brT4 11).set brT4 (hdrBase + 11)).set brA
        (brPowBase hdrBase B))
      have hsa : ExecWithin (B := .standard) width
          (ram[ brT4 ← #11; brT4 ← brWork + brT4; brA ← *brT4 ]) s12 sa 3 := by
        have hm11 : s12.mem (hdrBase + 11) = brPowBase hdrBase B :=
          (hs11_hdr _ (by omega)).trans
            ((hs9hdr _ (by omega) (by omega)).trans (hs1m 11 (by omega)))
        wram_exec [hs12Keep brWork (by decide), hW, hm11]
      have hsaKeep : ∀ r : Fin 30, 18 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
        dsimp only [sa, s12]
        repeat rw [blk_set_hi hr (by decide)]
        exact hs11Keep r hr
      have hlogQ_le : Nat.log 2 Q ≤ B := (Nat.log_le_self 2 Q).trans (by omega)
      obtain ⟨sb, hsb, hsbG, hsbpow, hsbMod, hsbC, hsbKeep⟩ := exec_brPow2Tab (x := sa)
        hQpos ⟨hs11C.hzero, hs11C.hone, hs11C.htwo⟩
        (show sa.regs brA = brPowBase hdrBase B from rfl) (show sa.regs brB = Q from rfl)
        (hFitW0.of_le (by simp only [brPowBase_eq, brBlockWorkSize_eq]; omega))
      have hF19 : Fits width 19 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFh19 : Fits width (hdrBase + 19) :=
        hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      let sc : Data 30 := (((sb.set brT4 19).set brT4 (hdrBase + 19)).write (hdrBase + 19)
        (Nat.log 2 Q))
      have hsc : ExecWithin (B := .standard) width
          (ram[ brT4 ← #19; brT4 ← brWork + brT4; *brT4 ← brG ]) sb sc 3 := by
        wram_exec [hsbKeep brWork (Or.inr (by decide)), hsaKeep brWork (by decide), hW, hsbG]
      refine ⟨sc, (ExecWithin.branch_pos hcQ (hsa.seq (hsb.seq hsc))).mono (by omega),
        by simp [sc], fun t ht ↦ by
          change Function.update sb.mem (hdrBase + 19) (Nat.log 2 Q) (brPowBase hdrBase B + t) = _
          rw [Function.update_of_ne (by simp only [brPowBase_eq]; omega)]; exact hsbpow t ht,
        fun a ha ↦ by
          change Function.update sb.mem (hdrBase + 19) (Nat.log 2 Q) a = s11.mem a
          rw [Function.update_of_ne (fun h ↦ ha (Finset.mem_union_right _ (by simpa using h)))]
          exact hsbMod a (fun h ↦ ha (Finset.mem_union_left _ h)),
        ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, fun r hr ↦ by
          dsimp only [sc]; repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
          exact (hsbKeep r (Or.inr hr)).trans (hsaKeep r hr)⟩
    · have hcQ : ¬(Cond.lt brZero brB).Holds s12 := by
        rw [Cond.holds_lt, show s12.regs brZero = 0 from hs11C.hzero, show s12.regs brB =
          Q from rfl]
        exact hQpos
      have hQ0 : Q = 0 := by omega
      let sc : Data 30 := s12.set brT4 0
      have hsc : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s12 sc 1 := by
        wram_exec [show s12.regs brZero = 0 from hs11C.hzero]
      refine ⟨sc, (ExecWithin.branch_neg hcQ hsc).mono (by omega),
        by rw [hQ0]; change s11.mem (hdrBase + 19) = 0
           rw [hs11_hdr _ (by omega), hs9hdr _ (by omega) (by omega)]; exact hs1m19,
        fun t ht ↦ by
          rw [hQ0, Nat.log_zero_right] at ht
          have ht0 : t = 0 := by omega
          subst ht0
          change s11.mem (brPowBase hdrBase B + 0) = 1
          rw [Nat.add_zero, hs11Mod0 _ (by
            simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq, brPowBase_eq]; omega)]
          change Function.update s8.mem (hdrBase + 14) _ (brPowBase hdrBase B) = 1
          rw [Function.update_of_ne (by simp only [brPowBase_eq]; omega),
            hs8hdr _ (by simp only [brPowBase_eq, brTop1Base_eq]; omega),
            hs5Mod0 _ (by
              simp only [Block.mem_footprint, Block.Owns, brWRevBase_eq, brPowBase_eq]; omega)]
          change s3.mem (brPowBase hdrBase B) = 1
          rw [hs3Mod0 _ (by
            simp only [Block.mem_footprint, Block.Owns, brVRevBase_eq, brPowBase_eq]
            rw [hvTopLen]; omega)]
          exact hs1mpow,
        fun _ _ ↦ rfl, ⟨hs11C.hzero, hs11C.hone, hs11C.htwo⟩, fun r hr ↦ by
          dsimp only [sc, s12]
          repeat rw [blk_set_hi hr (by decide)]
          exact hs11Keep r hr⟩
  obtain ⟨y, hy, hym19, hypow, hyMod0, hyC, hyKeep⟩ := hs13_ex
  have hlogQ_le : Nat.log 2 Q ≤ B := (Nat.log_le_self 2 Q).trans (by omega)
  have hyMod : Modifies WBlk x.mem y.mem := fun z hz ↦
    (hyMod0 z fun hzm ↦ hz (by
      simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint, Block.Owns,
        brPowBase_eq, brBlockWorkSize_eq, WBlk] at hzm ⊢; rcases hzm with h | h <;> omega)).trans
      (hs11Mod z hz)
  have hy_lt19 : ∀ a < hdrBase + 19, y.mem a = s11.mem a := fun a ha ↦
    hyMod0 a (by
      simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint, Block.Owns,
        brPowBase_eq]; omega)
  have hy_hdr : ∀ c < 14, y.mem (hdrBase + c) = s1.mem (hdrBase + c) := fun c hc ↦
    (hy_lt19 _ (by omega)).trans ((hs11_hdr _ (by omega)).trans (hs9hdr _ (by omega) (by omega)))
  have hHdrY : BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk y.mem :=
    { h0 := by rw [← Nat.add_zero hdrBase, hy_hdr 0 (by omega), hs1m 0 (by omega), hvTopLen]; rfl
      h1 := by rw [hy_hdr 1 (by omega), hs1m 1 (by omega), hvBotLen]; rfl
      h2 := by rw [hy_hdr 2 (by omega), hs1m 2 (by omega)]; rfl
      h3 := by rw [hy_hdr 3 (by omega), hs1m 3 (by omega), hvTopLen]; rfl
      h4 := by rw [hy_hdr 4 (by omega), hs1m 4 (by omega)]; rfl
      h5 := by rw [hy_hdr 5 (by omega), hs1m 5 (by omega), hvTopLen]; rfl
      h6 := by rw [hy_hdr 6 (by omega), hs1m 6 (by omega), hvTopLen]; rfl
      h7 := by rw [hy_hdr 7 (by omega), hs1m 7 (by omega), hvTopLen]; rfl
      h8 := by rw [hy_hdr 8 (by omega), hs1m 8 (by omega), hvTopLen]; rfl
      h9 := by rw [hy_hdr 9 (by omega), hs1m 9 (by omega), hvTopLen]; rfl
      h10 := by rw [hy_hdr 10 (by omega), hs1m 10 (by omega), hvTopLen]; rfl
      h11 := by rw [hy_hdr 11 (by omega), hs1m 11 (by omega), hvTopLen]; rfl
      h12 := by rw [hy_hdr 12 (by omega), hs1m 12 (by omega)]; rfl
      h13 := by rw [hy_hdr 13 (by omega), hs1m 13 (by omega)]; rfl
      h19 := by rw [hym19, hvTopLen] }
  have hT_setup : 49 + (4 + ((9 * vTop.length + 3) + (8 + ((9 * wBlk.length + 3) +
      (7 + (5 + ((vTop.reverse.length * (16 * wBlk.reverse.length + 15) +
        6 * wBlk.reverse.length + 10) + (3 + (8 + ((K - 0) * 6 + 2 + (3 + (7 * B + 16)))))))))))) ≤
      32 * (B * B) + 90 * B + 130 := by
    rw [List.length_reverse, List.length_reverse, hvTopLen]
    have hmul : B * (16 * wBlk.length + 15) ≤ B * (16 * (2 * B) + 15) :=
      Nat.mul_le_mul_left B (by clear * - hWhi; omega)
    have hmul2 : B * (16 * (2 * B) + 15) = 32 * (B * B) + 15 * B := by ring
    dsimp only [K]; clear * - hmul hmul2 hWhi; omega
  have hExec : ExecWithin width brBlockSetupCode x y
      (49 + (4 + ((9 * vTop.length + 3) + (8 + ((9 * wBlk.length + 3) +
        (7 + (5 + ((vTop.reverse.length * (16 * wBlk.reverse.length + 15) +
          6 * wBlk.reverse.length + 10) + (3 + (8 + (T2Phi s10 + 2 + (3 + (7 * B +
            16))))))))))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9.seq
      (hs10.seq (hs11.seq (hs12.seq hy)))))))))))
  refine ⟨y, hExec.mono hT_setup, hHdrY, fun r hr j hj ↦ ?_,
    by rw [hy_lt19 _ (by omega), hs11_hdr _ (by omega)]; simp [s9],
    fun j hj ↦ by
      rw [hyMod0 _ (by
        simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint, Block.Owns,
          brTop2Base_eq, brPowBase_eq]; omega)]
      simpa [seaweedTop_zero, hvBotLen] using hs11top2 j hj,
    hypow, hyMod, hyC, hyKeep⟩
  rw [hyMod0 _ (by
    simp only [Finset.mem_union, Finset.mem_singleton, Block.mem_footprint, Block.Owns,
      brTop1Base_eq, brPowBase_eq]; omega),
    hs11Mod0 _ (by
      simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq, brTop1Base_eq]; omega)]
  change Function.update s8.mem (hdrBase + 14) _ _ = _
  rw [Function.update_of_ne (by simp only [brTop1Base_eq]; omega)]
  have hr' : r ≤ vTop.reverse.length := by rw [List.length_reverse, hvTopLen]; exact hr
  have hj' : j < wBlk.reverse.length := by rw [List.length_reverse]; exact hj
  simpa only [List.length_reverse] using hs8tbl r hr' j hj'

/-- Execution certificate for one row `p → p + 1` of `brBlockSolveCode`. -/
private theorem exec_brBlockRowStep {hdrBase vBlkBase wBlkBase B p ans width : ℕ}
    {vBlk wBlk : List ℕ} {x : Data 30}
    (hB1 : 1 ≤ B) (hVlo : B ≤ vBlk.length) (hVhi : vBlk.length ≤ 2 * B)
    (hWlo : B ≤ wBlk.length) (hWhi : wBlk.length ≤ 2 * B)
    (hpP : p ≤ vBlk.length - B)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hAns : x.regs brAns = ans)
    (hHdr : BrBlockHdr hdrBase (vBlkBase + B) wBlkBase (vBlk.take B) (vBlk.drop B) wBlk x.mem)
    (hTbl1 : ∀ r ≤ B, ∀ j < wBlk.length,
      x.mem (brTop1Base hdrBase B + r * wBlk.length + j) =
        seaweedTop (vBlk.take B).reverse wBlk.reverse r j)
    (hCur1 : x.mem (hdrBase + 14) = brTop1Base hdrBase B + (B - p) * wBlk.length)
    (hCurP : x.mem (hdrBase + 15) = p)
    (hTop2 : ∀ j < wBlk.length,
      x.mem (brTop2Base hdrBase B + j) = seaweedTop (vBlk.drop B) wBlk p j)
    (hPow : ∀ t ≤ Nat.log 2 (wBlk.length - B), x.mem (brPowBase hdrBase B + t) = 2 ^ t)
    (hMemV : ∀ i (hi : i < vBlk.length), x.mem (vBlkBase + i) = vBlk[i]'hi)
    (hMemW : ∀ j (hj : j < wBlk.length), x.mem (wBlkBase + j) = wBlk[j]'hj)
    (hDisjV : vBlkBase + vBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ vBlkBase)
    (hDisjW : wBlkBase + wBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ wBlkBase)
    (hFitV : ∀ c ∈ vBlk, Fits width c) (hFitW : ∀ c ∈ wBlk, Fits width c)
    (hFit : Fits width (max (max (vBlkBase + vBlk.length + 4) (wBlkBase + wBlk.length + 4))
      (hdrBase + brBlockWorkSize B + 4 * B + 16))) :
    let K := wBlk.length
    let P := vBlk.length - B
    let Q := K - B
    let S_row := (Block.mk (hdrBase + 14) 5).footprint ∪
      (Block.mk (brTop2Base hdrBase B) (2 * B)).footprint ∪
      (Block.mk (brPos1Base hdrBase B) (3 * B)).footprint ∪
      (Block.mk (brPos2Base hdrBase B) (3 * B)).footprint ∪
      (Block.mk (brOptBase hdrBase B) (B + 1)).footprint
    ∃ y, ExecWithin width brBlockRowStepCode x y ((Nat.log 2 B + 1) * (200 * B + 30) + 280 * B +
      220) ∧
      y.regs brT0 = p + 1 ∧ y.regs brT1 = P + 1 ∧
      y.regs brAns = max ans ((Finset.range (Q + 1)).sup fun q ↦
        lcsLength ((vBlk.drop p).take B) ((wBlk.drop q).take B)) ∧
      y.mem (hdrBase + 15) = p + 1 ∧
      (p < P → y.mem (hdrBase + 14) = brTop1Base hdrBase B + (B - (p + 1)) * K ∧
        ∀ j < K, y.mem (brTop2Base hdrBase B + j) = seaweedTop (vBlk.drop B) wBlk (p + 1) j) ∧
      Modifies S_row x.mem y.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → y.regs r = x.regs r) := by
  set vTop := vBlk.take B; set vBot := vBlk.drop B
  set K := wBlk.length; set P := vBlk.length - B; set Q := K - B
  have hvTopLen : vTop.length = B := List.length_take_of_le hVlo
  have hvBotLen : vBot.length = P := List.length_drop
  have hvApp : vTop ++ vBot = vBlk := List.take_append_drop B vBlk
  set S_row := (Block.mk (hdrBase + 14) 5).footprint ∪
    (Block.mk (brTop2Base hdrBase B) (2 * B)).footprint ∪
    (Block.mk (brPos1Base hdrBase B) (3 * B)).footprint ∪
    (Block.mk (brPos2Base hdrBase B) (3 * B)).footprint ∪
    (Block.mk (brOptBase hdrBase B) (B + 1)).footprint
  have hFitW0 : Fits width (hdrBase + brBlockWorkSize B + 8) :=
    hFit.of_le (le_trans (by omega) (le_max_right _ _))
  set curTop1 := brTop1Base hdrBase B + (B - p) * K
  have hCur1Bound : curTop1 + K ≤ hdrBase + brBlockWorkSize B := by
    have h1 : (B - p + 1) * K ≤ (B + 1) * (2 * B) :=
      Nat.mul_le_mul (by omega) hWhi
    have h2 : (B - p + 1) * K = (B - p) * K + K := Nat.succ_mul _ _
    have h3 : (B + 1) * (2 * B) = 2 * B * B + 2 * B := by ring
    simp only [curTop1, brTop1Base_eq, brBlockWorkSize_eq]; clear * - h1 h2 h3; omega
  have hF14 : Fits width 14 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh14 : Fits width (hdrBase + 14) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFcur1 : Fits width curTop1 := hFitW0.of_le (by omega)
  have hF8 : Fits width 8 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh8 : Fits width (hdrBase + 8) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFp1 : Fits width (brPos1Base hdrBase B) :=
    hFitW0.of_le (by simp only [brPos1Base_eq, brBlockWorkSize_eq]; omega)
  have hFB : Fits width B := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh2 : Fits width (hdrBase + 2) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFK : Fits width K := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s1 : Data 30 := ((((((((x.set brT4 14).set brT4 (hdrBase + 14)).set brA curTop1).set brT4
    8).set brT4 (hdrBase + 8)).set brB (brPos1Base hdrBase B)).set brC B).set brT4
    (hdrBase + 2)).set brD K
  have hs1 : ExecWithin (B := .standard) width (ram[
      brT4 ← #14; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #8; brT4 ← brWork + brT4; brB ← *brT4;
      brC ← *brWork; brT4 ← brWork + brTwo; brD ← *brT4 ]) x s1 9 := by
    wram_exec [hW, hCur1, by simpa [hvTopLen] using hHdr.h8, by simpa [hvTopLen] using hHdr.h0,
      hC.htwo, hHdr.h2]
  have hs1Keep : ∀ r : Fin 30, 18 ≤ r.1 → s1.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s1]; repeat rw [blk_set_hi hr (by decide)]
  have hP1props := seaweedTop_props vTop.reverse wBlk.reverse (B - p)
    (by rw [List.length_reverse, hvTopLen]; omega)
  obtain ⟨s2, hs2, hs2pos1, hs2Mod0, hs2C, hs2Keep⟩ := exec_brInvPos (x := s1)
    (top := seaweedTop vTop.reverse wBlk.reverse (B - p))
    ⟨hC.hzero, hC.hone, hC.htwo⟩
    (show s1.regs brA = curTop1 from rfl) (show s1.regs brB = brPos1Base hdrBase B from rfl)
    (show s1.regs brC = B from rfl) (show s1.regs brD = K from rfl)
    (fun j hj ↦ hTbl1 (B - p) (by omega) j hj)
    (fun j hj ↦ by
      have := (hP1props.1 j (by rw [List.length_reverse]; exact hj)).2
      simp only [List.length_reverse, hvTopLen] at this; omega)
    (fun c₁ h1 c₂ h2 hne ↦ hP1props.2 c₁ (by rw [List.length_reverse]; exact h1) c₂
      (by rw [List.length_reverse]; exact h2) hne)
    (Or.inr (by simp only [curTop1, brPos1Base_eq, brTop1Base_eq]; omega))
    (hFitW0.of_le (by
      simp only [brPos1Base_eq, brBlockWorkSize_eq]; simp only [brBlockWorkSize_eq] at hCur1Bound
      clear * - hCur1Bound hWhi; omega))
  have hs2Mod : Modifies S_row x.mem s2.mem := fun z hz ↦ hs2Mod0 z fun hzm ↦ hz (by
    simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns] at hzm ⊢
    exact Or.inl (Or.inl (Or.inr ⟨hzm.1, by omega⟩)))
  have hs2Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦
    (hs2Keep r (Or.inr hr)).trans (hs1Keep r hr)
  have hF7 : Fits width 7 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh7 : Fits width (hdrBase + 7) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFtop2 : Fits width (brTop2Base hdrBase B) :=
    hFitW0.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; omega)
  have hF9 : Fits width 9 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh9 : Fits width (hdrBase + 9) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFp2 : Fits width (brPos2Base hdrBase B) :=
    hFitW0.of_le (by simp only [brPos2Base_eq, brBlockWorkSize_eq]; omega)
  have hFh1 : Fits width (hdrBase + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hs2hdr : BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk s2.mem :=
    hHdr.of_keep fun a ha ↦ hs2Mod0 a (by
      simp only [Block.mem_footprint, Block.Owns, brPos1Base_eq]; rcases ha with ⟨_,
        _⟩ | _ <;> omega)
  let s3 : Data 30 := ((((((((((s2.set brT4 7).set brT4 (hdrBase + 7)).set brA
    (brTop2Base hdrBase B)).set brT4 9).set brT4 (hdrBase + 9)).set brB
    (brPos2Base hdrBase B)).set brT4 (hdrBase + 1)).set brC P).set brT4 (hdrBase + 2)).set brD K)
  have hs3 : ExecWithin (B := .standard) width (ram[
      brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #9; brT4 ← brWork + brT4; brB ← *brT4;
      brT4 ← brWork + brOne; brC ← *brT4;
      brT4 ← brWork + brTwo; brD ← *brT4 ]) s2 s3 10 := by
    wram_exec [hs2Keep18 brWork (by decide), hW, by simpa [hvTopLen] using hs2hdr.h7,
      by simpa [hvTopLen] using hs2hdr.h9, hs2C.hone, by simpa [hvBotLen] using hs2hdr.h1,
      hs2C.htwo, hs2hdr.h2]
  have hs3Keep : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s3]
    repeat rw [blk_set_hi hr (by decide)]
    exact hs2Keep18 r hr
  have hP2props := seaweedTop_props vBot wBlk p (by rw [hvBotLen]; exact hpP)
  obtain ⟨s4, hs4, hs4pos2, hs4Mod0, hs4C, hs4Keep⟩ := exec_brInvPos (x := s3)
    (top := seaweedTop vBot wBlk p) ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩
    (show s3.regs brA = brTop2Base hdrBase B from rfl)
    (show s3.regs brB = brPos2Base hdrBase B from rfl)
    (show s3.regs brC = P from rfl) (show s3.regs brD = K from rfl)
    (fun j hj ↦ (hs2Mod0 _ (by
      simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq, brPos1Base_eq]; omega)).trans
      (hTop2 j hj))
    (fun j hj ↦ by have := (hP2props.1 j hj).2; rw [hvBotLen] at this; omega) hP2props.2
    (Or.inl (by simp only [brTop2Base_eq, brPos2Base_eq]; omega))
    (hFitW0.of_le (by simp only [brTop2Base_eq, brPos2Base_eq, brBlockWorkSize_eq]; omega))
  have hs4Mod : Modifies S_row x.mem s4.mem := fun z hz ↦
    (hs4Mod0 z fun hzm ↦ hz (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns] at hzm ⊢
      exact Or.inl (Or.inr ⟨hzm.1, by omega⟩))).trans (hs2Mod z hz)
  have hs4Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s4.regs r = x.regs r := fun r hr ↦
    (hs4Keep r (Or.inr hr)).trans (hs3Keep r hr)
  have hs4hdr : BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk s4.mem :=
    hHdr.of_keep fun a ha ↦ hs4Mod a (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
        brPos1Base_eq, brPos2Base_eq, brOptBase_eq]; rcases ha with ⟨_, _⟩ | _ <;> omega)
  have hs4Pos : BrBlockPosInv hdrBase vTop vBot wBlk p s4.mem :=
    ⟨fun z hz ↦ by
      rw [hvTopLen] at hz ⊢
      rw [hs4Mod0 _ (by
        simp only [Block.mem_footprint, Block.Owns, brPos1Base_eq, brPos2Base_eq]; omega)]
      exact hs2pos1 z hz,
     fun z hz ↦ by rw [hvBotLen] at hz; rw [hvTopLen]; exact hs4pos2 z hz⟩
  have hs4Pow : ∀ t ≤ Nat.log 2 (wBlk.length - vTop.length),
      s4.mem (brPowBase hdrBase vTop.length + t) = 2 ^ t := fun t ht ↦ by
    rw [hvTopLen] at ht ⊢
    rw [hs4Mod _ (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
        brPos1Base_eq, brPos2Base_eq, brOptBase_eq, brPowBase_eq]; omega)]
    exact hPow t ht
  obtain ⟨s5, hs5, hs5opt, hs5Mod0, hs5C, hs5Keep⟩ := exec_brMonotoneMin (x := s4)
    (by rw [hvTopLen]; omega) (by rw [hvBotLen]; exact hpP) (by rw [hvTopLen, hvBotLen]; omega)
    (by rw [hvTopLen]; exact hWlo) (by rw [hvTopLen]; exact hWhi) hs4C
    ((hs4Keep18 brWork (by decide)).trans hW) hs4hdr hs4Pos hs4Pow (by rw [hvTopLen]; exact hFitW0)
  have hs5Mod : Modifies S_row x.mem s5.mem := fun z hz ↦
    (hs5Mod0 z fun hzm ↦ hz (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns] at hzm ⊢
      rcases hzm with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr ⟨by rw [hvTopLen] at h; exact h.1, by rw [hvTopLen] at h; omega⟩)).trans
      (hs4Mod z hz)
  have hs5Keep18 : ∀ r : Fin 30, 18 ≤ r.1 → s5.regs r = x.regs r := fun r hr ↦
    (hs5Keep r hr).trans (hs4Keep18 r hr)
  have hs5hdr : BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk s5.mem :=
    hHdr.of_keep fun a ha ↦ hs5Mod a (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
        brPos1Base_eq, brPos2Base_eq, brOptBase_eq]; rcases ha with ⟨_, _⟩ | _ <;> omega)
  have hs5Pos : BrBlockPosInv hdrBase vTop vBot wBlk p s5.mem :=
    ⟨fun z hz ↦ (hs5Mod0 _ (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brPos1Base_eq, brOptBase_eq]
        rw [hvTopLen] at hz ⊢; omega)).trans (hs4Pos.hpos1 z hz),
     fun z hz ↦ (hs5Mod0 _ (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brPos2Base_eq, brOptBase_eq]
        rw [hvBotLen] at hz; rw [hvTopLen]; omega)).trans (hs4Pos.hpos2 z hz)⟩
  have hs5_cur1 : s5.mem (hdrBase + 14) = curTop1 :=
    (hs5Mod0 _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brOptBase_eq]; omega)).trans
      ((hs4Mod0 _ (by simp only [Block.mem_footprint, Block.Owns, brPos2Base_eq]; omega)).trans
        ((hs2Mod0 _ (by simp only [Block.mem_footprint, Block.Owns, brPos1Base_eq]; omega)).trans
          hCur1))
  have hs5_top1 : ∀ j < K, s5.mem (curTop1 + j) = seaweedTop vTop.reverse wBlk.reverse (B - p) j :=
    fun j hj ↦ (hs5Mod _ (by
      simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
        brPos1Base_eq, brPos2Base_eq, brOptBase_eq, curTop1, brTop1Base_eq]; omega)).trans
      (hTbl1 (B - p) (by omega) j hj)
  have hs5_top2 : ∀ j < K, s5.mem (brTop2Base hdrBase B + j) = seaweedTop vBot wBlk p j := by
    intro j hj
    have hm5 : s5.mem (brTop2Base hdrBase B + j) = s4.mem (brTop2Base hdrBase B + j) :=
      hs5Mod0 _ (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq, brOptBase_eq]
        rw [hvTopLen]; omega)
    have hm4 : s4.mem (brTop2Base hdrBase B + j) = s2.mem (brTop2Base hdrBase B + j) :=
      hs4Mod0 _ (by
        simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq, brPos2Base_eq]; omega)
    have hm2 : s2.mem (brTop2Base hdrBase B + j) = x.mem (brTop2Base hdrBase B + j) :=
      hs2Mod0 _ (by
        simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq, brPos1Base_eq]; omega)
    rw [hm5, hm4, hm2]; exact hTop2 j hj
  obtain ⟨s6, hs6, hs6Ans, hs6mem, hs6C, hs6Keep⟩ := exec_brTwoPtrEval (x := s5)
    (by rw [hvTopLen]; omega) (by rw [hvBotLen]; exact hpP) (by rw [hvTopLen, hvBotLen]; omega)
    (by rw [hvTopLen]; exact hWlo) (by rw [hvTopLen]; exact hWhi) hs5C
    ((hs5Keep18 brWork (by decide)).trans hW) ((hs5Keep18 brAns (by decide)).trans hAns)
    hs5hdr hs5Pos hs5_cur1 (by simpa [hvTopLen] using hs5_top1)
    (by simpa [hvTopLen] using hs5_top2) hs5opt (by rw [hvTopLen]; exact hCur1Bound)
    (by rw [hvTopLen]; exact hFitW0)
  rw [hvApp, hvTopLen] at hs6Ans
  have hs6Mod : Modifies S_row x.mem s6.mem := fun z hz ↦ (hs6mem ▸ hs5Mod z hz)
  have hs6_15 : s6.mem (hdrBase + 15) = p := by
    rw [hs6mem, hs5Mod0 _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brOptBase_eq]; omega),
      hs4Mod0 _ (by simp only [Block.mem_footprint, Block.Owns, brPos2Base_eq]; omega)]
    change s2.mem (hdrBase + 15) = p
    rw [hs2Mod0 _ (by simp only [Block.mem_footprint, Block.Owns, brPos1Base_eq]; omega)]
    exact hCurP
  have hF15 : Fits width 15 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh15 : Fits width (hdrBase + 15) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFp : Fits width p := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s7 : Data 30 := (((((s6.set brT4 15).set brT4 (hdrBase + 15)).set brT0 p).set brT4
    (hdrBase + 1)).set brT1 P)
  have hs7 : ExecWithin (B := .standard) width (ram[
      brT4 ← #15; brT4 ← brWork + brT4; brT0 ← *brT4;
      brT4 ← brWork + brOne; brT1 ← *brT4 ]) s6 s7 5 := by
    wram_exec [hs6Keep brWork (by decide) (by decide), hs5Keep18 brWork (by decide), hW, hs6_15,
      hs6C.hone, hs6mem, by simpa [hvBotLen] using hs5hdr.h1]
  have hs7Keep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s7.regs r = x.regs r := fun r hr hne ↦ by
    dsimp only [s7]; repeat rw [blk_set_hi hr (by decide)]
    exact (hs6Keep r hr hne).trans (hs5Keep18 r hr)
  have hs8_ex : ∃ s8, ExecWithin (B := .standard) width
      (.branch (.lt brT0 brT1)
        (.seq (ram[
            brT4 ← #14; brT4 ← brWork + brT4; brT2 ← *brT4;
            brT5 ← brWork + brTwo; brF ← *brT5; brT2 ← brT2 - brF; *brT4 ← brT2 ])
          (.seq (ram[
              brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4; brB ← brA;
              brT4 ← #12; brT4 ← brWork + brT4; brT5 ← *brT4; brT5 ← brT5 + brT0; brC ← *brT5 ])
            (.seq (ram[
                brD ← brT1 - brOne; brD ← brD - brT0;
                brT4 ← #13; brT4 ← brWork + brT4; brE ← *brT4 ])
              brSeaweedRowStepCode)))
        (ram[ brT4 ← brZero ])) s7 s8 (32 * B + 26) ∧
      s8.mem (hdrBase + 15) = p ∧ s8.mem (hdrBase + 1) = P ∧
      (p < P → s8.mem (hdrBase + 14) = brTop1Base hdrBase B + (B - (p + 1)) * K ∧
        ∀ j < K, s8.mem (brTop2Base hdrBase B + j) = seaweedTop vBot wBlk (p + 1) j) ∧
      Modifies S_row x.mem s8.mem ∧ BrConstEnv s8 ∧
      s8.regs brAns = s6.regs brAns ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s8.regs r = x.regs r) := by
    by_cases hlt : p < P
    · have hc : (Cond.lt brT0 brT1).Holds s7 := by
        rw [Cond.holds_lt, show s7.regs brT0 = p from rfl, show s7.regs brT1 = P from rfl]
        exact hlt
      have hsub_cur : curTop1 - K = brTop1Base hdrBase B + (B - (p + 1)) * K := by
        unfold curTop1
        have h1 : B - p = (B - (p + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]; omega
      have hFsubCur : Fits width (curTop1 - K) := hFitW0.of_le (by omega)
      let sa : Data 30 := (((((((s7.set brT4 14).set brT4 (hdrBase + 14)).set brT2 curTop1).set
        brT5 (hdrBase + 2)).set brF K).set brT2 (curTop1 - K)).write (hdrBase + 14) (curTop1 - K))
      have hsa : ExecWithin (B := .standard) width (ram[
          brT4 ← #14; brT4 ← brWork + brT4; brT2 ← *brT4;
          brT5 ← brWork + brTwo; brF ← *brT5; brT2 ← brT2 - brF; *brT4 ← brT2 ]) s7 sa 7 := by
        have hm14 : s7.mem (hdrBase + 14) = curTop1 := by
          change s6.mem (hdrBase + 14) = curTop1; rw [hs6mem]; exact hs5_cur1
        have hm2 : s7.mem (hdrBase + 2) = K := by
          change s6.mem (hdrBase + 2) = K; rw [hs6mem]; exact hs5hdr.h2
        wram_exec [hs7Keep brWork (by decide) (by decide), hW, hm14,
          show s7.regs brTwo = 2 from hs6C.htwo, hm2]
      have hsaKeep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → sa.regs r = x.regs r := fun r hr hne ↦ by
        dsimp only [sa, s7]
        repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
        exact (hs6Keep r hr hne).trans (hs5Keep18 r hr)
      have hF12 : Fits width 12 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFh12 : Fits width (hdrBase + 12) :=
        hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFvBot : Fits width (vBlkBase + B) :=
        hFit.of_le (le_trans (le_trans (by omega) (le_max_left _ _)) (le_max_left _ _))
      have hFvBotp : Fits width (vBlkBase + B + p) :=
        hFit.of_le (le_trans (le_trans (by omega) (le_max_left _ _)) (le_max_left _ _))
      have hBp_lt : B + p < vBlk.length := by omega
      have hFsym : Fits width (vBlk[B + p]'hBp_lt) := hFitV _ (List.getElem_mem hBp_lt)
      have hsa_m7 : sa.mem (hdrBase + 7) = brTop2Base hdrBase B := by
        change Function.update s6.mem (hdrBase + 14) _ (hdrBase + 7) = _
        rw [Function.update_of_ne (by omega), hs6mem]; simpa [hvTopLen] using hs5hdr.h7
      have hsa_m12 : sa.mem (hdrBase + 12) = vBlkBase + B := by
        change Function.update s6.mem (hdrBase + 14) _ (hdrBase + 12) = _
        rw [Function.update_of_ne (by omega), hs6mem]; exact hs5hdr.h12
      have hsa_sym : sa.mem (vBlkBase + B + p) = vBlk[B + p]'hBp_lt := by
        change Function.update s6.mem (hdrBase + 14) _ (vBlkBase + B + p) = _
        rw [Function.update_of_ne (by simp only [brBlockWorkSize_eq] at hDisjV; omega),
          hs6Mod _ (by
            simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
              brPos1Base_eq, brPos2Base_eq, brOptBase_eq, brBlockWorkSize_eq] at hDisjV ⊢; omega),
          Nat.add_assoc]
        exact hMemV (B + p) hBp_lt
      let sb : Data 30 := (((((((((sa.set brT4 7).set brT4 (hdrBase + 7)).set brA
        (brTop2Base hdrBase B)).set brB (brTop2Base hdrBase B)).set brT4 12).set brT4
        (hdrBase + 12)).set brT5 (vBlkBase + B)).set brT5 (vBlkBase + B + p)).set brC
        (vBlk[B + p]'hBp_lt))
      have hsb : ExecWithin (B := .standard) width (ram[
          brT4 ← #7; brT4 ← brWork + brT4; brA ← *brT4; brB ← brA;
          brT4 ← #12; brT4 ← brWork + brT4; brT5 ← *brT4; brT5 ← brT5 + brT0; brC ← *brT5 ])
          sa sb 9 := by
        wram_exec [hsaKeep brWork (by decide) (by decide), hW, hsa_m7, hsa_m12,
          show sa.regs brT0 = p from rfl, hsa_sym]
      have hsbKeep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → sb.regs r = x.regs r := fun r hr hne ↦ by
        dsimp only [sb, sa, s7]
        repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
        exact (hs6Keep r hr hne).trans (hs5Keep18 r hr)
      have hFP1 : Fits width (P - 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFP1p : Fits width (P - 1 - p) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hF13 : Fits width 13 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFh13 : Fits width (hdrBase + 13) :=
        hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
      have hFwB : Fits width wBlkBase :=
        hFit.of_le (le_trans (le_trans (by omega) (le_max_right _ _)) (le_max_left _ _))
      have hsb_m13 : sb.mem (hdrBase + 13) = wBlkBase := by
        change Function.update s6.mem (hdrBase + 14) _ (hdrBase + 13) = _
        rw [Function.update_of_ne (by omega), hs6mem]; exact hs5hdr.h13
      let sc : Data 30 := (((((sb.set brD (P - 1)).set brD (P - 1 - p)).set brT4 13).set brT4
        (hdrBase + 13)).set brE wBlkBase)
      have hsc : ExecWithin (B := .standard) width (ram[
          brD ← brT1 - brOne; brD ← brD - brT0;
          brT4 ← #13; brT4 ← brWork + brT4; brE ← *brT4 ]) sb sc 5 := by
        wram_exec [show sb.regs brT1 = P from rfl, show sb.regs brOne = 1 from hs6C.hone,
          show sb.regs brT0 = p from rfl, hsbKeep brWork (by decide) (by decide), hW, hsb_m13]
      have hscKeep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → sc.regs r = x.regs r := fun r hr hne ↦ by
        dsimp only [sc, sb, sa, s7]
        repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
        exact (hs6Keep r hr hne).trans (hs5Keep18 r hr)
      obtain ⟨sd, hsd, hsdtop2, hsdMod0, hsdC, hsdKeep⟩ := exec_brSeaweedRowStep (x := sc)
        (b := wBlk) (top := seaweedTop vBot wBlk p)
        ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩
        (show sc.regs brA = brTop2Base hdrBase B from rfl)
        (show sc.regs brB = brTop2Base hdrBase B from rfl)
        (show sc.regs brC = vBlk[B + p]'hBp_lt from rfl)
        (show sc.regs brD = P - 1 - p from rfl)
        (show sc.regs brE = wBlkBase from rfl)
        (show sc.regs brF = wBlk.length from rfl)
        (fun j hj ↦ by
          change Function.update s6.mem (hdrBase + 14) _ (brTop2Base hdrBase B + j) = _
          rw [Function.update_of_ne (by simp only [brTop2Base_eq]; omega),
            hs6mem]; exact hs5_top2 j hj)
        (fun j hj ↦ by
          change Function.update s6.mem (hdrBase + 14) _ (wBlkBase + j) = _
          rw [Function.update_of_ne (by simp only [brBlockWorkSize_eq] at hDisjW; omega),
            hs6Mod _ (by
              simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
                brPos1Base_eq, brPos2Base_eq, brOptBase_eq, brBlockWorkSize_eq] at hDisjW ⊢; omega)]
          exact hMemW j hj)
        (Or.inl rfl)
        (by simp only [brBlockWorkSize_eq] at hDisjW; simp only [brTop2Base_eq]; omega)
        (hFit.of_le (by simp only [brTop2Base_eq, brBlockWorkSize_eq]; clear * - hWhi; omega))
        hFP1p (fun j hj ↦ hFitW0.of_le (by
          have := (hP2props.1 j hj).2; simp only [brBlockWorkSize_eq]; omega)) hFitW
      have hsym_getD : vBot.getD p 0 = vBlk[B + p]'hBp_lt := by
        have hpBot : p < vBot.length := by rw [hvBotLen]; exact hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpBot, Option.getD_some,
          List.getElem_drop]
      have hsdMod : Modifies S_row x.mem sd.mem := fun z hz ↦ by
        rw [hsdMod0 z (fun hzm ↦ hz (by
          simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns] at hzm ⊢
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hzm.1, by omega⟩)))))]
        change Function.update s6.mem (hdrBase + 14) _ z = x.mem z
        rw [Function.update_of_ne (fun h ↦ hz (by
          rw [h]; simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨le_rfl, by omega⟩)))))]
        exact hs6Mod z hz
      refine ⟨sd, (ExecWithin.branch_pos hc (hsa.seq (hsb.seq (hsc.seq hsd)))).mono (by omega),
        by rw [hsdMod0 _ (by simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq]; omega)]
           change Function.update s6.mem (hdrBase + 14) _ (hdrBase + 15) = p
           rw [Function.update_of_ne (by omega)]; exact hs6_15,
        by rw [hsdMod0 _ (by simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq]; omega)]
           change Function.update s6.mem (hdrBase + 14) _ (hdrBase + 1) = P
           rw [Function.update_of_ne (by omega), hs6mem]; simpa [hvBotLen] using hs5hdr.h1,
        fun _ ↦ ⟨by
            rw [hsdMod0 _ (by simp only [Block.mem_footprint, Block.Owns, brTop2Base_eq]; omega)]
            change Function.update s6.mem (hdrBase + 14) (curTop1 - K) (hdrBase + 14) = _
            rw [Function.update_self, hsub_cur],
          fun j hj ↦ by
            rw [hsdtop2 j hj]
            change (seaweedRow _ wBlk _ _ K).1 j =
              (seaweedRow (vBot.getD p 0) wBlk (seaweedTop vBot wBlk p) (vBot.length - 1 - p) K).1 j
            rw [hsym_getD, hvBotLen]⟩,
        hsdMod, hsdC, by
          rw [hsdKeep brAns (Or.inr (by decide))]
          rfl,
        fun r hr hne ↦ (hsdKeep r (Or.inr (by omega))).trans (hscKeep r hr hne)⟩
    · have hc : ¬(Cond.lt brT0 brT1).Holds s7 := by
        rw [Cond.holds_lt, show s7.regs brT0 = p from rfl, show s7.regs brT1 = P from rfl]
        exact hlt
      let sd : Data 30 := s7.set brT4 0
      have hnop : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s7 sd 1 := by
        wram_exec [show s7.regs brZero = 0 from hs6C.hzero]
      refine ⟨sd, (ExecWithin.branch_neg hc hnop).mono (by omega), hs6_15,
        by change s6.mem (hdrBase + 1) = P; rw [hs6mem]; simpa [hvBotLen] using hs5hdr.h1,
        fun h ↦ absurd h hlt, hs6Mod,
        ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩, rfl, fun r hr hne ↦ by
          dsimp only [sd, s7]
          repeat rw [blk_set_hi hr (by decide)]
          exact (hs6Keep r hr hne).trans (hs5Keep18 r hr)⟩
  obtain ⟨s8, hs8, hs8_15, hs8_1, hs8_adv, hs8Mod, hs8C, hs8Ans, hs8Keep⟩ := hs8_ex
  have hFp1 : Fits width (p + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP1' : Fits width (P + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s9a : Data 30 := (((((s8.set brT4 15).set brT4 (hdrBase + 15)).set brT0 p).set brT0
    (p + 1)).write (hdrBase + 15) (p + 1))
  have hs9a : ExecWithin (B := .standard) width (ram[
      brT4 ← #15; brT4 ← brWork + brT4; brT0 ← *brT4;
      brT0 ← brT0 + brOne; *brT4 ← brT0 ]) s8 s9a 5 := by
    wram_exec [hs8Keep brWork (by decide) (by decide), hW, hs8_15, hs8C.hone]
  have hs9aKeep : ∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s9a.regs r = x.regs r := fun r hr hne ↦ by
    dsimp only [s9a]; repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
    exact hs8Keep r hr hne
  let y : Data 30 := (((s9a.set brT4 (hdrBase + 1)).set brT1 P).set brT1 (P + 1))
  have hm1' : s9a.mem (hdrBase + 1) = P := by
    change Function.update s8.mem (hdrBase + 15) (p + 1) (hdrBase + 1) = P
    rw [Function.update_of_ne (by omega)]; exact hs8_1
  have hs9b : ExecWithin (B := .standard) width
      (ram[ brT4 ← brWork + brOne; brT1 ← *brT4; brT1 ← brT1 + brOne ]) s9a y 3 := by
    wram_exec [hs9aKeep brWork (by decide) (by decide), hW, show s9a.regs brOne = 1 from hs8C.hone,
      hm1']
  have hExec : ExecWithin width brBlockRowStepCode x y
      (9 + ((5 * (B + K) + 7 * K + 8) + (10 + ((5 * (P + K) + 7 * K + 8) +
        (((Nat.log 2 vTop.length + 1) * (200 * vTop.length + 30) + 64 * vTop.length + 80) +
          ((120 * vTop.length + 60) + (5 + ((32 * B + 26) + (5 + 3))))))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9a.seq hs9b))))))))
  have hTrow : 9 + ((5 * (B + K) + 7 * K + 8) + (10 + ((5 * (P + K) + 7 * K + 8) +
      (((Nat.log 2 vTop.length + 1) * (200 * vTop.length + 30) + 64 * vTop.length + 80) +
        ((120 * vTop.length + 60) + (5 + ((32 * B + 26) + (5 + 3)))))))) ≤
      (Nat.log 2 B + 1) * (200 * B + 30) + 280 * B + 220 := by
    rw [hvTopLen]; clear * - hVhi hWhi; omega
  refine ⟨y, hExec.mono hTrow, rfl, rfl, by change s8.regs brAns = _; rw [hs8Ans, hs6Ans],
    by change Function.update s8.mem (hdrBase + 15) (p + 1) (hdrBase + 15) = p + 1; simp,
    fun hlt ↦ ⟨by
      change Function.update s8.mem (hdrBase + 15) (p + 1) (hdrBase + 14) = _
      rw [Function.update_of_ne (by omega)]; exact (hs8_adv hlt).1,
      fun j hj ↦ by
        change Function.update s8.mem (hdrBase + 15) (p + 1) (brTop2Base hdrBase B + j) = _
        rw [Function.update_of_ne (by simp only [brTop2Base_eq]; omega)]
        exact (hs8_adv hlt).2 j hj⟩,
    fun z hz ↦ by
      change Function.update s8.mem (hdrBase + 15) (p + 1) z = x.mem z
      rw [Function.update_of_ne (fun h ↦ hz (by
        rw [h]; simp only [S_row, Finset.mem_union, Block.mem_footprint, Block.Owns]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩)))))]
      exact hs8Mod z hz,
    ⟨hs8C.hzero, hs8C.hone, hs8C.htwo⟩, fun r hr hne ↦ by
      dsimp only [y, s9a]
      repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
      exact hs8Keep r hr hne⟩

/-- Exact `O(B^2 * (Nat.log 2 B + 1))` execution certificate for `brBlockSolveCode`: updates
`brAns ← max ans (lcsBRLength vBlk wBlk B)` while modifying only `hdrBase .. hdrBase +
brBlockWorkSize B - 1` and preserving `BrConstEnv` and all caller registers `18 ≤ r.1 ∧ r ≠ brAns`.
-/
public theorem exec_brBlockSolve {hdrBase vBlkBase wBlkBase B ans width : ℕ}
    {vBlk wBlk : List ℕ} {x : Data 30}
    (hB1 : 1 ≤ B) (hVlo : B ≤ vBlk.length) (hVhi : vBlk.length ≤ 2 * B)
    (hWlo : B ≤ wBlk.length) (hWhi : wBlk.length ≤ 2 * B)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase) (hBnd : x.regs brBound = B)
    (hA : x.regs brA = vBlkBase) (hB : x.regs brB = wBlkBase)
    (hCreg : x.regs brC = vBlk.length) (hDreg : x.regs brD = wBlk.length)
    (hAns : x.regs brAns = ans)
    (hMemV : ∀ i (hi : i < vBlk.length), x.mem (vBlkBase + i) = vBlk[i]'hi)
    (hMemW : ∀ j (hj : j < wBlk.length), x.mem (wBlkBase + j) = wBlk[j]'hj)
    (hDisjV : vBlkBase + vBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ vBlkBase)
    (hDisjW : wBlkBase + wBlk.length ≤ hdrBase ∨ hdrBase + brBlockWorkSize B ≤ wBlkBase)
    (hFitV : ∀ c ∈ vBlk, Fits width c) (hFitW : ∀ c ∈ wBlk, Fits width c)
    (hFit : Fits width (max (max (vBlkBase + vBlk.length + 4) (wBlkBase + wBlk.length + 4))
      (hdrBase + brBlockWorkSize B + 4 * B + 16))) :
    ∃ y, ExecWithin width brBlockSolveCode x y (1800 * (B * B) * (Nat.log 2 B + 1)) ∧
      y.regs brAns = max ans (lcsBRLength vBlk wBlk B) ∧
      Modifies (Block.mk hdrBase (brBlockWorkSize B)).footprint x.mem y.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → y.regs r = x.regs r) := by
  set vTop := vBlk.take B; set vBot := vBlk.drop B
  set K := wBlk.length; set P := vBlk.length - B; set Q := K - B
  set WBlk := (Block.mk hdrBase (brBlockWorkSize B)).footprint
  have hvTopLen : vTop.length = B := List.length_take_of_le hVlo
  have hvBotLen : vBot.length = P := List.length_drop
  have hFitW0 : Fits width (hdrBase + brBlockWorkSize B + 8) :=
    hFit.of_le (le_trans (by omega) (le_max_right _ _))
  obtain ⟨s1, hs1, hs1Hdr, hs1Tbl1, hs1Cur1, hs1Top2, hs1Pow, hs1Mod, hs1C, hs1Keep⟩ :=
    exec_brBlockSetup hB1 hVlo hVhi hWlo hWhi hC hW hBnd hA hB hCreg hDreg hMemV hMemW
      hDisjV hDisjW hFitV hFitW hFit
  have hF15 : Fits width 15 := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh15 : Fits width (hdrBase + 15) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFh1 : Fits width (hdrBase + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP : Fits width P := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  have hFP1 : Fits width (P + 1) := hFitW0.of_le (by simp only [brBlockWorkSize_eq]; omega)
  let s2a : Data 30 := ((((s1.set brT4 15).set brT4 (hdrBase + 15)).write (hdrBase + 15) 0).set
    brT0 0)
  have hs2a : ExecWithin (B := .standard) width
      (ram[ brT4 ← #15; brT4 ← brWork + brT4; *brT4 ← brZero; brT0 ← #0 ]) s1 s2a 4 := by
    wram_exec [hs1Keep brWork (by decide), hW, hs1C.hzero]
  have hs2aKeep : ∀ r : Fin 30, 18 ≤ r.1 → s2a.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2a]; repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
    exact hs1Keep r hr
  let s2 : Data 30 := (((s2a.set brT4 (hdrBase + 1)).set brT1 P).set brT1 (P + 1))
  have hm1' : s2a.mem (hdrBase + 1) = P := by
    change Function.update s1.mem (hdrBase + 15) 0 (hdrBase + 1) = P
    rw [Function.update_of_ne (by omega)]; simpa [hvBotLen] using hs1Hdr.h1
  have hs2b : ExecWithin (B := .standard) width
      (ram[ brT4 ← brWork + brOne; brT1 ← *brT4; brT1 ← brT1 + brOne ]) s2a s2 3 := by
    wram_exec [hs2aKeep brWork (by decide), hW, show s2a.regs brOne = 1 from hs1C.hone, hm1']
  have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2, s2a]
    repeat (first | rw [blk_write_regs] | rw [blk_set_hi hr (by decide)])
    exact hs1Keep r hr
  have hs2Mod : Modifies WBlk x.mem s2.mem := fun z hz ↦ by
    change Function.update s1.mem (hdrBase + 15) 0 z = x.mem z
    rw [Function.update_of_ne (fun h ↦ hz (by
      rw [h]; simp only [WBlk, Block.mem_footprint, Block.Owns, brBlockWorkSize_eq]; omega))]
    exact hs1Mod z hz
  set rowSup : ℕ → ℕ := fun p ↦ (Finset.range (Q + 1)).sup fun q ↦
    lcsLength ((vBlk.drop p).take B) ((wBlk.drop q).take B)
  let RowInv (s : Data 30) : Prop :=
    ∃ p ≤ P + 1, s.regs brT0 = p ∧ s.regs brT1 = P + 1 ∧
      s.regs brAns = max ans ((Finset.range p).sup rowSup) ∧
      s.mem (hdrBase + 15) = p ∧
      BrBlockHdr hdrBase (vBlkBase + B) wBlkBase vTop vBot wBlk s.mem ∧
      (∀ r ≤ B, ∀ j < K, s.mem (brTop1Base hdrBase B + r * K + j) =
        seaweedTop vTop.reverse wBlk.reverse r j) ∧
      (∀ t ≤ Nat.log 2 Q, s.mem (brPowBase hdrBase B + t) = 2 ^ t) ∧
      (p ≤ P → s.mem (hdrBase + 14) = brTop1Base hdrBase B + (B - p) * K ∧
        ∀ j < K, s.mem (brTop2Base hdrBase B + j) = seaweedTop vBot wBlk p j) ∧
      Modifies WBlk x.mem s.mem ∧ BrConstEnv s ∧
      (∀ r : Fin 30, 18 ≤ r.1 → r ≠ brAns → s.regs r = x.regs r)
  set rowCost := (Nat.log 2 B + 1) * (200 * B + 30) + 280 * B + 224
  let RowPhi (s : Data 30) : ℕ := (P + 1 - s.regs brT0) * rowCost
  have hR0 : RowInv s2 := ⟨0, Nat.zero_le _, rfl, rfl,
    by rw [hs2Keep brAns (by decide), hAns, Finset.range_zero, Finset.sup_empty]
       exact (max_eq_left (Nat.zero_le _)).symm,
    by simp [s2, s2a],
    hs1Hdr.of_keep fun a ha ↦ by
      change Function.update s1.mem (hdrBase + 15) 0 a = s1.mem a
      rw [Function.update_of_ne (by rcases ha with ⟨_, _⟩ | _ <;> omega)],
    fun r hr j hj ↦ by
      change Function.update s1.mem (hdrBase + 15) 0 _ = _
      rw [Function.update_of_ne (by simp only [brTop1Base_eq]; omega)]; exact hs1Tbl1 r hr j hj,
    fun t ht ↦ by
      change Function.update s1.mem (hdrBase + 15) 0 _ = _
      rw [Function.update_of_ne (by simp only [brPowBase_eq]; omega)]; exact hs1Pow t ht,
    fun _ ↦ ⟨by
      change Function.update s1.mem (hdrBase + 15) 0 (hdrBase + 14) = _
      rw [Function.update_of_ne (by omega), Nat.sub_zero]; exact hs1Cur1,
      fun j hj ↦ by
        change Function.update s1.mem (hdrBase + 15) 0 (brTop2Base hdrBase B + j) = _
        rw [Function.update_of_ne (by simp only [brTop2Base_eq]; omega)]; exact hs1Top2 j hj⟩,
    hs2Mod, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, fun r hr _ ↦ hs2Keep r hr⟩
  obtain ⟨y, hy, ⟨pEnd, _, hy0, hy1, hyAns, _, _, _, _, _, hyMod, hyC, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brT1)
      (body := brBlockRowStepCode) RowInv RowPhi
      (fun s ⟨p, hpLe, hs0, hs1', hsAns, hs15, hsHdr, hsTbl1, hsPow, hsCur, hsMod, hsC,
          hsKeep⟩ hc ↦ by
        have hpP : p ≤ P := by rw [Cond.holds_lt, hs0, hs1'] at hc; omega
        have ⟨hsCur1, hsTop2⟩ := hsCur hpP
        obtain ⟨s', hs', hs'0, hs'1, hs'Ans, hs'15, hs'adv, hs'Mod0, hs'C, hs'Keep⟩ :=
          exec_brBlockRowStep (x := s) hB1 hVlo hVhi hWlo hWhi hpP hsC
            ((hsKeep brWork (by decide) (by decide)).trans hW) hsAns hsHdr hsTbl1 hsCur1 hs15
            hsTop2 hsPow
            (fun i hi ↦ (hsMod _ (by
              simp only [WBlk, Block.mem_footprint, Block.Owns] at hDisjV ⊢; omega)).trans
              (hMemV i hi))
            (fun j hj ↦ (hsMod _ (by
              simp only [WBlk, Block.mem_footprint, Block.Owns] at hDisjW ⊢; omega)).trans
              (hMemW j hj))
            hDisjV hDisjW hFitV hFitW hFit
        have hs'Mod : Modifies WBlk x.mem s'.mem := fun z hz ↦
          (hs'Mod0 z fun hzm ↦ hz (by
            simp only [WBlk, Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
              brPos1Base_eq, brPos2Base_eq, brOptBase_eq, brBlockWorkSize_eq] at hzm ⊢
            rcases hzm with (((h | h) | h) | h) | h <;> omega)).trans (hsMod z hz)
        have hs'Ans' : s'.regs brAns = max ans ((Finset.range (p + 1)).sup rowSup) := by
          rw [hs'Ans, max_assoc]; congr 1
          symm; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
        refine ⟨s', (Nat.log 2 B + 1) * (200 * B + 30) + 280 * B + 220, hs',
          ⟨p + 1, by omega, hs'0, hs'1, hs'Ans', hs'15,
           hsHdr.of_keep fun a ha ↦ hs'Mod0 a (by
             simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
               brPos1Base_eq,
               brPos2Base_eq, brOptBase_eq]; rcases ha with ⟨_, _⟩ | _ <;> omega),
           fun r hr j hj ↦ (hs'Mod0 _ (by
             simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
               brPos1Base_eq,
               brPos2Base_eq, brOptBase_eq, brTop1Base_eq]; omega)).trans (hsTbl1 r hr j hj),
           fun t ht ↦ (hs'Mod0 _ (by
             simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, brTop2Base_eq,
               brPos1Base_eq,
               brPos2Base_eq, brOptBase_eq, brPowBase_eq]; omega)).trans (hsPow t ht),
           fun hle ↦ hs'adv (by omega), hs'Mod, hs'C,
           fun r hr hne ↦ (hs'Keep r hr hne).trans (hsKeep r hr hne)⟩, by
          dsimp only [RowPhi]; rw [hs0, hs'0]
          have hsub : P + 1 - p = (P + 1 - (p + 1)) + 1 := by omega
          have hmul : (P + 1 - (p + 1) + 1) * rowCost =
              (P + 1 - (p + 1)) * rowCost + rowCost := by rw [Nat.add_mul, Nat.one_mul]
          rw [hsub, hmul]; unfold rowCost; clear * -; omega⟩) hR0
  have hpEndEq : pEnd = P + 1 := by rw [Cond.holds_lt, hy0, hy1] at hstop; omega
  rw [hpEndEq] at hyAns
  have hEqLcs : (Finset.range (P + 1)).sup rowSup = lcsBRLength vBlk wBlk B :=
    (lcsBRLength_eq_sup_block_factors hVlo hWlo).symm
  have hPhi0 : RowPhi s2 ≤ (2 * B) * rowCost := by
    dsimp only [RowPhi]; rw [show s2.regs brT0 = 0 from rfl, Nat.sub_zero]
    exact Nat.mul_le_mul_right rowCost (by omega)
  have hT_all : (32 * (B * B) + 90 * B + 130) + (4 + (3 + (RowPhi s2 + 2))) ≤
      1800 * (B * B) * (Nat.log 2 B + 1) := by
    have hL : 1 ≤ Nat.log 2 B + 1 := Nat.succ_pos _
    have h1 : B ≤ B * B := Nat.le_mul_self B
    have h2 : 1 ≤ B * B := Nat.mul_pos hB1 hB1
    have hrc : rowCost ≤ 734 * B * (Nat.log 2 B + 1) := by
      unfold rowCost
      have h280 : 280 * B + 224 ≤ (280 * B + 224) * (Nat.log 2 B + 1) :=
        Nat.le_mul_of_pos_right _ hL
      have h504 : (200 * B + 30) * (Nat.log 2 B + 1) + (280 * B + 224) * (Nat.log 2 B + 1) ≤
          734 * B * (Nat.log 2 B + 1) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by clear * - hB1; omega)
      have hcomm : (Nat.log 2 B + 1) * (200 * B + 30) = (200 * B + 30) * (Nat.log 2 B + 1) :=
        Nat.mul_comm _ _
      clear * - h280 h504 hcomm; omega
    have hphi2 : (2 * B) * rowCost ≤ 1468 * (B * B) * (Nat.log 2 B + 1) := by
      have hm := Nat.mul_le_mul_left (2 * B) hrc
      rw [show 2 * B * (734 * B * (Nat.log 2 B + 1)) = 1468 * (B * B) * (Nat.log 2 B + 1) by
        ring] at hm
      exact hm
    have hsetup_le : 32 * (B * B) + 90 * B + 139 ≤ 332 * (B * B) * (Nat.log 2 B + 1) := by
      have h3 : 32 * (B * B) + 90 * B + 139 ≤ 332 * (B * B) := by
        clear * - hB1 h1 h2; omega
      exact h3.trans (Nat.le_mul_of_pos_right _ hL)
    have hsum : 1468 * (B * B) * (Nat.log 2 B + 1) + 332 * (B * B) * (Nat.log 2 B + 1) =
        1800 * (B * B) * (Nat.log 2 B + 1) := by ring
    clear * - hPhi0 hphi2 hsetup_le hsum; omega
  have hExec : ExecWithin width brBlockSolveCode x y
      ((32 * (B * B) + 90 * B + 130) + (4 + (3 + (RowPhi s2 + 2)))) :=
        hs1.seq (hs2a.seq (hs2b.seq hy))
  exact ⟨y, hExec.mono hT_all, by rw [hyAns, hEqLcs], hyMod, hyC, hyKeep⟩

end Papers.arxiv_2304_05270
