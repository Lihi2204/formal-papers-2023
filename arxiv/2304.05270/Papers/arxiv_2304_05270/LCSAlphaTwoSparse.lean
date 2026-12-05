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
public import Papers.arxiv_2304_05270.LCSAlphaRSparse
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Dynamic 2D Square Sparse Table Word-RAM Engine for `LCS-Σ`

Implements the `O(N * σ * (log N + 1))` dynamic 2D Range Maximum Query branch of Section 3.3
(`sec:alphc`, `main.tex:493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`)
for two-sided symbol gap constraints (`LCS-Σ`), maintaining `σ` disjoint dynamic 2D square sparse
tables over the `σ` symbol-indexed DP matrices `alphaDP v w σ leftFn rightFn p`.

## Main definitions

* `AlphaTwoReadOnly`: read-only memory invariant for `alphaTwoSparseCode`.
* `alphaTwoSparseCode`: `O(N * σ * (log n + 1))` Word-RAM DP engine for `LCS-Σ`.

## Main results

* `exec_alphaTwoSparse`: exact correctness and `O(N * σ * (log n + 1))` time certificate.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-- One iteration `p < σ` of the query loop for `LCS-Σ` sparse-table engine. -/
private def alphaTwoSparseQueryStepCode : Code .standard 30 :=
  .seq (ram[
      spT0 ← spVBase + spI; spT0 ← *spT0;
      spT1 ← *spGCBase; spT2 ← spLoop + spLoop; spT1 ← spT1 + spT2 ])
    (.seq (ram[
        spArg1 ← *spT1; spT1 ← spT1 + spOne; spArg2 ← *spT1;
        spT1 ← spGCBase + spOne; spT1 ← *spT1 ])
      (.seq (ram[
          spT2 ← spT0 + spT0; spT1 ← spT1 + spT2;
          spT3 ← *spT1; spT1 ← spT1 + spOne; spT4 ← *spT1 ])
        (.seq (.branch (.lt spArg1 spT3) (ram[ spArg1 ← spT3 ]) (ram[ spT0 ← spZero ]))
          (.seq (.branch (.lt spT4 spArg2) (ram[ spArg2 ← spT4 ]) (ram[ spT0 ← spZero ]))
            (.seq (.branch (.lt spArg2 spArg1)
                (ram[ spT0 ← spZero ])
                (.seq (ram[ spArg1 ← spArg1 + spOne; spArg2 ← spArg2 + spOne ])
                  (.seq sqSparseQueryCode
                    (.seq (ram[ spRes ← spRes + spOne ])
                      (.branch (.lt spBest spRes)
                        (ram[ spBest ← spRes ])
                        (ram[ spT0 ← spZero ]))))))
              (ram[
                spT0 ← #3; spT0 ← spGCBase + spT0; spT0 ← *spT0;
                spBase ← spBase + spT0; spLoop ← spLoop + spOne ]))))))

/-- One iteration `p < σ` of the update loop for `LCS-Σ` sparse-table engine. -/
private def alphaTwoSparseUpdateStepCode : Code .standard 30 :=
  .seq (ram[ spT0 ← spVBase + spI; spT0 ← *spT0 ])
    (.seq (.branch (.eq spLoop spT0) (ram[ spArg1 ← spBest ]) (ram[ spArg1 ← #0 ]))
      (.seq sqSparseUpdateCode
        (ram[
          spT0 ← #3; spT0 ← spGCBase + spT0; spT0 ← *spT0;
          spBase ← spBase + spT0; spLoop ← spLoop + spOne ])))

/-- One cell step `(i, j) → (i, j + 1)` of the `LCS-Σ` multi-sparse-table engine. -/
private def alphaTwoSparseCellCode : Code .standard 30 :=
  .seq (ram[
      spT0 ← spVBase + spI; spT0 ← *spT0;
      spT1 ← spWBase + spJ; spT1 ← *spT1;
      spBest ← #0 ])
    (.seq (.branch (.eq spT0 spT1)
        (.seq (ram[
            spBest ← #1; spLoop ← #0;
            spT0 ← spGCBase + spTwo; spBase ← *spT0 ])
          (.seq (.loop (.lt spLoop spSigma) alphaTwoSparseQueryStepCode)
            (.branch (.lt spAns spBest) (ram[ spAns ← spBest ]) (ram[ spT0 ← spZero ]))))
        (ram[ spT0 ← spZero ]))
      (.seq (ram[ spLoop ← #0; spT0 ← spGCBase + spTwo; spBase ← *spT0 ])
        (.seq (.loop (.lt spLoop spSigma) alphaTwoSparseUpdateStepCode)
          (ram[ spJ ← spJ + spOne ]))))

/-- Full `O(N * σ * (log n + 1))` multi-sparse-table DP engine for `LCS-Σ`. -/
public def alphaTwoSparseCode : Code .standard 30 :=
  .seq (ram[ spI ← #0; spAns ← #0 ])
    (.loop (.lt spI spM)
      (.seq (ram[ spJ ← #0 ])
        (.seq (.loop (.lt spJ spN) alphaTwoSparseCellCode)
          (ram[ spI ← spI + spOne ]))))

/-- Read-only memory invariant for `alphaTwoSparseCode` (`σ` disjoint square sparse tables at
`tblBase + p * sqSparseSize m n`). -/
public structure AlphaTwoReadOnly
    (vBase wBase leftBase rightBase logBase powBase hdrBase tblBase : ℕ)
    (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint) (mem : ℕ → ℕ) : Prop where
  /-- `v[i]` at `vBase + i`. -/
  hv : ∀ i (hi : i < v.length), mem (vBase + i) = v[i]'hi
  /-- `w[j]` at `wBase + j`. -/
  hw : ∀ j (hj : j < w.length), mem (wBase + j) = w[j]'hj
  /-- `leftFn p` at `leftBase + 2 * p`, `+ 1`. -/
  hleft : ∀ p < σ,
    mem (leftBase + 2 * p) = (leftFn p).lower ∧ mem (leftBase + 2 * p + 1) = (leftFn p).upper
  /-- `rightFn a` at `rightBase + 2 * a`, `+ 1`. -/
  hright : ∀ a < σ,
    mem (rightBase + 2 * a) = (rightFn a).lower ∧ mem (rightBase + 2 * a + 1) = (rightFn a).upper
  /-- 4-word read-only header at `hdrBase`. -/
  hhdr : mem hdrBase = leftBase ∧ mem (hdrBase + 1) = rightBase ∧
    mem (hdrBase + 2) = tblBase ∧ mem (hdrBase + 3) = sqSparseSize v.length w.length
  /-- Precomputed `logTab` and `pow2Tab`. -/
  hlog : SqLogTables logBase powBase w.length mem
  /-- Disjointness of `v`. -/
  hdv : vBase + v.length ≤ tblBase
  /-- Disjointness of `w`. -/
  hdw : wBase + w.length ≤ tblBase
  /-- Disjointness of `leftC`. -/
  hdleft : leftBase + 2 * σ ≤ tblBase
  /-- Disjointness of `rightC`. -/
  hdright : rightBase + 2 * σ ≤ tblBase
  /-- Disjointness of `logTab`. -/
  hdlog : logBase + (w.length + 1) ≤ tblBase
  /-- Disjointness of `pow2Tab`. -/
  hdpow : powBase + (Nat.log 2 w.length + 1) ≤ tblBase
  /-- Disjointness of 4-word header. -/
  hdhdr : hdrBase + 4 ≤ tblBase

/-- Preservation of `AlphaTwoReadOnly` under writes inside `Block.mk tblBase (σ * sqSparseSize)`. -/
private theorem AlphaTwoReadOnly.of_modifies
    {vBase wBase leftBase rightBase logBase powBase hdrBase tblBase : ℕ}
    {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint} {m₁ m₂ : ℕ → ℕ}
    (h : AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn m₁)
    (hmod : Modifies (Block.mk tblBase (σ * sqSparseSize v.length w.length)).footprint m₁ m₂) :
    AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn m₂ where
  hv i hi := by
    rw [hmod (vBase + i) (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdv; omega)]
    exact h.hv i hi
  hw j hj := by
    rw [hmod (wBase + j) (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdw; omega)]
    exact h.hw j hj
  hleft p hp := by
    rw [hmod (leftBase + 2 * p)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdleft; omega),
      hmod (leftBase + 2 * p + 1)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdleft; omega)]
    exact h.hleft p hp
  hright a ha := by
    rw [hmod (rightBase + 2 * a)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdright; omega),
      hmod (rightBase + 2 * a + 1)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdright; omega)]
    exact h.hright a ha
  hhdr := ⟨by
      rw [hmod hdrBase (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdhdr; omega)]
      exact h.hhdr.1,
    by rw [hmod (hdrBase + 1)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdhdr; omega)]
       exact h.hhdr.2.1,
    by rw [hmod (hdrBase + 2)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdhdr; omega)]
       exact h.hhdr.2.2.1,
    by rw [hmod (hdrBase + 3)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdhdr; omega)]
       exact h.hhdr.2.2.2⟩
  hlog := h.hlog.of_modifies (Or.inl h.hdlog) (Or.inl h.hdpow) hmod
  hdv := h.hdv
  hdw := h.hdw
  hdleft := h.hdleft
  hdright := h.hdright
  hdlog := h.hdlog
  hdpow := h.hdpow
  hdhdr := h.hdhdr

/-- Execution certificate for one query step `p < σ` in `alphaTwoSparseQueryStepCode`. -/
private theorem exec_alphaTwoSparseQueryStep
    {vBase wBase leftBase rightBase logBase powBase hdrBase tblBase σ i j p curBest width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hmn : v.length ≤ w.length) (hi : i < v.length) (hj : j < w.length) (hp : p < σ)
    (hva : ∀ a ∈ v, a < σ)
    (hleftV : ∀ a < σ, (leftFn a).Valid w.length)
    (hrightV : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x) (hBase : x.regs spBase = tblBase + p * sqSparseSize v.length w.length)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hVB : x.regs spVBase = vBase)
    (hHB : x.regs spGCBase = hdrBase) (hSig : x.regs spSigma = σ)
    (hLoop : x.regs spLoop = p) (hBest : x.regs spBest = curBest)
    (hRO : AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn x.mem)
    (hPre : SqSparsePrefix (tblBase + p * sqSparseSize v.length w.length) v.length w.length
      (alphaDP v w σ leftFn rightFn p) i j x.mem)
    (hFit : Fits width (tblBase + σ * sqSparseSize v.length w.length + 2 * w.length + 8)) :
    let a := v[i]'hi
    let lo := max (leftFn p).lower (rightFn a).lower
    let hi' := min (leftFn p).upper (rightFn a).upper
    let cand := if lo ≤ hi' then
      1 + rectWindowMax (alphaDP v w σ leftFn rightFn p) (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j
      else 0
    ∃ y, ExecWithin width alphaTwoSparseQueryStepCode x y 94 ∧
      y.mem = x.mem ∧
      y.regs spBase = tblBase + (p + 1) * sqSparseSize v.length w.length ∧
      y.regs spLoop = p + 1 ∧
      y.regs spBest = max curBest cand ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spLoop → r ≠ spBest → y.regs r = x.regs r) := by
  intro a lo hi' cand
  set m := v.length
  set n := w.length
  set S := sqSparseSize m n
  have ha_lt : a < σ := hva a (List.getElem_mem hi)
  have hS_le : (p + 1) * S ≤ σ * S := Nat.mul_le_mul_right S hp
  have hS_mul : p * S + S = (p + 1) * S := by ring
  have hFlv := hleftV p hp
  have hFrv := hrightV a ha_lt
  have hF_base : Fits width (tblBase + (p + 1) * S + 2 * n + 8) := hFit.of_le (by omega)
  have hF_l : Fits width (leftBase + (p + p) + 1) := hFit.of_le (by have := hRO.hdleft; omega)
  have hF_r : Fits width (rightBase + (a + a) + 1) := hFit.of_le (by have := hRO.hdright; omega)
  have hF_hdr3 : Fits width (hdrBase + 3) := hFit.of_le (by have := hRO.hdhdr; omega)
  have hF_v : Fits width (vBase + i) := hFit.of_le (by have := hRO.hdv; omega)
  have hF_lp : Fits width (p + 1) := hFit.of_le (by have := hRO.hdleft; omega)
  have hF_lo1 : Fits width (lo + 1) := hFit.of_le (by
    have := hFlv.1; have := hFlv.2; have := hFrv.1; have := hFrv.2; dsimp [lo]; omega)
  have hF_hi1 : Fits width (hi' + 1) := hFit.of_le (by
    have := hFlv.2; have := hFrv.2; dsimp [hi']; omega)
  have hF_ll : Fits width (leftFn p).lower := hFit.of_le (by have := hFlv.1; have := hFlv.2; omega)
  have hF_lu : Fits width (leftFn p).upper := hFit.of_le (by have := hFlv.2; omega)
  have hF_rl : Fits width (rightFn a).lower := hFit.of_le (by have := hFrv.1; have := hFrv.2; omega)
  have hF_ru : Fits width (rightFn a).upper := hFit.of_le (by have := hFrv.2; omega)
  have hp1 : ∃ s1, ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← *spGCBase; spT2 ← spLoop + spLoop; spT1 ← spT1 + spT2 ]) x s1 5 ∧
      s1.mem = x.mem ∧ s1.regs spT0 = a ∧ s1.regs spT1 = leftBase + (p + p) ∧
      (∀ r : Fin 30, r ≠ spT0 → r ≠ spT1 → r ≠ spT2 → s1.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← *spGCBase; spT2 ← spLoop + spLoop; spT1 ← spT1 + spT2 ]) x
        (((((x.set spT0 (vBase + i)).set spT0 a).set spT1 leftBase).set
          spT2 (p + p)).set spT1 (leftBase + (p + p))) 5 := by
      wram_exec [hVB, hI, hRO.hv i hi, hHB, hRO.hhdr.1, hLoop]
    exact ⟨_, hst, rfl, rfl, rfl, fun r h0 h1 h2 ↦ by simp [Data.set, h0, h1, h2]⟩
  obtain ⟨s1, hs1, hs1mem, hs1T0, hs1T1, hs1Keep⟩ := hp1
  have hm_ll : s1.mem (leftBase + (p + p)) = (leftFn p).lower := by
    rw [hs1mem, show leftBase + (p + p) = leftBase + 2 * p by omega]; exact (hRO.hleft p hp).1
  have hm_lu : s1.mem (leftBase + (p + p) + 1) = (leftFn p).upper := by
    rw [hs1mem, show leftBase + (p + p) + 1 =
      leftBase + 2 * p + 1 by omega]; exact (hRO.hleft p hp).2
  have hp2 : ∃ s2, ExecWithin (B := .standard) width (ram[
        spArg1 ← *spT1; spT1 ← spT1 + spOne; spArg2 ← *spT1;
        spT1 ← spGCBase + spOne; spT1 ← *spT1 ]) s1 s2 5 ∧
      s2.mem = x.mem ∧ s2.regs spArg1 = (leftFn p).lower ∧ s2.regs spArg2 = (leftFn p).upper ∧
      s2.regs spT1 = rightBase ∧
      (∀ r : Fin 30, r ≠ spArg1 → r ≠ spArg2 → r ≠ spT1 → s2.regs r = s1.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        spArg1 ← *spT1; spT1 ← spT1 + spOne; spArg2 ← *spT1;
        spT1 ← spGCBase + spOne; spT1 ← *spT1 ]) s1
        (((((s1.set spArg1 (leftFn p).lower).set spT1 (leftBase + (p + p) + 1)).set
          spArg2 (leftFn p).upper).set spT1 (hdrBase + 1)).set spT1 rightBase) 5 := by
      wram_exec [hs1T1, hm_ll,
        (hs1Keep spOne (by decide) (by decide) (by decide)).trans hC.hone, hm_lu,
        (hs1Keep spGCBase (by decide) (by decide) (by decide)).trans hHB,
        hs1mem.symm ▸ hRO.hhdr.2.1]
    exact ⟨_, hst, hs1mem, rfl, rfl, rfl, fun r ha1 ha2 h1 ↦ by simp [Data.set, ha1, ha2, h1]⟩
  obtain ⟨s2, hs2, hs2mem, hs2A1, hs2A2, hs2T1, hs2Keep⟩ := hp2
  have hm_rl : s2.mem (rightBase + (a + a)) = (rightFn a).lower := by
    rw [hs2mem, show rightBase + (a + a) = rightBase + 2 * a by omega]; exact (hRO.hright a ha_lt).1
  have hm_ru : s2.mem (rightBase + (a + a) + 1) = (rightFn a).upper := by
    rw [hs2mem, show rightBase + (a + a) + 1 = rightBase + 2 * a + 1 by omega]
    exact (hRO.hright a ha_lt).2
  have hp3 : ∃ s3, ExecWithin (B := .standard) width (ram[
        spT2 ← spT0 + spT0; spT1 ← spT1 + spT2;
        spT3 ← *spT1; spT1 ← spT1 + spOne; spT4 ← *spT1 ]) s2 s3 5 ∧
      s3.mem = x.mem ∧ s3.regs spT3 = (rightFn a).lower ∧ s3.regs spT4 = (rightFn a).upper ∧
      s3.regs spArg1 = (leftFn p).lower ∧ s3.regs spArg2 = (leftFn p).upper ∧
      (∀ r : Fin 30, r.1 < 12 → s3.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s3.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        spT2 ← spT0 + spT0; spT1 ← spT1 + spT2;
        spT3 ← *spT1; spT1 ← spT1 + spOne; spT4 ← *spT1 ]) s2
        (((((s2.set spT2 (a + a)).set spT1 (rightBase + (a + a))).set
          spT3 (rightFn a).lower).set spT1 (rightBase + (a + a) + 1)).set
          spT4 (rightFn a).upper) 5 := by
      wram_exec [(hs2Keep spT0 (by decide) (by decide) (by decide)).trans hs1T0, hs2T1, hm_rl,
        (hs2Keep spOne (by decide) (by decide) (by decide)).trans
          ((hs1Keep spOne (by decide) (by decide) (by decide)).trans hC.hone), hm_ru]
    refine ⟨_, hst, hs2mem, rfl, rfl, hs2A1, hs2A2, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hne : r ≠ spT1 ∧ r ≠ spT2 ∧ r ≠ spT3 ∧ r ≠ spT4 ∧ r ≠ spArg1 ∧ r ≠ spArg2 ∧
          r ≠ spT0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [Data.set, Function.update_of_ne hne.2.2.2.1, Function.update_of_ne hne.1,
        Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.1]
      exact (hs2Keep r hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.1).trans
        (hs1Keep r hne.2.2.2.2.2.2 hne.1 hne.2.1)
    · have hne : r ≠ spT1 ∧ r ≠ spT2 ∧ r ≠ spT3 ∧ r ≠ spT4 ∧ r ≠ spArg1 ∧ r ≠ spArg2 ∧
          r ≠ spT0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [Data.set, Function.update_of_ne hne.2.2.2.1, Function.update_of_ne hne.1,
        Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.1]
      exact (hs2Keep r hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.1).trans
        (hs1Keep r hne.2.2.2.2.2.2 hne.1 hne.2.1)
  obtain ⟨s3, hs3, hs3mem, hs3T3, hs3T4, hs3A1, hs3A2, hs3Low, hs3Hi⟩ := hp3
  have hs3Zero : s3.regs spZero = 0 := (hs3Low spZero (by decide)).trans hC.hzero
  have hbrLo : ∃ s4, ExecWithin (B := .standard) width
        (.branch (.lt spArg1 spT3) (ram[ spArg1 ← spT3 ]) (ram[ spT0 ← spZero ])) s3 s4 3 ∧
      s4.mem = x.mem ∧ s4.regs spArg1 = lo ∧ s4.regs spArg2 = (leftFn p).upper ∧
      s4.regs spT4 = (rightFn a).upper ∧
      (∀ r : Fin 30, r.1 < 12 → s4.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s4.regs r = x.regs r) := by
    by_cases hlt : (leftFn p).lower < (rightFn a).lower
    · have hc : (Cond.lt spArg1 spT3).Holds s3 := by rw [Cond.holds_lt, hs3A1, hs3T3]; exact hlt
      have hmv : ExecWithin (B := .standard) width (ram[ spArg1 ← spT3 ]) s3
          (s3.set spArg1 (rightFn a).lower) 1 := by wram_exec [hs3T3]
      refine ⟨s3.set spArg1 (rightFn a).lower, (ExecWithin.branch_pos hc hmv).mono (by omega),
        hs3mem, by dsimp [lo]; change (rightFn a).lower = _; omega, hs3A2, hs3T4,
        fun r hr ↦ by
          have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs3Low r hr,
        fun r hr ↦ by
          have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs3Hi r hr⟩
    · have hc : ¬(Cond.lt spArg1 spT3).Holds s3 := by rw [Cond.holds_lt, hs3A1, hs3T3]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) s3 (s3.set spT0 0) 1 := by
        wram_exec [hs3Zero]
      refine ⟨s3.set spT0 0, (ExecWithin.branch_neg hc hnp).mono (by omega), hs3mem,
        by change s3.regs spArg1 = lo; rw [hs3A1]; dsimp [lo]; omega, hs3A2, hs3T4,
        fun r hr ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs3Low r hr,
        fun r hr ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs3Hi r hr⟩
  obtain ⟨s4, hs4, hs4mem, hs4A1, hs4A2, hs4T4, hs4Low, hs4Hi⟩ := hbrLo
  have hs4Zero : s4.regs spZero = 0 := (hs4Low spZero (by decide)).trans hC.hzero
  have hbrHi : ∃ s5, ExecWithin (B := .standard) width
        (.branch (.lt spT4 spArg2) (ram[ spArg2 ← spT4 ]) (ram[ spT0 ← spZero ])) s4 s5 3 ∧
      s5.mem = x.mem ∧ s5.regs spArg1 = lo ∧ s5.regs spArg2 = hi' ∧
      (∀ r : Fin 30, r.1 < 12 → s5.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s5.regs r = x.regs r) := by
    by_cases hlt : (rightFn a).upper < (leftFn p).upper
    · have hc : (Cond.lt spT4 spArg2).Holds s4 := by rw [Cond.holds_lt, hs4T4, hs4A2]; exact hlt
      have hmv : ExecWithin (B := .standard) width (ram[ spArg2 ← spT4 ]) s4
          (s4.set spArg2 (rightFn a).upper) 1 := by wram_exec [hs4T4]
      refine ⟨s4.set spArg2 (rightFn a).upper, (ExecWithin.branch_pos hc hmv).mono (by omega),
        hs4mem, hs4A1, by dsimp [hi']; change (rightFn a).upper = _; omega,
        fun r hr ↦ by
          have hne : r ≠ spArg2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs4Low r hr,
        fun r hr ↦ by
          have hne : r ≠ spArg2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs4Hi r hr⟩
    · have hc : ¬(Cond.lt spT4 spArg2).Holds s4 := by rw [Cond.holds_lt, hs4T4, hs4A2]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) s4 (s4.set spT0 0) 1 := by
        wram_exec [hs4Zero]
      refine ⟨s4.set spT0 0, (ExecWithin.branch_neg hc hnp).mono (by omega), hs4mem, hs4A1,
        by change s4.regs spArg2 = hi'; rw [hs4A2]; dsimp [hi']; omega,
        fun r hr ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs4Low r hr,
        fun r hr ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs4Hi r hr⟩
  obtain ⟨s5, hs5, hs5mem, hs5A1, hs5A2, hs5Low, hs5Hi⟩ := hbrHi
  have hs5C : SpConstEnv s5 :=
    ⟨(hs5Low spZero (by decide)).trans hC.hzero,
     (hs5Low spOne (by decide)).trans hC.hone,
     (hs5Low spTwo (by decide)).trans hC.htwo⟩
  have hbrQ : ∃ s6, ExecWithin (B := .standard) width
        (.branch (.lt spArg2 spArg1)
          (ram[ spT0 ← spZero ])
          (.seq (ram[ spArg1 ← spArg1 + spOne; spArg2 ← spArg2 + spOne ])
            (.seq sqSparseQueryCode
              (.seq (ram[ spRes ← spRes + spOne ])
                (.branch (.lt spBest spRes) (ram[ spBest ← spRes ]) (ram[ spT0 ← spZero ]))))))
        s5 s6 64 ∧
      s6.mem = x.mem ∧ s6.regs spBest = max curBest cand ∧
      SpConstEnv s6 ∧
      (∀ r : Fin 30, r.1 < 12 → s6.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spBest → s6.regs r = x.regs r) := by
    by_cases hlt : hi' < lo
    · have hc : (Cond.lt spArg2 spArg1).Holds s5 := by rw [Cond.holds_lt, hs5A1, hs5A2]; exact hlt
      have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) s5 (s5.set spT0 0) 1 := by
        wram_exec [hs5C.hzero]
      have hcand0 : cand = 0 := by dsimp [cand]; rw [ite_eq_right (by omega)]
      refine ⟨s5.set spT0 0, (ExecWithin.branch_pos hc hnp).mono (by omega), hs5mem,
        by rw [hcand0]; change s5.regs spBest = _; rw [hs5Hi spBest (by decide), hBest]; omega,
        ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩,
        fun r hr ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs5Low r hr,
        fun r hr _ ↦ by
          have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs5Hi r hr⟩
    · have hc : ¬(Cond.lt spArg2 spArg1).Holds s5 := by rw [Cond.holds_lt, hs5A1, hs5A2]; exact hlt
      have hlohi : lo ≤ hi' := by omega
      have hadd : ExecWithin (B := .standard) width
          (ram[ spArg1 ← spArg1 + spOne; spArg2 ← spArg2 + spOne ]) s5
          ((s5.set spArg1 (lo + 1)).set spArg2 (hi' + 1)) 2 := by
        wram_exec [hs5A1, hs5A2, hs5C.hone]
      let sa := (s5.set spArg1 (lo + 1)).set spArg2 (hi' + 1)
      have hsaLow : ∀ r : Fin 30, r.1 < 12 → sa.regs r = x.regs r := fun r hr ↦ by
        have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        have h2 : r ≠ spArg2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
        simp only [sa, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
        exact hs5Low r hr
      have hsaHi : ∀ r : Fin 30, 23 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
        have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        have h2 : r ≠ spArg2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
        simp only [sa, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
        exact hs5Hi r hr
      have hFitQ : Fits width (max (tblBase + p * S + S + 2 * n + 8)
          (max (logBase + n + 4) (powBase + 2 * n + 4))) := hFit.of_le (by
        have := hRO.hdlog; have := hRO.hdpow; omega)
      obtain ⟨sb, hsb, hsbmem, hsbRes, hsbC, hsbLow, hsbHi⟩ := exec_sqSparseQuery
        (M := alphaDP v w σ leftFn rightFn p) hmn (Nat.succ_pos lo)
        (Nat.add_le_add_right hlohi 1) hi hj
        ⟨(hsaLow spZero (by decide)).trans hC.hzero,
         (hsaLow spOne (by decide)).trans hC.hone,
         (hsaLow spTwo (by decide)).trans hC.htwo⟩
        ((hsaLow spBase (by decide)).trans hBase) ((hsaLow spN (by decide)).trans hN)
        ((hsaLow spMN (by decide)).trans hMN) ((hsaLow spLogBase (by decide)).trans hLB)
        ((hsaLow spPowBase (by decide)).trans hPB) ((hsaLow spI (by decide)).trans hI)
        ((hsaLow spJ (by decide)).trans hJ)
        (rfl) rfl
        (hs5mem.symm ▸ hRO.hlog) (hs5mem.symm ▸ hPre) hFitQ
      have hcand_eq : cand = 1 + rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j := by dsimp [cand]; rw [ite_eq_left hlohi]
      have hres_le : rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j ≤ m :=
        (rectWindowMax_le_iff (Nat.succ_pos lo) (Nat.add_le_add_right hlohi 1)
          (Nat.succ_pos lo) (Nat.add_le_add_right hlohi 1)).mpr
          fun r c _ _ _ _ ↦ alphaDP_le_length p r c
      have hFcand : Fits width (rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j + 1) := hFit.of_le (by omega)
      have hincR : ExecWithin (B := .standard) width (ram[ spRes ← spRes + spOne ]) sb
          (sb.set spRes cand) 1 := by
        have hst : ExecWithin (B := .standard) width (ram[ spRes ← spRes + spOne ]) sb
            (sb.set spRes (rectWindowMax (alphaDP v w σ leftFn rightFn p)
              (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j + 1)) 1 := by
          wram_exec [hsbRes, hsbC.hone]
        rwa [show rectWindowMax (alphaDP v w σ leftFn rightFn p)
            (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j + 1 = cand by rw [hcand_eq]; omega] at hst
      let sc := sb.set spRes cand
      have hscRes : sc.regs spRes = cand := rfl
      have hscBest : sc.regs spBest = curBest := by
        change sb.regs spBest = _; rw [hsbHi spBest (by decide), hsaHi spBest (by decide), hBest]
      have hscLow : ∀ r : Fin 30, r.1 < 12 → sc.regs r = x.regs r := fun r hr ↦ by
        have h1 : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
        simp only [sc, Data.set, Function.update_of_ne h1]
        exact (hsbLow r (by omega)).trans (hsaLow r hr)
      have hscHi : ∀ r : Fin 30, 23 ≤ r.1 → sc.regs r = x.regs r := fun r hr ↦ by
        have h1 : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
        simp only [sc, Data.set, Function.update_of_ne h1]
        exact (hsbHi r hr).trans (hsaHi r hr)
      have hscC : SpConstEnv sc :=
        ⟨(hscLow spZero (by decide)).trans hC.hzero,
         (hscLow spOne (by decide)).trans hC.hone,
         (hscLow spTwo (by decide)).trans hC.htwo⟩
      have hbrB : ∃ s6, ExecWithin (B := .standard) width
            (.branch (.lt spBest spRes) (ram[ spBest ← spRes ]) (ram[ spT0 ← spZero ])) sc s6 3 ∧
          s6.mem = x.mem ∧ s6.regs spBest = max curBest cand ∧
          SpConstEnv s6 ∧
          (∀ r : Fin 30, r.1 < 12 → s6.regs r = x.regs r) ∧
          (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spBest → s6.regs r = x.regs r) := by
        by_cases hltB : curBest < cand
        · have hcB : (Cond.lt spBest spRes).Holds sc := by
            rw [Cond.holds_lt, hscBest, hscRes]; exact hltB
          have hmv : ExecWithin (B := .standard) width (ram[ spBest ← spRes ]) sc
              (sc.set spBest cand) 1 := by
            have hFcand' : Fits width cand := by rw [hcand_eq]; exact hFit.of_le (by omega)
            wram_exec [hscRes]
          refine ⟨sc.set spBest cand, (ExecWithin.branch_pos hcB hmv).mono (by omega),
            hsbmem.trans hs5mem, by change cand = _; omega,
            ⟨hscC.hzero, hscC.hone, hscC.htwo⟩,
            fun r hr ↦ by
              have h1 : r ≠ spBest := Fin.ne_of_val_ne (by change r.1 ≠ 29; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hscLow r hr,
            fun r hr hne ↦ by
              simp only [Data.set, Function.update_of_ne hne]; exact hscHi r hr⟩
        · have hcB : ¬(Cond.lt spBest spRes).Holds sc := by
            rw [Cond.holds_lt, hscBest, hscRes]; exact hltB
          have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) sc
              (sc.set spT0 0) 1 := by wram_exec [hscC.hzero]
          refine ⟨sc.set spT0 0, (ExecWithin.branch_neg hcB hnp).mono (by omega),
            hsbmem.trans hs5mem, by change sc.regs spBest = _; rw [hscBest]; omega,
            ⟨hscC.hzero, hscC.hone, hscC.htwo⟩,
            fun r hr ↦ by
              have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hscLow r hr,
            fun r hr _ ↦ by
              have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hscHi r hr⟩
      obtain ⟨s6, hs6, hs6mem, hs6B, hs6C, hs6Low, hs6Hi⟩ := hbrB
      exact ⟨s6, (ExecWithin.branch_neg hc (hadd.seq (hsb.seq (hincR.seq hs6)))).mono (by omega),
        hs6mem, hs6B, hs6C, hs6Low, hs6Hi⟩
  obtain ⟨s6, hs6, hs6mem, hs6B, hs6C, hs6Low, hs6Hi⟩ := hbrQ
  have hS_fit : Fits width S := hFit.of_le (by
    have : S ≤ σ * S := Nat.le_mul_of_pos_left S (by omega); omega)
  have hstepEnd : ExecWithin (B := .standard) width (ram[
      spT0 ← #3; spT0 ← spGCBase + spT0; spT0 ← *spT0;
      spBase ← spBase + spT0; spLoop ← spLoop + spOne ]) s6
      (((((s6.set spT0 3).set spT0 (hdrBase + 3)).set spT0 S).set
        spBase (tblBase + p * S + S)).set spLoop (p + 1)) 5 := by
    wram_exec [(hs6Hi spGCBase (by decide) (by decide)).trans hHB, hs6mem.symm ▸ hRO.hhdr.2.2.2,
      (hs6Low spBase (by decide)).trans hBase,
      (hs6Hi spLoop (by decide) (by decide)).trans hLoop, hs6C.hone]
  refine ⟨_, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hstepEnd)))))).mono (by omega),
    hs6mem, by change tblBase + p * S + S = _; omega, rfl, hs6B,
    ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩,
    fun r hr hne ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spLoop := Fin.ne_of_val_ne (by change r.1 ≠ 28; omega)
      simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne hne]
      exact hs6Low r hr,
    fun r hr hneL hneB ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
      simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne hneL]
      exact hs6Hi r hr hneB⟩

/-- Execution certificate for one update step `p < σ` in `alphaTwoSparseUpdateStepCode`. -/
private theorem exec_alphaTwoSparseUpdateStep
    {vBase wBase leftBase rightBase logBase powBase hdrBase tblBase σ i j p width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hi : i < v.length) (hj : j < w.length) (hp : p < σ)
    (hC : SpConstEnv x) (hBase : x.regs spBase = tblBase + p * sqSparseSize v.length w.length)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length) (hK : x.regs spK = Nat.log 2 w.length)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hVB : x.regs spVBase = vBase) (hHB : x.regs spGCBase = hdrBase)
    (hLoop : x.regs spLoop = p)
    (hBest : x.regs spBest = alphaCellBest v w σ leftFn rightFn i j)
    (hRO : AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn x.mem)
    (hPre : SqSparsePrefix (tblBase + p * sqSparseSize v.length w.length) v.length w.length
      (alphaDP v w σ leftFn rightFn p) i j x.mem)
    (hFit : Fits width (tblBase + σ * sqSparseSize v.length w.length + 2 * w.length + 8)) :
    ∃ y, ExecWithin width alphaTwoSparseUpdateStepCode x y (35 * Nat.log 2 w.length + 22) ∧
      y.regs spBase = tblBase + (p + 1) * sqSparseSize v.length w.length ∧
      y.regs spLoop = p + 1 ∧
      SqSparsePrefix (tblBase + p * sqSparseSize v.length w.length) v.length w.length
        (alphaDP v w σ leftFn rightFn p) i (j + 1) y.mem ∧
      Modifies (Block.mk (tblBase + p * sqSparseSize v.length w.length)
        (sqSparseSize v.length w.length)).footprint x.mem y.mem ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spLoop → y.regs r = x.regs r) := by
  set m := v.length
  set n := w.length
  set S := sqSparseSize m n
  have hS_le : (p + 1) * S ≤ σ * S := Nat.mul_le_mul_right S hp
  have hS_mul : p * S + S = (p + 1) * S := by ring
  have hF_v : Fits width (vBase + i) := hFit.of_le (by have := hRO.hdv; omega)
  have hF_hdr3 : Fits width (hdrBase + 3) := hFit.of_le (by have := hRO.hdhdr; omega)
  have hF_lp : Fits width (p + 1) := hFit.of_le (by have := hRO.hdleft; omega)
  have hF_S : Fits width S := hFit.of_le (by
    have : S ≤ σ * S := Nat.le_mul_of_pos_left S (by omega); omega)
  have hF_base : Fits width (tblBase + p * S + S + 2 * n + 8) := hFit.of_le (by omega)
  have hload : ExecWithin (B := .standard) width (ram[ spT0 ← spVBase + spI; spT0 ← *spT0 ]) x
      ((x.set spT0 (vBase + i)).set spT0 (v[i]'hi)) 2 := by
    wram_exec [hVB, hI, hRO.hv i hi]
  let s0 := (x.set spT0 (vBase + i)).set spT0 (v[i]'hi)
  have hFbest : Fits width (alphaCellBest v w σ leftFn rightFn i j) := hFit.of_le (by
    simp only [alphaCellBest_eq]
    rw [dite_eq_left ⟨hi, hj⟩]
    split_ifs
    · exact (alphaDP_le_length _ i j).trans (by
        have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
        have h3 : m * n ≤ S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h4 : S ≤ σ * S := Nat.le_mul_of_pos_left _ (by omega)
        omega)
    · omega)
  have hval_eq : (if p = v[i]'hi then alphaCellBest v w σ leftFn rightFn i j else 0) =
      alphaDP v w σ leftFn rightFn p i j := by
    by_cases hpv : p = v[i]'hi
    · subst hpv; rw [ite_eq_left rfl]; simp only [alphaCellBest_eq]; rw [dite_eq_left ⟨hi, hj⟩]
      by_cases hm : v[i]'hi = w[j]'hj
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm, alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_right (fun h ↦ hm h.1)]
    · rw [ite_eq_right hpv, alphaDP_eq, dite_eq_left ⟨hi, hj⟩,
        ite_eq_right (fun h ↦ hpv h.2.symm)]
  have hbr : ∃ s1, ExecWithin (B := .standard) width
        (.branch (.eq spLoop spT0) (ram[ spArg1 ← spBest ]) (ram[ spArg1 ← #0 ])) s0 s1 3 ∧
      s1.mem = x.mem ∧ s1.regs spArg1 = alphaDP v w σ leftFn rightFn p i j ∧
      SpConstEnv s1 ∧
      (∀ r : Fin 30, r.1 < 12 → s1.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s1.regs r = x.regs r) := by
    by_cases hpv : p = v[i]'hi
    · have hc : (Cond.eq spLoop spT0).Holds s0 := by
        rw [Cond.holds_eq]; change x.regs spLoop = v[i]'hi; rw [hLoop]; exact hpv
      have hs0B : s0.regs spBest = alphaCellBest v w σ leftFn rightFn i j := hBest
      have hmv : ExecWithin (B := .standard) width (ram[ spArg1 ← spBest ]) s0
          (s0.set spArg1 (alphaCellBest v w σ leftFn rightFn i j)) 1 := by wram_exec [hs0B]
      refine ⟨s0.set spArg1 (alphaCellBest v w σ leftFn rightFn i j),
        (ExecWithin.branch_pos hc hmv).mono (by omega), rfl,
        by rw [← hval_eq, ite_eq_left hpv]; rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
        fun r hr ↦ by
          have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have h2 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp [s0, Data.set, h1, h2],
        fun r hr ↦ by
          have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have h2 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp [s0, Data.set, h1, h2]⟩
    · have hc : ¬(Cond.eq spLoop spT0).Holds s0 := by
        rw [Cond.holds_eq]; change x.regs spLoop ≠ v[i]'hi; rw [hLoop]; exact hpv
      have h0 : ExecWithin (B := .standard) width (ram[ spArg1 ← #0 ]) s0 (s0.set spArg1 0) 1 := by
        wram_exec
      refine ⟨s0.set spArg1 0, (ExecWithin.branch_neg hc h0).mono (by omega), rfl,
        by rw [← hval_eq, ite_eq_right hpv]; rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
        fun r hr ↦ by
          have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have h2 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp [s0, Data.set, h1, h2],
        fun r hr ↦ by
          have h1 : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          have h2 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp [s0, Data.set, h1, h2]⟩
  obtain ⟨s1, hs1, hs1mem, hs1A1, hs1C, hs1Low, hs1Hi⟩ := hbr
  obtain ⟨s2, hs2, hs2Pre, hs2Mod, hs2C, hs2Low, hs2Hi⟩ := exec_sqSparseUpdate
    (M := alphaDP v w σ leftFn rightFn p) hi hj hs1C
    ((hs1Low spBase (by decide)).trans hBase) ((hs1Low spM (by decide)).trans hM)
    ((hs1Low spN (by decide)).trans hN) ((hs1Low spMN (by decide)).trans hMN)
    ((hs1Low spK (by decide)).trans hK) ((hs1Low spI (by decide)).trans hI)
    ((hs1Low spJ (by decide)).trans hJ) hs1A1 (hs1mem.symm ▸ hPre) hF_base
  have hMod_x : Modifies (Block.mk (tblBase + p * S) S).footprint x.mem s2.mem := hs1mem ▸ hs2Mod
  have hhdr3 : s2.mem (hdrBase + 3) = S := by
    rw [hMod_x (hdrBase + 3)
      (by simp only [Block.mem_footprint, Block.Owns]; have := hRO.hdhdr; omega)]
    exact hRO.hhdr.2.2.2
  have hstepEnd : ExecWithin (B := .standard) width (ram[
      spT0 ← #3; spT0 ← spGCBase + spT0; spT0 ← *spT0;
      spBase ← spBase + spT0; spLoop ← spLoop + spOne ]) s2
      (((((s2.set spT0 3).set spT0 (hdrBase + 3)).set spT0 S).set
        spBase (tblBase + p * S + S)).set spLoop (p + 1)) 5 := by
    wram_exec [(hs2Hi spGCBase (by decide)).trans ((hs1Hi spGCBase (by decide)).trans hHB), hhdr3,
      (hs2Low spBase (by decide)).trans ((hs1Low spBase (by decide)).trans hBase),
      (hs2Hi spLoop (by decide)).trans ((hs1Hi spLoop (by decide)).trans hLoop), hs2C.hone]
  refine ⟨_, (hload.seq (hs1.seq (hs2.seq hstepEnd))).mono (by omega),
    by change tblBase + p * S + S = _; omega, rfl, hs2Pre, hMod_x,
    ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩,
    fun r hr hne ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spLoop := Fin.ne_of_val_ne (by change r.1 ≠ 28; omega)
      simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne hne]
      exact (hs2Low r (by omega)).trans (hs1Low r hr),
    fun r hr hneL ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
      simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne hneL]
      exact (hs2Hi r hr).trans (hs1Hi r hr)⟩

/-- Execution certificate for one cell `(i, j) → (i, j + 1)` of `alphaTwoSparseCellCode`. -/
private theorem exec_alphaTwoSparseCell
    {vBase wBase leftBase rightBase logBase powBase hdrBase tblBase σ i j width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hmn : v.length ≤ w.length) (hi : i < v.length) (hj : j < w.length) (hσ : 1 ≤ σ)
    (hva : ∀ a ∈ v, a < σ)
    (hleftV : ∀ a < σ, (leftFn a).Valid w.length)
    (hrightV : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length) (hK : x.regs spK = Nat.log 2 w.length)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hHB : x.regs spGCBase = hdrBase) (hSig : x.regs spSigma = σ)
    (hAns : x.regs spAns =
      matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length (i * w.length + j))
    (hRO : AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn x.mem)
    (hPre : ∀ p < σ, SqSparsePrefix (tblBase + p * sqSparseSize v.length w.length)
      v.length w.length (alphaDP v w σ leftFn rightFn p) i j x.mem)
    (hFit : Fits width (tblBase + σ * sqSparseSize v.length w.length + 2 * w.length + 8))
    (hFitSym : Fits width (v[i]'hi) ∧ Fits width (w[j]'hj)) :
    ∃ y, ExecWithin width alphaTwoSparseCellCode x y (σ * (35 * Nat.log 2 w.length + 124) + 28) ∧
      y.regs spJ = j + 1 ∧
      y.regs spAns =
        matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length (i * w.length + j + 1) ∧
      (∀ p < σ, SqSparsePrefix (tblBase + p * sqSparseSize v.length w.length)
        v.length w.length (alphaDP v w σ leftFn rightFn p) i (j + 1) y.mem) ∧
      Modifies (Block.mk tblBase (σ * sqSparseSize v.length w.length)).footprint x.mem y.mem ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → r ≠ spJ → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest → y.regs r = x.regs r) := by
  set m := v.length
  set n := w.length
  set S := sqSparseSize m n
  have hF_v : Fits width (vBase + i) := hFit.of_le (by have := hRO.hdv; omega)
  have hF_w : Fits width (wBase + j) := hFit.of_le (by have := hRO.hdw; omega)
  have hF_hdr2 : Fits width (hdrBase + 2) := hFit.of_le (by have := hRO.hdhdr; omega)
  have hF_tbl : Fits width tblBase := hFit.of_le (by omega)
  have hF_j1 : Fits width (j + 1) := hFit.of_le (by omega)
  have hFv : Fits width (v[i]'hi) := hFitSym.1
  have hFw : Fits width (w[j]'hj) := hFitSym.2
  have hload : ∃ s0, ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← spWBase + spJ; spT1 ← *spT1;
        spBest ← #0 ]) x s0 5 ∧
      s0.mem = x.mem ∧ s0.regs spT0 = v[i]'hi ∧ s0.regs spT1 = w[j]'hj ∧ s0.regs spBest = 0 ∧
      (∀ r : Fin 30, r ≠ spT0 → r ≠ spT1 → r ≠ spBest → s0.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← spWBase + spJ; spT1 ← *spT1;
        spBest ← #0 ]) x
        (((((x.set spT0 (vBase + i)).set spT0 (v[i]'hi)).set spT1 (wBase + j)).set
          spT1 (w[j]'hj)).set spBest 0) 5 := by
      wram_exec [hVB, hI, hRO.hv i hi, hWB, hJ, hRO.hw j hj]
    exact ⟨_, hst, rfl, rfl, rfl, rfl, fun r h0 h1 hB ↦ by simp [Data.set, h0, h1, hB]⟩
  obtain ⟨s0, hs0, hs0mem, hs0T0, hs0T1, hs0B, hs0Keep⟩ := hload
  have hs0Low : ∀ r : Fin 30, r.1 < 12 → s0.regs r = x.regs r := fun r hr ↦
    hs0Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
      (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega))
      (Fin.ne_of_val_ne (by change r.1 ≠ 29; omega))
  have hs0Hi : ∀ r : Fin 30, 23 ≤ r.1 → r ≠ spBest → s0.regs r = x.regs r := fun r hr hne ↦
    hs0Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
      (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)) hne
  have hs0C : SpConstEnv s0 :=
    ⟨(hs0Low spZero (by decide)).trans hC.hzero,
     (hs0Low spOne (by decide)).trans hC.hone,
     (hs0Low spTwo (by decide)).trans hC.htwo⟩
  have hqphase : ∃ s1, ExecWithin (B := .standard) width
        (.branch (.eq spT0 spT1)
          (.seq (ram[ spBest ← #1; spLoop ← #0; spT0 ← spGCBase + spTwo; spBase ← *spT0 ])
            (.seq (.loop (.lt spLoop spSigma) alphaTwoSparseQueryStepCode)
              (.branch (.lt spAns spBest) (ram[ spAns ← spBest ]) (ram[ spT0 ← spZero ]))))
          (ram[ spT0 ← spZero ])) s0 s1 (σ * 96 + 14) ∧
      s1.mem = x.mem ∧ s1.regs spBest = alphaCellBest v w σ leftFn rightFn i j ∧
      s1.regs spAns =
        matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
      SpConstEnv s1 ∧
      (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → s1.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest → s1.regs r = x.regs r) := by
    by_cases hmatch : v[i]'hi = w[j]'hj
    · have hceq : (Cond.eq spT0 spT1).Holds s0 := by
        rw [Cond.holds_eq, hs0T0, hs0T1]; exact hmatch
      set a := v[i]'hi
      have hqi : ExecWithin (B := .standard) width
          (ram[ spBest ← #1; spLoop ← #0; spT0 ← spGCBase + spTwo; spBase ← *spT0 ]) s0
          ((((s0.set spBest 1).set spLoop 0).set spT0 (hdrBase + 2)).set spBase tblBase) 4 := by
        wram_exec [(hs0Hi spGCBase (by decide) (by decide)).trans hHB, hs0C.htwo,
          hs0mem.symm ▸ hRO.hhdr.2.2.1]
      let sa := (((s0.set spBest 1).set spLoop 0).set spT0 (hdrBase + 2)).set spBase tblBase
      let termFn : ℕ → ℕ := fun p ↦
        let lo := max (leftFn p).lower (rightFn a).lower
        let hi' := min (leftFn p).upper (rightFn a).upper
        if lo ≤ hi' then
          rectWindowMax (alphaDP v w σ leftFn rightFn p) (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j
        else 0
      let QInvAt (p : ℕ) (t : Data 30) : Prop :=
        p ≤ σ ∧ t.mem = x.mem ∧ t.regs spBase = tblBase + p * S ∧
        t.regs spBest = 1 + (Finset.range p).sup termFn ∧
        SpConstEnv t ∧
        (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → t.regs r = x.regs r) ∧
        (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spLoop → r ≠ spBest → t.regs r = x.regs r)
      let QInv (t : Data 30) : Prop := ∃ p, t.regs spLoop = p ∧ QInvAt p t
      let QPhi (t : Data 30) : ℕ := (σ - t.regs spLoop) * 96
      have hQ0 : QInv sa := ⟨0, rfl, Nat.zero_le _, hs0mem, by simp [sa], by simp [sa],
        ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩,
        fun r hr hneB ↦ by
          have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          have h2 : r ≠ spLoop := Fin.ne_of_val_ne (by change r.1 ≠ 28; omega)
          have h3 : r ≠ spBest := Fin.ne_of_val_ne (by change r.1 ≠ 29; omega)
          simp only [sa, Data.set, Function.update_of_ne hneB, Function.update_of_ne h1,
            Function.update_of_ne h2, Function.update_of_ne h3]
          exact hs0Low r hr,
        fun r hr hneL hneB ↦ by
          have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          have h2 : r ≠ spBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
          simp only [sa, Data.set, Function.update_of_ne h2, Function.update_of_ne h1,
            Function.update_of_ne hneL, Function.update_of_ne hneB]
          exact hs0Hi r hr hneB⟩
      obtain ⟨sb, hsb, hQsb, hstopQ⟩ := ExecWithin.loop_potential (w := width)
        (cond := .lt spLoop spSigma) (body := alphaTwoSparseQueryStepCode) QInv QPhi
        (fun t hQt hcp ↦ by
          rcases hQt with ⟨p, htL, hple, htmem, htBase, htBest, htC, htLow, htHi⟩
          have hp : p < σ := by
            rw [Cond.holds_lt, htL, htHi spSigma (by decide) (by decide) (by decide), hSig] at hcp
            exact hcp
          obtain ⟨t', ht', ht'mem, ht'Base, ht'L, ht'Best, ht'C, ht'Low, ht'Hi⟩ :=
            exec_alphaTwoSparseQueryStep hmn hi hj hp hva hleftV hrightV htC htBase
              ((htLow spM (by decide) (by decide)).trans hM)
              ((htLow spN (by decide) (by decide)).trans hN)
              ((htLow spMN (by decide) (by decide)).trans hMN)
              ((htLow spLogBase (by decide) (by decide)).trans hLB)
              ((htLow spPowBase (by decide) (by decide)).trans hPB)
              ((htLow spI (by decide) (by decide)).trans hI)
              ((htLow spJ (by decide) (by decide)).trans hJ)
              ((htHi spVBase (by decide) (by decide) (by decide)).trans hVB)
              ((htHi spGCBase (by decide) (by decide) (by decide)).trans hHB)
              ((htHi spSigma (by decide) (by decide) (by decide)).trans hSig)
              htL htBest (htmem.symm ▸ hRO) (htmem.symm ▸ hPre p hp) hFit
          have hbest_eq : t'.regs spBest = 1 + (Finset.range (p + 1)).sup termFn := by
            rw [ht'Best, Finset.range_add_one, Finset.sup_insert, max_comm]
            dsimp only [termFn, a]
            by_cases hle : max (leftFn p).lower (rightFn (v[i]'hi)).lower ≤
                min (leftFn p).upper (rightFn (v[i]'hi)).upper
            · simp only [hle, ↓reduceIte]; omega
            · simp only [hle, ↓reduceIte]; omega
          refine ⟨t', 94, ht', ⟨p + 1, ht'L, by omega, ht'mem.trans htmem, ht'Base, hbest_eq, ht'C,
            fun r hr hne ↦ (ht'Low r hr hne).trans (htLow r hr hne),
            fun r hr hneL hneB ↦ (ht'Hi r hr hneL hneB).trans (htHi r hr hneL hneB)⟩, by
              dsimp only [QPhi]; rw [ht'L, htL]
              have : σ - p = (σ - (p + 1)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hQ0
      rcases hQsb with ⟨pEnd, hsbL, hpEndLe, hsbmem, _, hsbBest, hsbC, hsbLow, hsbHi⟩
      have hpEnd : pEnd = σ := by
        rw [Cond.holds_lt, hsbL, hsbHi spSigma (by decide) (by decide) (by decide), hSig] at hstopQ
        omega
      rw [hpEnd] at hsbBest
      have hcell_eq : 1 + (Finset.range σ).sup termFn = alphaCellBest v w σ leftFn rightFn i j := by
        simp only [alphaCellBest_eq]
        rw [dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch, alphaDP_eq, dite_eq_left ⟨hi, hj⟩,
          ite_eq_left ⟨hmatch, rfl⟩]
      rw [hcell_eq] at hsbBest
      have hsbAns : sb.regs spAns =
          matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) :=
        (hsbHi spAns (by decide) (by decide) (by decide)).trans hAns
      have hFcell : Fits width (alphaCellBest v w σ leftFn rightFn i j) := hFit.of_le (by
        simp only [alphaCellBest_eq]; rw [dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch]
        exact (alphaDP_le_length _ i j).trans (by omega))
      have hbrAns : ∃ s1, ExecWithin (B := .standard) width
            (.branch (.lt spAns spBest) (ram[ spAns ← spBest ]) (ram[ spT0 ← spZero ])) sb s1 3 ∧
          s1.mem = x.mem ∧ s1.regs spBest = alphaCellBest v w σ leftFn rightFn i j ∧
          s1.regs spAns =
            matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
          SpConstEnv s1 ∧
          (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → s1.regs r = x.regs r) ∧
          (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest →
            s1.regs r = x.regs r) := by
        by_cases hlt : matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) <
            alphaCellBest v w σ leftFn rightFn i j
        · have hcA : (Cond.lt spAns spBest).Holds sb := by
            rw [Cond.holds_lt, hsbAns, hsbBest]; exact hlt
          have hmv : ExecWithin (B := .standard) width (ram[ spAns ← spBest ]) sb
              (sb.set spAns (alphaCellBest v w σ leftFn rightFn i j)) 1 := by wram_exec [hsbBest]
          refine ⟨sb.set spAns (alphaCellBest v w σ leftFn rightFn i j),
            (ExecWithin.branch_pos hcA hmv).mono (by omega), hsbmem, hsbBest,
            by rw [matMaxPrefix_succ _ hj]; simp only [Data.set, Function.update_self]; omega,
            ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
            fun r hr hneB ↦ by
              have h1 : r ≠ spAns := Fin.ne_of_val_ne (by change r.1 ≠ 27; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hsbLow r hr hneB,
            fun r hr hneA hneL hneB ↦ by
              simp only [Data.set, Function.update_of_ne hneA]; exact hsbHi r hr hneL hneB⟩
        · have hcA : ¬(Cond.lt spAns spBest).Holds sb := by
            rw [Cond.holds_lt, hsbAns, hsbBest]; exact hlt
          have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) sb
              (sb.set spT0 0) 1 := by wram_exec [hsbC.hzero]
          refine ⟨sb.set spT0 0, (ExecWithin.branch_neg hcA hnp).mono (by omega), hsbmem, hsbBest,
            by rw [matMaxPrefix_succ _ hj]; change sb.regs spAns = max _ _; rw [hsbAns]; omega,
            ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
            fun r hr hneB ↦ by
              have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hsbLow r hr hneB,
            fun r hr _ hneL hneB ↦ by
              have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne h1]; exact hsbHi r hr hneL hneB⟩
      obtain ⟨s1, hs1, hs1mem, hs1B, hs1Ans, hs1C, hs1Low, hs1Hi⟩ := hbrAns
      have hsb_m : ExecWithin width (.loop (.lt spLoop spSigma) alphaTwoSparseQueryStepCode)
          sa sb (σ * 96 + 2) :=
        hsb.mono (by dsimp only [QPhi]; change (σ - 0) * _ + 2 ≤ _; simp)
      exact ⟨s1, (ExecWithin.branch_pos hceq (hqi.seq (hsb_m.seq hs1))).mono (by omega),
        hs1mem, hs1B, hs1Ans, hs1C, hs1Low, hs1Hi⟩
    · have hceq : ¬(Cond.eq spT0 spT1).Holds s0 := by
        rw [Cond.holds_eq, hs0T0, hs0T1]; exact hmatch
      have hnp : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) s0 (s0.set spT0 0) 1 := by
        wram_exec [hs0C.hzero]
      have hcell0 : alphaCellBest v w σ leftFn rightFn i j = 0 := by
        simp only [alphaCellBest_eq]; rw [dite_eq_left ⟨hi, hj⟩, ite_eq_right hmatch]
      have hans_eq : (s0.set spT0 0).regs spAns =
          matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) := by
        rw [matMaxPrefix_succ _ hj, hcell0]; change s0.regs spAns = _
        rw [hs0Hi spAns (by decide) (by decide), hAns]; omega
      refine ⟨s0.set spT0 0, (ExecWithin.branch_neg hceq hnp).mono (by omega), hs0mem,
        by rw [hcell0]; exact hs0B, hans_eq, ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩,
        fun r hr _ ↦ by
          have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne h1]; exact hs0Low r hr,
        fun r hr _ _ hneB ↦ by
          have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          simp only [Data.set, Function.update_of_ne h1]; exact hs0Hi r hr hneB⟩
  obtain ⟨s1, hs1, hs1mem, hs1B, hs1Ans, hs1C, hs1Low, hs1Hi⟩ := hqphase
  have huinit : ExecWithin (B := .standard) width
      (ram[ spLoop ← #0; spT0 ← spGCBase + spTwo; spBase ← *spT0 ]) s1
      (((s1.set spLoop 0).set spT0 (hdrBase + 2)).set spBase tblBase) 3 := by
    wram_exec [(hs1Hi spGCBase (by decide) (by decide) (by decide) (by decide)).trans hHB,
      hs1C.htwo, hs1mem.symm ▸ hRO.hhdr.2.2.1]
  let s2 := ((s1.set spLoop 0).set spT0 (hdrBase + 2)).set spBase tblBase
  let UInvAt (p : ℕ) (t : Data 30) : Prop :=
    p ≤ σ ∧ t.regs spBase = tblBase + p * S ∧
    t.regs spBest = alphaCellBest v w σ leftFn rightFn i j ∧
    t.regs spAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
    (∀ q < p, SqSparsePrefix (tblBase + q * S) m n (alphaDP v w σ leftFn rightFn q) i (j +
      1) t.mem) ∧
    (∀ q, p ≤ q → q < σ →
      SqSparsePrefix (tblBase + q * S) m n (alphaDP v w σ leftFn rightFn q) i j t.mem) ∧
    Modifies (Block.mk tblBase (σ * S)).footprint x.mem t.mem ∧
    SpConstEnv t ∧
    (∀ r : Fin 30, r.1 < 12 → r ≠ spBase → t.regs r = x.regs r) ∧
    (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest → t.regs r = x.regs r)
  let UInv (t : Data 30) : Prop := ∃ p, t.regs spLoop = p ∧ UInvAt p t
  let UPhi (t : Data 30) : ℕ := (σ - t.regs spLoop) * (35 * Nat.log 2 n + 24)
  have hU0 : UInv s2 := ⟨0, rfl, Nat.zero_le _, by simp [s2], hs1B, hs1Ans,
    fun _ hq ↦ by omega, fun q _ hq ↦ hs1mem.symm ▸ hPre q hq,
    hs1mem ▸ fun _ _ ↦ rfl, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
    fun r hr hneB ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spLoop := Fin.ne_of_val_ne (by change r.1 ≠ 28; omega)
      simp only [s2, Data.set, Function.update_of_ne hneB, Function.update_of_ne h1,
        Function.update_of_ne h2]
      exact hs1Low r hr hneB,
    fun r hr hneA hneL hneB ↦ by
      have h1 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h2 : r ≠ spBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
      simp only [s2, Data.set, Function.update_of_ne h2, Function.update_of_ne h1,
        Function.update_of_ne hneL]
      exact hs1Hi r hr hneA hneL hneB⟩
  obtain ⟨s3, hs3, hUs3, hstopU⟩ := ExecWithin.loop_potential (w := width)
    (cond := .lt spLoop spSigma) (body := alphaTwoSparseUpdateStepCode) UInv UPhi
    (fun t hUt hcp ↦ by
      rcases hUt with ⟨p, htL, hple, htBase, htBest, htAns, htDone, htRem, htMod, htC, htLow, htHi⟩
      have hp : p < σ := by
        rw [Cond.holds_lt, htL, htHi spSigma (by decide) (by decide) (by decide) (by decide),
          hSig] at hcp
        exact hcp
      obtain ⟨t', ht', ht'Base, ht'L, ht'PreP, ht'ModP, ht'C, ht'Low, ht'Hi⟩ :=
        exec_alphaTwoSparseUpdateStep hi hj hp htC htBase
          ((htLow spM (by decide) (by decide)).trans hM)
          ((htLow spN (by decide) (by decide)).trans hN)
          ((htLow spMN (by decide) (by decide)).trans hMN)
          ((htLow spK (by decide) (by decide)).trans hK)
          ((htLow spI (by decide) (by decide)).trans hI)
          ((htLow spJ (by decide) (by decide)).trans hJ)
          ((htHi spVBase (by decide) (by decide) (by decide) (by decide)).trans hVB)
          ((htHi spGCBase (by decide) (by decide) (by decide) (by decide)).trans hHB)
          htL htBest (hRO.of_modifies htMod) (htRem p le_rfl hp) hFit
      have hMod_tot : Modifies (Block.mk tblBase (σ * S)).footprint x.mem t'.mem := by
        intro addr ha
        have hnotP : addr ∉ (Block.mk (tblBase + p * S) S).footprint := by
          intro hm; apply ha
          simp only [Block.mem_footprint, Block.Owns] at hm ⊢
          have h1 : (p + 1) * S ≤ σ * S := Nat.mul_le_mul_right S hp
          have h2 : p * S + S = (p + 1) * S := by ring
          omega
        exact (ht'ModP addr hnotP).trans (htMod addr ha)
      refine ⟨t', 35 * Nat.log 2 n + 22, ht', ⟨p + 1, ht'L, by omega, ht'Base,
        (ht'Hi spBest (by decide) (by decide)).trans htBest,
        (ht'Hi spAns (by decide) (by decide)).trans htAns,
        fun q hq ↦ by
          by_cases hqp : q = p
          · subst hqp; exact ht'PreP
          · have hlt : q < p := by omega
            have hdisj : tblBase + q * S + S ≤ tblBase + p * S := by
              have h1 : (q + 1) * S ≤ p * S := Nat.mul_le_mul_right S hlt
              have h2 : q * S + S = (q + 1) * S := by ring
              omega
            exact (htDone q hlt).of_modifies (Or.inl hdisj) ht'ModP,
        fun q hq1 hq2 ↦ by
          have hdisj : tblBase + p * S + S ≤ tblBase + q * S := by
            have h1 : (p + 1) * S ≤ q * S := Nat.mul_le_mul_right S hq1
            have h2 : p * S + S = (p + 1) * S := by ring
            omega
          exact (htRem q (by omega) hq2).of_modifies (Or.inr hdisj) ht'ModP,
        hMod_tot, ht'C,
        fun r hr hne ↦ (ht'Low r hr hne).trans (htLow r hr hne),
        fun r hr hneA hneL hneB ↦ (ht'Hi r hr hneL).trans (htHi r hr hneA hneL hneB)⟩, by
          dsimp only [UPhi]; rw [ht'L, htL]
          have : σ - p = (σ - (p + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hU0
  rcases hUs3 with ⟨pEnd, hs3L, _, _, _, hs3Ans, hs3Done, _, hs3Mod, hs3C, hs3Low, hs3Hi⟩
  have hpEnd : pEnd = σ := by
    rw [Cond.holds_lt, hs3L, hs3Hi spSigma (by decide) (by decide) (by decide) (by decide),
      hSig] at hstopU
    omega
  rw [hpEnd] at hs3Done
  have hincJ : ExecWithin (B := .standard) width (ram[ spJ ← spJ + spOne ]) s3
      (s3.set spJ (j + 1)) 1 := by
    wram_exec [(hs3Low spJ (by decide) (by decide)).trans hJ, hs3C.hone]
  have hs3_m : ExecWithin width (.loop (.lt spLoop spSigma) alphaTwoSparseUpdateStepCode) s2 s3
      (σ * (35 * Nat.log 2 n + 24) + 2) :=
    hs3.mono (by dsimp only [UPhi]; change (σ - 0) * _ + 2 ≤ _; simp)
  have hT : 5 + (σ * 96 + 14) + 3 + (σ * (35 * Nat.log 2 n + 24) + 2) + 1 ≤
      σ * (35 * Nat.log 2 n + 124) + 28 := by
    have h1 : σ * 96 + σ * (35 * Nat.log 2 n + 24) = σ * (35 * Nat.log 2 n + 120) := by ring
    have h2 : σ * (35 * Nat.log 2 n + 120) ≤ σ * (35 * Nat.log 2 n + 124) :=
      Nat.mul_le_mul_left σ (by omega)
    omega
  refine ⟨s3.set spJ (j + 1), (hs0.seq (hs1.seq (huinit.seq (hs3_m.seq hincJ)))).mono (by omega),
    rfl, hs3Ans, hs3Done, hs3Mod, ⟨hs3C.hzero, hs3C.hone, hs3C.htwo⟩,
    fun r hr hneB hneJ ↦ by
      simp only [Data.set, Function.update_of_ne hneJ]; exact hs3Low r hr hneB,
    fun r hr hneA hneL hneB ↦ by
      have h1 : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      simp only [Data.set, Function.update_of_ne h1]; exact hs3Hi r hr hneA hneL hneB⟩

/-- Full `O(N * σ * (log n + 1))` execution certificate for `alphaTwoSparseCode`: computes
`matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (m * n)` in `spAns`, modifying only
`Block.mk tblBase (σ * sqSparseSize m n)`. -/
public theorem exec_alphaTwoSparse
    {vBase wBase leftBase rightBase logBase powBase hdrBase tblBase σ width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hmn : v.length ≤ w.length) (hσ : 1 ≤ σ)
    (hva : ∀ a ∈ v, a < σ)
    (hleftV : ∀ a < σ, (leftFn a).Valid w.length)
    (hrightV : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length) (hK : x.regs spK = Nat.log 2 w.length)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hHB : x.regs spGCBase = hdrBase) (hSig : x.regs spSigma = σ)
    (hRO : AlphaTwoReadOnly vBase wBase leftBase rightBase logBase powBase hdrBase tblBase
      v w σ leftFn rightFn x.mem)
    (hFit : Fits width (tblBase + σ * sqSparseSize v.length w.length + 2 * w.length + 8))
    (hFitV : ∀ a ∈ v, Fits width a) (hFitW : ∀ b ∈ w, Fits width b) :
    ∃ y, ExecWithin width alphaTwoSparseCode x y
        (v.length * (w.length * (σ * (35 * Nat.log 2 w.length + 124) + 30) + 6) + 4) ∧
      y.regs spAns =
        matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length (v.length * w.length) ∧
      Modifies (Block.mk tblBase (σ * sqSparseSize v.length w.length)).footprint x.mem y.mem := by
  set m := v.length
  set n := w.length
  set S := sqSparseSize m n
  have hinit : ExecWithin (B := .standard) width (ram[ spI ← #0; spAns ← #0 ]) x
      ((x.set spI 0).set spAns 0) 2 := by wram_exec
  let s0 := (x.set spI 0).set spAns 0
  let RowInv (i : ℕ) (s : Data 30) : Prop :=
    i ≤ m ∧
    s.regs spAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n) ∧
    (∀ p < σ, SqSparsePrefix (tblBase + p * S) m n (alphaDP v w σ leftFn rightFn p) i 0 s.mem) ∧
    Modifies (Block.mk tblBase (σ * S)).footprint x.mem s.mem ∧
    SpConstEnv s ∧
    (∀ r : Fin 30, r.1 < 10 → r ≠ spBase → s.regs r = x.regs r) ∧
    (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest → s.regs r = x.regs r)
  let OuterInv (s : Data 30) : Prop := ∃ i, s.regs spI = i ∧ RowInv i s
  let OuterPhi (s : Data 30) : ℕ :=
    (m - s.regs spI) * (n * (σ * (35 * Nat.log 2 n + 124) + 30) + 6)
  have hO0 : OuterInv s0 := ⟨0, rfl, Nat.zero_le _, by simp [s0, matMaxPrefix_zero],
    fun _ _ ↦ sqSparsePrefix_zero _ _ _ _ _, fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
    fun r hr _ ↦ by
      have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      have h2 : r ≠ spAns := Fin.ne_of_val_ne (by change r.1 ≠ 27; omega)
      simp [s0, Data.set, h1, h2],
    fun r hr hneA _ _ ↦ by
      have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s0, Data.set, h1, hneA]⟩
  obtain ⟨y, hy, hOy, hstop⟩ := ExecWithin.loop_potential (w := width) (cond := .lt spI spM)
    (body := .seq (ram[ spJ ← #0 ])
      (.seq (.loop (.lt spJ spN) alphaTwoSparseCellCode) (ram[ spI ← spI + spOne ])))
    OuterInv OuterPhi
    (fun s hOs hc ↦ by
      rcases hOs with ⟨i, hsI, hile, hsAns, hsPre, hsMod, hsC, hsLow, hsHi⟩
      have hi : i < m := by
        rw [Cond.holds_lt, hsI, hsLow spM (by decide) (by decide), hM] at hc; exact hc
      have hj0 : ExecWithin (B := .standard) width (ram[ spJ ← #0 ]) s (s.set spJ 0) 1 := by
        wram_exec
      let sa := s.set spJ 0
      let ColInv (j : ℕ) (t : Data 30) : Prop :=
        j ≤ n ∧
        t.regs spAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) ∧
        (∀ p < σ, SqSparsePrefix (tblBase + p * S) m n (alphaDP v w σ leftFn rightFn p) i j t.mem) ∧
        Modifies (Block.mk tblBase (σ * S)).footprint x.mem t.mem ∧
        SpConstEnv t ∧ t.regs spI = i ∧
        (∀ r : Fin 30, r.1 < 10 → r ≠ spBase → t.regs r = x.regs r) ∧
        (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → r ≠ spLoop → r ≠ spBest → t.regs r = x.regs r)
      let InnerInv (t : Data 30) : Prop := ∃ j, t.regs spJ = j ∧ ColInv j t
      let InnerPhi (t : Data 30) : ℕ :=
        (n - t.regs spJ) * (σ * (35 * Nat.log 2 n + 124) + 30)
      have hI0 : InnerInv sa := ⟨0, rfl, Nat.zero_le _, by simpa [sa] using hsAns, hsPre, hsMod,
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsI,
        fun r hr hneB ↦ by
          have h1 : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [sa, Data.set, Function.update_of_ne h1]; exact hsLow r hr hneB,
        fun r hr hneA hneL hneB ↦ by
          have h1 : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [sa, Data.set, Function.update_of_ne h1]; exact hsHi r hr hneA hneL hneB⟩
      obtain ⟨sb, hsb, hIsb, hstopJ⟩ := ExecWithin.loop_potential (w := width)
        (cond := .lt spJ spN) (body := alphaTwoSparseCellCode) InnerInv InnerPhi
        (fun t hIt hcj ↦ by
          rcases hIt with ⟨j, htJ, hjle, htAns, htPre, htMod, htC, htI, htLow, htHi⟩
          have hj : j < n := by
            rw [Cond.holds_lt, htJ, htLow spN (by decide) (by decide), hN] at hcj; exact hcj
          obtain ⟨t', ht', ht'J, ht'Ans, ht'Pre, ht'Mod, ht'C, ht'Low, ht'Hi⟩ :=
            exec_alphaTwoSparseCell hmn hi hj hσ hva hleftV hrightV htC
              ((htLow spM (by decide) (by decide)).trans hM)
              ((htLow spN (by decide) (by decide)).trans hN)
              ((htLow spMN (by decide) (by decide)).trans hMN)
              ((htLow spK (by decide) (by decide)).trans hK)
              ((htLow spLogBase (by decide) (by decide)).trans hLB)
              ((htLow spPowBase (by decide) (by decide)).trans hPB) htI htJ
              ((htHi spVBase (by decide) (by decide) (by decide) (by decide)).trans hVB)
              ((htHi spWBase (by decide) (by decide) (by decide) (by decide)).trans hWB)
              ((htHi spGCBase (by decide) (by decide) (by decide) (by decide)).trans hHB)
              ((htHi spSigma (by decide) (by decide) (by decide) (by decide)).trans hSig)
              htAns (hRO.of_modifies htMod) htPre hFit
              ⟨hFitV _ (List.getElem_mem hi), hFitW _ (List.getElem_mem hj)⟩
          refine ⟨t', σ * (35 * Nat.log 2 n + 124) + 28, ht', ⟨j + 1, ht'J, by omega, ht'Ans,
            ht'Pre, fun a ha ↦ (ht'Mod a ha).trans (htMod a ha), ht'C,
            (ht'Low spI (by decide) (by decide) (by decide)).trans htI,
            fun r hr hneB ↦ (ht'Low r (by omega) hneB
              (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))).trans (htLow r hr hneB),
            fun r hr hneA hneL hneB ↦ (ht'Hi r hr hneA hneL hneB).trans
              (htHi r hr hneA hneL hneB)⟩, by
              dsimp only [InnerPhi]; rw [ht'J, htJ]
              have : n - j = (n - (j + 1)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hI0
      rcases hIsb with ⟨jEnd, hsbJ, _, hsbAns, hsbPre, hsbMod, hsbC, hsbI, hsbLow, hsbHi⟩
      have hjEnd : jEnd = n := by
        rw [Cond.holds_lt, hsbJ, hsbLow spN (by decide) (by decide), hN] at hstopJ; omega
      rw [hjEnd] at hsbAns hsbPre
      have hFi1 : Fits width (i + 1) := hFit.of_le (by omega)
      have hincI : ExecWithin (B := .standard) width (ram[ spI ← spI + spOne ]) sb
          (sb.set spI (i + 1)) 1 := by wram_exec [hsbI, hsbC.hone]
      have hin_mul : (i + 1) * n = i * n + n := Nat.succ_mul i n
      have hsb_m : ExecWithin width (.loop (.lt spJ spN) alphaTwoSparseCellCode) sa sb
          (n * (σ * (35 * Nat.log 2 n + 124) + 30) + 2) :=
        hsb.mono (by dsimp only [InnerPhi]; change (n - 0) * _ + 2 ≤ _; simp)
      refine ⟨sb.set spI (i + 1), 1 + (n * (σ * (35 * Nat.log 2 n + 124) + 30) + 2) + 1,
        (hj0.seq (hsb_m.seq hincI)).mono (by omega),
        ⟨i + 1, rfl, by omega, by rw [hin_mul]; exact hsbAns,
          fun p hp ↦ (hsbPre p hp).nextRow, hsbMod, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
          fun r hr hneB ↦ by
            have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            simp only [Data.set, Function.update_of_ne h1]; exact hsbLow r hr hneB,
          fun r hr hneA hneL hneB ↦ by
            have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            simp only [Data.set, Function.update_of_ne h1]; exact hsbHi r hr hneA hneL hneB⟩, by
          dsimp only [OuterPhi]; simp only [Data.set, Function.update_self]; rw [hsI]
          have : m - i = (m - (i + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hO0
  rcases hOy with ⟨iEnd, hyI, _, hyAns, _, hyMod, _, hyLow, _⟩
  have hiEnd : iEnd = m := by
    rw [Cond.holds_lt, hyI, hyLow spM (by decide) (by decide), hM] at hstop; omega
  rw [hiEnd] at hyAns
  exact ⟨y, (hinit.seq hy).mono (by
    dsimp only [OuterPhi]; rw [show s0.regs spI = 0 from rfl, Nat.sub_zero]; omega), hyAns, hyMod⟩

end Papers.arxiv_2304_05270
