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
public import Papers.arxiv_2304_05270.Defs
public import Papers.arxiv_2304_05270.LCSMCInc
public import Papers.arxiv_2304_05270.LCSMCModel
public import Papers.arxiv_2304_05270.MaxDeque1D
public import Papers.arxiv_2304_05270.MaxDeque2DKernels
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 4 (`lem:maxdeq`) and Theorem 2 (`LCS-1C` in `O(N)` Time)

Formalizes the 2D sliding-window maximum DP engine of Lemma 4 (`lem:maxdeq`, `main.tex:378-391`)
and its direct instantiation to `LCS-1C` (Theorem 2, `main.tex:393-400`) in `O(N)` Word-RAM
instructions, building on `MaxDeque1D.lean` and `MaxDeque2DKernels.lean`.

## Main definitions

* `maxDeqDP`, `matMaxPrefix`: exact DP matrix `M[i, j]` of Lemma 4 and its row-major prefix max.
* `maxDeq2DCellCode`, `maxDeq2DCode`: higher-order Word-RAM DP kernel parameterized by `psiCode`.
* `lcs1CProgram`: fixed 30-register standard-basis Word-RAM program solving `LCS-1C` in `O(N)`.

## Main results

* `maxDeqDP_eq`, `maxDeqDP_le_succ`, `maxDeqDP_eq_incDP`: DP recurrence and equivalence with
  `incDP` under `IsConstantGC`.
* `exec_maxDeq2D`: **Lemma 4 (`lem:maxdeq`, `main.tex:378-391`)** in `O(m * n)` Word-RAM time.
* `computesInTime_lcs1CProgram`, `uniformComputableInTime_lcs1C`,
  `uniformComputableInTime_lcs1C_pos`: **Theorem 2 (`main.tex:393-395`)** in `O(N)` time.
* `lcs1C_nonvacuity_witness`: concrete non-degenerate execution witness for `LCS-1C`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Pure Mathematical 2D Sliding-Window DP (Lemma 4) -/

/-- The DP matrix `M[i, j]` computed by Lemma 4 (`lem:maxdeq`, `main.tex:380-390`) for predicate
`Ψ` and window offsets `(l₁, u₁, l₂, u₂)`. -/
public def maxDeqDP (Ψ : ℕ → ℕ → Bool) (l₁ u₁ l₂ u₂ : ℕ) : ℕ → ℕ → ℕ
  | i, j =>
    if Ψ i j then
      (Finset.Ico (j - u₂) (j + 1 - l₂)).sup (fun c ↦
        (Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r ↦
          if _ : r < i then maxDeqDP Ψ l₁ u₁ l₂ u₂ r c else 0) + 1
    else 0
termination_by i _ => i
decreasing_by assumption

/-- Exact recurrence of `maxDeqDP` when `1 ≤ l₁` (`main.tex:386-389`). -/
public theorem maxDeqDP_eq (Ψ : ℕ → ℕ → Bool) {l₁ u₁ l₂ u₂ : ℕ} (hl₁ : 1 ≤ l₁) (i j : ℕ) :
    maxDeqDP Ψ l₁ u₁ l₂ u₂ i j =
      if Ψ i j then rectWindowMax (maxDeqDP Ψ l₁ u₁ l₂ u₂) l₁ u₁ l₂ u₂ i j + 1 else 0 := by
  rw [maxDeqDP]
  split_ifs with hψ
  · congr 1
    simp only [rectWindowMax_eq]
    refine Finset.sup_congr rfl fun c _ ↦ Finset.sup_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hlt : r < i := by omega
    simp only [hlt, ↓reduceDIte]
  · rfl

/-- `maxDeqDP Ψ l₁ u₁ l₂ u₂ i j ≤ i + 1` whenever `1 ≤ l₁`. -/
public theorem maxDeqDP_le_succ (Ψ : ℕ → ℕ → Bool) {l₁ u₁ l₂ u₂ : ℕ} (hl₁ : 1 ≤ l₁) :
    ∀ i j, maxDeqDP Ψ l₁ u₁ l₂ u₂ i j ≤ i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j
    rw [maxDeqDP_eq Ψ hl₁]
    split_ifs
    · have hle : rectWindowMax (maxDeqDP Ψ l₁ u₁ l₂ u₂) l₁ u₁ l₂ u₂ i j ≤ i := by
        simp only [rectWindowMax_eq]
        refine Finset.sup_le fun c _ ↦ Finset.sup_le fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hlt : r < i := by omega
        have := ih r hlt c
        omega
      omega
    · omega

/-- Running prefix maximum of a matrix `M` over the first `idx` row-major cells of an `m × n`
grid. -/
public def matMaxPrefix (M : ℕ → ℕ → ℕ) (n idx : ℕ) : ℕ :=
  (Finset.range idx).sup fun t ↦ M (t / n) (t % n)

/-- `matMaxPrefix M n 0 = 0`. -/
public theorem matMaxPrefix_zero (M : ℕ → ℕ → ℕ) (n : ℕ) : matMaxPrefix M n 0 = 0 := by
  simp [matMaxPrefix]

/-- One row-major step of `matMaxPrefix`. -/
public theorem matMaxPrefix_succ (M : ℕ → ℕ → ℕ) {n i j : ℕ} (hj : j < n) :
    matMaxPrefix M n (i * n + j + 1) = max (matMaxPrefix M n (i * n + j)) (M i j) := by
  have hn : 0 < n := by omega
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]; omega
  have hmod : (i * n + j) % n = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [matMaxPrefix, Finset.range_add_one, Finset.sup_insert, hdiv, hmod, max_comm]

/-- For `LCS-1C` (`IsConstantGC c I.gc`), `maxDeqDP` with match predicate `v[i] = w[j]` and
window `[c.lower + 1, c.upper + 1]²` equals `incDP I i j` on all in-bounds cells
(`main.tex:396-400`). -/
public theorem maxDeqDP_eq_incDP (I : LCSMCInstance) {c : GapConstraint}
    (hconst : IsConstantGC c I.gc) (hvalid : c.Valid I.w.length) :
    let Ψ : ℕ → ℕ → Bool := fun i j ↦
      if hi : i < I.v.length then
        if hj : j < I.w.length then decide (I.v[i] = I.w[j]) else false
      else false
    ∀ i < I.v.length, ∀ j < I.w.length,
      maxDeqDP Ψ (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1) i j = incDP I i j := by
  intro Ψ i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi j hj
    have hlu : c.lower ≤ c.upper := hvalid.1
    rw [maxDeqDP_eq Ψ (by omega)]
    by_cases heq : I.v[i] = I.w[j]
    · have hψ : Ψ i j = true := by simp [Ψ, hi, hj, heq]
      rw [hψ, ite_eq_left rfl]
      set q := rectWindowMax (maxDeqDP Ψ (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1))
        (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1) i j
      apply le_antisymm
      · by_cases hq0 : q = 0
        · rw [hq0]; exact one_le_incDP_of_eq hi hj heq
        · obtain ⟨r, c', hr1, hr2, hc1, hc2, hreq⟩ := exists_eq_rectWindowMax (by omega) (by omega)
            (by omega) (by omega) (by omega : 0 < q)
          have hrlt : r < i := by omega
          have hrm : r < I.v.length := by omega
          have hcn : c' < I.w.length := by omega
          have hih := ih r hrlt hrm c' hcn
          have hinc_eq : incDP I r c' = q := hih.symm.trans hreq
          have hq1 : 1 ≤ q := by omega
          have hm1 : mcMat I q r c' = 1 := by rw [← hinc_eq]; exact mcMat_incDP_eq_one (by omega)
          have hq_le_r : q ≤ r + 1 := by rw [← hinc_eq]; exact incDP_le_succ_left
          have hqgc : q - 1 < I.gc.length := by have := I.hgc_len; omega
          have hgc_eq : I.gc[q - 1]'hqgc = c := hconst _ (List.getElem_mem hqgc)
          have hq_succ : q + 1 = (q - 1) + 2 := by omega
          apply le_incDP_of_mcMat (by omega)
          rw [hq_succ, mcMat_succ_succ I hqgc hi hj, hgc_eq]
          have hcond : I.v[i] = I.w[j] ∧ c.lower < i ∧ c.lower < j ∧
              0 < boxWinSum (mcMat I ((q - 1) + 1)) (c.upper - c.lower + 1)
                (i - c.lower - 1) (j - c.lower - 1) := by
            refine ⟨heq, by omega, by omega, ?_⟩
            rw [boxWinSum_pos_iff]
            have hqeq : q - 1 + 1 = q := by omega
            rw [hqeq]
            exact ⟨r, c', by omega, by omega, by omega, by omega, by omega⟩
          rw [ite_eq_left hcond]
      · set p := incDP I i j
        have hp1 : 1 ≤ p := one_le_incDP_of_eq hi hj heq
        by_cases hp_eq1 : p = 1
        · omega
        · have hm : mcMat I p i j = 1 := mcMat_incDP_eq_one hp1
          have hpm : p ≤ I.v.length := incDP_le_v I i j
          set t := p - 2
          have hpeq : p = t + 2 := by omega
          have htgc : t < I.gc.length := by have := I.hgc_len; omega
          have hgc_eq : I.gc[t]'htgc = c := hconst _ (List.getElem_mem htgc)
          rw [hpeq, mcMat_succ_succ I htgc hi hj, hgc_eq] at hm
          split_ifs at hm with hcond
          obtain ⟨_, hli, hlj, hbox⟩ := hcond
          rw [boxWinSum_pos_iff] at hbox
          obtain ⟨i', j', hi'1, hi'2, hj'1, hj'2, hm'pos⟩ := hbox
          have hm'1 : mcMat I (t + 1) i' j' = 1 := by
            have := mcMat_le_one I (t + 1) i' j'; omega
          have hle_inc : t + 1 ≤ incDP I i' j' := le_incDP_of_mcMat (by omega) hm'1
          have hih := ih i' (by omega) (by omega) j' (by omega)
          have hle_q : maxDeqDP Ψ (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1) i' j' ≤
              q :=
            le_rectWindowMax (by omega) (by omega) (by omega) (by omega)
          omega
    · have hψ : Ψ i j = false := by simp [Ψ, hi, hj, heq]
      rw [hψ, ite_eq_right (by decide)]
      exact (incDP_eq_zero_of_ne hi hj heq).symm

/-! ## Lemma 4 (`lem:maxdeq`): Higher-Order 2D Sliding-Window DP Engine -/

/-- Inner cell body of Lemma 4 (`lem:maxdeq`, `main.tex:384-390`) parameterized by an `O(1)`
Word-RAM predicate `psiCode` computing `Ψ(dqI, dqJ) ∈ {0, 1}` into `dqRes`. -/
public def maxDeq2DCellCode (psiCode : Code .standard 30) : Code .standard 30 :=
  .seq deq2DColStepCode
    (.seq deq2DRowStepCode
      (.seq (ram[ dqExtra0 ← dqRes ])
        (.seq psiCode
          (.seq (.branch (.lt dqZero dqRes)
              (.seq (ram[
                  dqExtra0 ← dqExtra0 + dqOne; dqS0 ← dqI * dqN; dqS0 ← dqS0 + dqJ;
                  dqS0 ← dqBase + dqS0; *dqS0 ← dqExtra0 ])
                (.branch (.lt dqAns dqExtra0) (ram[ dqAns ← dqExtra0 ]) (ram[ dqS0 ← dqZero ])))
              (ram[ dqS0 ← dqZero ]))
            (ram[ dqJ ← dqJ + dqOne ])))))

/-- Complete `O(m * n)` Word-RAM loop for **Lemma 4 (`lem:maxdeq`, `main.tex:382-390`)**,
parameterized by `psiCode`. -/
public def maxDeq2DCode (psiCode : Code .standard 30) : Code .standard 30 :=
  .loop (.lt dqI dqM)
    (.seq (ram[ dqJ ← #0; dqRHead ← #0; dqRTail ← #0 ])
      (.seq (.loop (.lt dqJ dqN) (maxDeq2DCellCode psiCode))
        (ram[ dqI ← dqI + dqOne ])))

/-- Helper: writing `M[i, j]` and updating `dqAns` when `Ψ i j` holds. -/
private theorem exec_maxDeq2DWriteBranch {Ψ : ℕ → ℕ → Bool}
    {base m n l₁ u₁ l₂ u₂ i j mv w : ℕ} {u4 : Data 30}
    (hl₁ : 1 ≤ l₁) (hi : i < m) (hj : j < n)
    (hmv_eq : mv = rectWindowMax (maxDeqDP Ψ l₁ u₁ l₂ u₂) l₁ u₁ l₂ u₂ i j)
    (hC : DeqConstEnv u4) (hI : u4.regs dqI = i) (hJ : u4.regs dqJ = j)
    (hN : u4.regs dqN = n) (hB : u4.regs dqBase = base)
    (hExtra : u4.regs dqExtra0 = mv)
    (hAns : u4.regs dqAns = matMaxPrefix (maxDeqDP Ψ l₁ u₁ l₂ u₂) n (i * n + j))
    (hRes : u4.regs dqRes = if Ψ i j then 1 else 0)
    (hFit : Fits w (base + deq2DSize m n + 8)) :
    let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
    ∃ u5, ExecWithin w
        (.branch (.lt dqZero dqRes)
          (.seq (ram[
              dqExtra0 ← dqExtra0 + dqOne; dqS0 ← dqI * dqN; dqS0 ← dqS0 + dqJ;
              dqS0 ← dqBase + dqS0; *dqS0 ← dqExtra0 ])
            (.branch (.lt dqAns dqExtra0) (ram[ dqAns ← dqExtra0 ]) (ram[ dqS0 ← dqZero ])))
          (ram[ dqS0 ← dqZero ])) u4 u5 10 ∧
      u5.mem = (if Ψ i j then Function.update u4.mem (base + i * n + j) (mv + 1) else u4.mem) ∧
      u5.regs dqAns = matMaxPrefix M n (i * n + j + 1) ∧
      DeqConstEnv u5 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqAns → r ≠ dqExtra0 → u5.regs r = u4.regs r) := by
  let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
  have hMij : M i j = if Ψ i j then mv + 1 else 0 := by rw [hmv_eq]; exact maxDeqDP_eq Ψ hl₁ i j
  have hsucc := matMaxPrefix_succ M (i := i) hj
  have hmv_le : mv ≤ i := by
    rw [hmv_eq]; simp only [rectWindowMax_eq]
    refine Finset.sup_le fun c _ ↦ Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have := maxDeqDP_le_succ Ψ (u₁ := u₁) (l₂ := l₂) (u₂ := u₂) hl₁ r c; omega
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have h3mn : 3 * m * n = m * n + m * n + m * n := by ring
  have hlt_mn : i * n + j < m * n := matIdx_lt hi hj
  by_cases hψ : Ψ i j = true
  · have hcψ : (Cond.lt dqZero dqRes).Holds u4 := by
      rw [Cond.holds_lt, hC.hzero, hRes, hψ]; decide
    have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
      simpa [deq2DSize_eq, Nat.add_assoc] using hFit
    have hwr : ExecWithin w (ram[
        dqExtra0 ← dqExtra0 + dqOne; dqS0 ← dqI * dqN; dqS0 ← dqS0 + dqJ;
        dqS0 ← dqBase + dqS0; *dqS0 ← dqExtra0 ]) u4
        (((((u4.set dqExtra0 (mv + 1)).set dqS0 (i * n)).set dqS0 (i * n + j)).set
          dqS0 (base + (i * n + j))).write (base + (i * n + j)) (mv + 1)) 5 := by
      wram_exec [hExtra, hC.hone, hI, hN, hJ, hB]
    let ua := ((((u4.set dqExtra0 (mv + 1)).set dqS0 (i * n)).set dqS0 (i * n + j)).set
      dqS0 (base + (i * n + j))).write (base + (i * n + j)) (mv + 1)
    have huamem : ua.mem = Function.update u4.mem (base + i * n + j) (mv + 1) := by
      change Function.update u4.mem (base + (i * n + j)) (mv + 1) = _; rw [Nat.add_assoc]
    have huaAns : ua.regs dqAns = matMaxPrefix M n (i * n + j) := hAns
    have huaEx : ua.regs dqExtra0 = mv + 1 := rfl
    have hFitMV1 : Fits w (mv + 1) := hFit3.of_le (by omega)
    by_cases hltA : matMaxPrefix M n (i * n + j) < mv + 1
    · have hcA : (Cond.lt dqAns dqExtra0).Holds ua := by
        rw [Cond.holds_lt, huaAns, huaEx]; exact hltA
      have hsetA : ExecWithin (B := .standard) w (ram[ dqAns ← dqExtra0 ]) ua
          (ua.set dqAns (mv + 1)) 1 := by wram_exec [huaEx]
      refine ⟨ua.set dqAns (mv + 1),
        (ExecWithin.branch_pos hcψ (hwr.seq (ExecWithin.branch_pos hcA hsetA))).mono (by omega),
        by change ua.mem = _; rw [huamem, hψ]; rfl,
        by change mv + 1 = _; rw [hsucc, hMij, hψ]; simp; omega,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr hA hE ↦ by
          have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp [ua, Data.set, Data.write, hA, hE, h0]⟩
    · have hcA : ¬(Cond.lt dqAns dqExtra0).Holds ua := by
        rw [Cond.holds_lt, huaAns, huaEx]; exact hltA
      have hset0 : ExecWithin (B := .standard) w (ram[ dqS0 ← dqZero ]) ua
          (ua.set dqS0 0) 1 := by wram_exec [show ua.regs dqZero = 0 from hC.hzero]
      refine ⟨ua.set dqS0 0,
        (ExecWithin.branch_pos hcψ (hwr.seq (ExecWithin.branch_neg hcA hset0))).mono (by omega),
        by change ua.mem = _; rw [huamem, hψ]; rfl,
        by change ua.regs dqAns = _; rw [huaAns, hsucc, hMij, hψ]; simp; omega,
        ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr _ hE ↦ by
          have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp [ua, Data.set, Data.write, hE, h0]⟩
  · have hψf : Ψ i j = false := Bool.eq_false_iff.mpr hψ
    have hcψ : ¬(Cond.lt dqZero dqRes).Holds u4 := by
      rw [Cond.holds_lt, hC.hzero, hRes, hψf]; decide
    have hnoop : ExecWithin (B := .standard) w (ram[ dqS0 ← dqZero ]) u4 (u4.set dqS0 0) 1 := by
      wram_exec [hC.hzero]
    refine ⟨u4.set dqS0 0, (ExecWithin.branch_neg hcψ hnoop).mono (by omega),
      by change u4.mem = _; rw [hψf]; rfl,
      by change u4.regs dqAns = _; rw [hAns, hsucc, hMij, hψf]; simp; rfl,
      ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr _ _ ↦ by
        have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        simp [Data.set, h0]⟩

/-- Helper: one cell execution of `maxDeq2DCellCode psiCode` at `(i, j)`. -/
private theorem exec_maxDeq2DCell {Ψ : ℕ → ℕ → Bool} {psiCode : Code .standard 30} {T_ψ : ℕ}
    {base m n l₁ u₁ l₂ u₂ i j w : ℕ} {x u : Data 30}
    (hl₁ : 1 ≤ l₁) (hlu₁ : l₁ ≤ u₁) (hl₂ : 1 ≤ l₂) (hlu₂ : l₂ ≤ u₂)
    (hi : i < m) (hj : j < n)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hL1 : x.regs dqL1 = l₁) (hU1 : x.regs dqU1 = u₁)
    (hL2 : x.regs dqL2 = l₂) (hU2 : x.regs dqU2 = u₂)
    (hFit : Fits w (base + deq2DSize m n + 8))
    (hPsi : ∀ (i j : ℕ) (s : Data 30), i < m → j < n →
      DeqConstEnv s → s.regs dqI = i → s.regs dqJ = j →
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
        r ≠ dqExtra0 → s.regs r = x.regs r) →
      Modifies (Block.mk base (deq2DSize m n)).footprint x.mem s.mem →
      ∃ y, ExecWithin w psiCode s y T_ψ ∧
        y.mem = s.mem ∧ y.regs dqRes = (if Ψ i j then 1 else 0) ∧
        DeqConstEnv y ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = s.regs r))
    (huI : u.regs dqI = i) (huJ : u.regs dqJ = j) (huC : DeqConstEnv u)
    (huFix : ∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
      r ≠ dqExtra0 → u.regs r = x.regs r)
    (huAns : u.regs dqAns = matMaxPrefix (maxDeqDP Ψ l₁ u₁ l₂ u₂) n (i * n + j))
    (huDone : ∀ r < i, ∀ c < n, u.mem (base + r * n + c) = maxDeqDP Ψ l₁ u₁ l₂ u₂ r c)
    (huRowDone : ∀ c < j, u.mem (base + i * n + c) = maxDeqDP Ψ l₁ u₁ l₂ u₂ i c)
    (huRowRest : ∀ c, j ≤ c → c < n → u.mem (base + i * n + c) = 0)
    (huRest : ∀ r, i + 1 ≤ r → r < m → ∀ c < n, u.mem (base + r * n + c) = 0)
    (huCols : Deq2DColsState base m n l₁ u₁ (maxDeqDP Ψ l₁ u₁ l₂ u₂) i j u.mem)
    (huRow : Deq2DRowState base m n l₁ u₁ l₂ u₂ (maxDeqDP Ψ l₁ u₁ l₂ u₂) i j
      (u.regs dqRHead) (u.regs dqRTail) u.mem)
    (huMod : Modifies (Block.mk base (deq2DSize m n)).footprint x.mem u.mem) :
    let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
    ∃ z T, ExecWithin w (maxDeq2DCellCode psiCode) u z T ∧
      T + 16 * colDeqPot base m n z.mem + 16 * (z.regs dqRTail - z.regs dqRHead) ≤
        16 * colDeqPot base m n u.mem + 16 * (u.regs dqRTail - u.regs dqRHead) + (T_ψ + 204) ∧
      z.regs dqI = i ∧ z.regs dqJ = j + 1 ∧ DeqConstEnv z ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
        r ≠ dqExtra0 → z.regs r = x.regs r) ∧
      z.regs dqAns = matMaxPrefix M n (i * n + j + 1) ∧
      (∀ r < i, ∀ c < n, z.mem (base + r * n + c) = M r c) ∧
      (∀ c < j + 1, z.mem (base + i * n + c) = M i c) ∧
      (∀ c, j + 1 ≤ c → c < n → z.mem (base + i * n + c) = 0) ∧
      (∀ r, i + 1 ≤ r → r < m → ∀ c < n, z.mem (base + r * n + c) = 0) ∧
      Deq2DColsState base m n l₁ u₁ M i (j + 1) z.mem ∧
      Deq2DRowState base m n l₁ u₁ l₂ u₂ M i (j + 1) (z.regs dqRHead) (z.regs dqRTail) z.mem ∧
      Modifies (Block.mk base (deq2DSize m n)).footprint x.mem z.mem := by
  let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have h2mn : 2 * m * n = m * n + m * n := by ring
  have h3mn : 3 * m * n = m * n + m * n + m * n := by ring
  have hun : u.regs dqN = n := (huFix _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hN
  have hum : u.regs dqM = m := (huFix _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hM
  have huB : u.regs dqBase = base := (huFix _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hBase
  have huL1 : u.regs dqL1 = l₁ := (huFix _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hL1
  have huU1 : u.regs dqU1 = u₁ := (huFix _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hU1
  have huL2 : u.regs dqL2 = l₂ := (huFix _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hL2
  have huU2 : u.regs dqU2 = u₂ := (huFix _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hU2
  have hFitM : ∀ r < i, Fits w (M r j) := fun r hr ↦
    hFit.of_le (by
      have : M r j ≤ r + 1 := maxDeqDP_le_succ Ψ (u₁ := u₁) (l₂ := l₂) (u₂ := u₂) hl₁ r j
      simp only [deq2DSize_eq]; omega)
  obtain ⟨u1, T_col, hu1, hpot_col, hu1Cols, hMod_col, hu1C, hu1Hi⟩ :=
    exec_deq2DColStep hl₁ hlu₁ hi hj huC huB hum hun huL1 huU1 huI huJ
      (fun r hr ↦ (huDone r hr j hj).symm) huCols hFit hFitM
  have hu1Mod : Modifies (Block.mk base (deq2DSize m n)).footprint x.mem u1.mem :=
    modifies_trans huMod (modifies_mono hMod_col (by omega) (by simp only [deq2DSize_eq]; omega))
  have hu1Row : Deq2DRowState base m n l₁ u₁ l₂ u₂ M i j
      (u1.regs dqRHead) (u1.regs dqRTail) u1.mem := by
    rw [hu1Hi _ (by decide), hu1Hi _ (by decide)]
    exact huRow.of_mem_eq hl₂ (by omega) fun a ha1 ha2 ↦
      hMod_col a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hFitCM : ∀ c < j, Fits w (windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁)) := by
    intro c _
    have hle : windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁) ≤ i := by
      simp only [windowMax1D_eq]
      refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have : M r c ≤ r + 1 := maxDeqDP_le_succ Ψ (u₁ := u₁) (l₂ := l₂) (u₂ := u₂) hl₁ r c; omega
    exact hFit.of_le (by simp only [deq2DSize_eq]; omega)
  obtain ⟨u2, T_row, hu2, hpot_row, hu2Res, hu2Row, hMod_row, hu2C, hu2Hi⟩ :=
    exec_deq2DRowStep hl₂ hlu₂ hi hj hu1C
      ((hu1Hi _ (by decide)).trans huB) ((hu1Hi _ (by decide)).trans hum)
      ((hu1Hi _ (by decide)).trans hun) ((hu1Hi _ (by decide)).trans huL2)
      ((hu1Hi _ (by decide)).trans huU2) ((hu1Hi _ (by decide)).trans huJ)
      rfl rfl (fun c hc ↦ hu1Cols.colMax_eq (by omega)) hu1Row hFit hFitCM
  have hu2Mod : Modifies (Block.mk base (deq2DSize m n)).footprint x.mem u2.mem :=
    modifies_trans hu1Mod (modifies_mono hMod_row (by omega) (by simp only [deq2DSize_eq]; omega))
  have hrow_pres_cols : ∀ a, a < base + 3 * m * n + 3 * n → u2.mem a = u1.mem a :=
    fun a ha ↦ hMod_row a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hcol_pres_M : ∀ r < m, ∀ c < n, u2.mem (base + r * n + c) = u.mem (base + r * n + c) := by
    intro r hr c hc
    have hlt := matIdx_lt hr hc
    rw [hrow_pres_cols _ (by omega)]
    exact hMod_col _ (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hpot_u2 : colDeqPot base m n u2.mem = colDeqPot base m n u1.mem :=
    colDeqPot_of_mem_eq fun a _ ha2 ↦ hrow_pres_cols a (by omega)
  set mv := rectWindowMax M l₁ u₁ l₂ u₂ i j
  have hmv_le : mv ≤ i := by
    simp only [mv, rectWindowMax_eq]
    refine Finset.sup_le fun c _ ↦ Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have : M r c ≤ r + 1 := maxDeqDP_le_succ Ψ (u₁ := u₁) (l₂ := l₂) (u₂ := u₂) hl₁ r c; omega
  have hFitMV : Fits w mv := hFit.of_le (by simp only [deq2DSize_eq]; omega)
  have hsaveE : ExecWithin (B := .standard) w (ram[ dqExtra0 ← dqRes ]) u2
      (u2.set dqExtra0 mv) 1 := by wram_exec [hu2Res]
  let u3 := u2.set dqExtra0 mv
  have hu3Fix : ∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead →
      r ≠ dqRTail → r ≠ dqExtra0 → u3.regs r = x.regs r :=
    fun r hr h1 h2 h3 h4 h5 h6 ↦ by
      change (u2.set dqExtra0 mv).regs r = x.regs r
      simp only [Data.set, Function.update_of_ne h6]
      rw [hu2Hi r hr h4 h5, hu1Hi r hr]
      exact huFix r hr h1 h2 h3 h4 h5 h6
  obtain ⟨u4, hu4, hu4mem, hu4Res, hu4C, hu4Hi⟩ := hPsi i j u3 hi hj
    ⟨hu2C.hzero, hu2C.hone, hu2C.htwo⟩
    ((hu2Hi _ (by decide) (by decide) (by decide)).trans ((hu1Hi _ (by decide)).trans huI))
    ((hu2Hi _ (by decide) (by decide) (by decide)).trans ((hu1Hi _ (by decide)).trans huJ))
    hu3Fix hu2Mod
  have hu4I : u4.regs dqI = i :=
    (hu4Hi _ (by decide)).trans ((hu2Hi _ (by decide) (by decide) (by decide)).trans
      ((hu1Hi _ (by decide)).trans huI))
  have hu4J : u4.regs dqJ = j :=
    (hu4Hi _ (by decide)).trans ((hu2Hi _ (by decide) (by decide) (by decide)).trans
      ((hu1Hi _ (by decide)).trans huJ))
  have hu4Ans : u4.regs dqAns = matMaxPrefix M n (i * n + j) :=
    (hu4Hi _ (by decide)).trans ((hu2Hi _ (by decide) (by decide) (by decide)).trans
      ((hu1Hi _ (by decide)).trans huAns))
  obtain ⟨u5, hu5, hu5mem_u4, hu5Ans, hu5C, hu5Hi⟩ := exec_maxDeq2DWriteBranch hl₁ hi hj rfl hu4C
    hu4I hu4J ((hu4Hi _ (by decide)).trans ((hu3Fix _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hN))
    ((hu4Hi _ (by decide)).trans ((hu3Fix _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hBase))
    ((hu4Hi _ (by decide)).trans rfl) hu4Ans hu4Res hFit
  have hu5mem : u5.mem = (if Ψ i j then Function.update u2.mem (base + i * n + j) (mv + 1)
      else u2.mem) := by
    rw [hu5mem_u4, hu4mem]; rfl
  have hincJ : ExecWithin w (ram[ dqJ ← dqJ + dqOne ]) u5 (u5.set dqJ (j + 1)) 1 := by
    have hFj1 : Fits w (j + 1) := hFit.of_le (by simp only [deq2DSize_eq]; omega)
    wram_exec [show u5.regs dqJ = j from (hu5Hi _ (by decide) (by decide) (by decide)).trans hu4J,
      hu5C.hone]
  let z := u5.set dqJ (j + 1)
  have hzmem : z.mem = u5.mem := rfl
  have hzRH : z.regs dqRHead = u2.regs dqRHead :=
    (hu5Hi _ (by decide) (by decide) (by decide)).trans (hu4Hi _ (by decide))
  have hzRT : z.regs dqRTail = u2.regs dqRTail :=
    (hu5Hi _ (by decide) (by decide) (by decide)).trans (hu4Hi _ (by decide))
  have hlt_mn : i * n + j < m * n := matIdx_lt hi hj
  have hpot_z : colDeqPot base m n z.mem = colDeqPot base m n u1.mem := by
    rw [hzmem, hu5mem]
    split_ifs
    · rw [← hpot_u2]
      exact colDeqPot_of_mem_eq fun a ha1 _ ↦ Function.update_of_ne (by omega) _ _
    · exact hpot_u2
  have hCols_u2 : Deq2DColsState base m n l₁ u₁ M i (j + 1) u2.mem :=
    hu1Cols.of_mem_eq hl₁ hi (by omega) fun a _ ha2 ↦ hrow_pres_cols a ha2
  have hCols_z : Deq2DColsState base m n l₁ u₁ M i (j + 1) z.mem := by
    rw [hzmem, hu5mem]
    split_ifs
    · exact hCols_u2.of_mem_eq hl₁ hi (by omega) fun a ha1 _ ↦ Function.update_of_ne (by omega) _ _
    · exact hCols_u2
  have hRow_z : Deq2DRowState base m n l₁ u₁ l₂ u₂ M i (j + 1)
      (z.regs dqRHead) (z.regs dqRTail) z.mem := by
    rw [hzRH, hzRT, hzmem, hu5mem]
    split_ifs
    · exact hu2Row.of_mem_eq hl₂ (by omega) fun a ha1 _ ↦ Function.update_of_ne (by omega) _ _
    · exact hu2Row
  have hMod_z : Modifies (Block.mk base (deq2DSize m n)).footprint x.mem z.mem := by
    intro addr hnot
    have hnot' : ¬(base ≤ addr ∧ addr < base + deq2DSize m n) := by
      simpa only [Block.mem_footprint, Block.Owns] using hnot
    rw [hzmem, hu5mem]
    split_ifs
    · rw [Function.update_of_ne (fun h ↦ hnot' (by simp only [deq2DSize_eq]; omega))]
      exact hu2Mod addr hnot
    · exact hu2Mod addr hnot
  have hMij_eq : M i j = if Ψ i j then mv + 1 else 0 := maxDeqDP_eq Ψ hl₁ i j
  have hu1RH : u1.regs dqRHead = u.regs dqRHead := hu1Hi _ (by decide)
  have hu1RT : u1.regs dqRTail = u.regs dqRTail := hu1Hi _ (by decide)
  rw [hu1RH, hu1RT] at hpot_row
  refine ⟨z, T_col + T_row + 1 + T_ψ + 10 + 1,
    (hu1.seq (hu2.seq (hsaveE.seq (hu4.seq (hu5.seq hincJ))))).mono (by omega),
    by rw [hpot_z, hzRH, hzRT]; omega,
    (hu5Hi _ (by decide) (by decide) (by decide)).trans hu4I, rfl,
    ⟨hu5C.hzero, hu5C.hone, hu5C.htwo⟩,
    fun r hr h1 h2 h3 h4 h5 h6 ↦ by
      change (u5.set dqJ (j + 1)).regs r = x.regs r
      simp only [Data.set, Function.update_of_ne h2]
      rw [hu5Hi r hr h3 h6, hu4Hi r hr]; exact hu3Fix r hr h1 h2 h3 h4 h5 h6,
    hu5Ans,
    fun r hr c hc ↦ by
      rw [hzmem, hu5mem]
      split_ifs
      · rw [Function.update_of_ne (fun heq ↦ by
          have := matIdx_inj hc hj heq; omega)]
        rw [hcol_pres_M r (by omega) c hc]; exact huDone r hr c hc
      · rw [hcol_pres_M r (by omega) c hc]; exact huDone r hr c hc,
    fun c hc ↦ by
      rw [hzmem, hu5mem]
      by_cases hcj : c = j
      · subst hcj
        split_ifs with hψ
        · rw [Function.update_self]; change mv + 1 = M i c; rw [hMij_eq, hψ]; rfl
        · rw [hcol_pres_M i hi c hj, huRowRest c le_rfl hj]
          change 0 = M i c; rw [hMij_eq, Bool.eq_false_iff.mpr hψ]; rfl
      · split_ifs
        · rw [Function.update_of_ne (by omega), hcol_pres_M i hi c (by omega)]
          exact huRowDone c (by omega)
        · rw [hcol_pres_M i hi c (by omega)]; exact huRowDone c (by omega),
    fun c hc1 hc2 ↦ by
      rw [hzmem, hu5mem]
      split_ifs
      · rw [Function.update_of_ne (by omega), hcol_pres_M i hi c hc2]
        exact huRowRest c (by omega) hc2
      · rw [hcol_pres_M i hi c hc2]; exact huRowRest c (by omega) hc2,
    fun r hr1 hr2 c hc ↦ by
      rw [hzmem, hu5mem]
      split_ifs
      · rw [Function.update_of_ne (fun heq ↦ by
          have := matIdx_inj hc hj heq; omega)]
        rw [hcol_pres_M r hr2 c hc]; exact huRest r hr1 hr2 c hc
      · rw [hcol_pres_M r hr2 c hc]; exact huRest r hr1 hr2 c hc,
    hCols_z, hRow_z, hMod_z⟩

/-- **Lemma 4 (`lem:maxdeq`, `main.tex:378-391`)**: given any `O(1)` Word-RAM predicate `psiCode`
computing `Ψ(i, j)` into `dqRes` in `T_ψ` instructions (preserving memory and all caller
registers `14..29`), `maxDeq2DCode psiCode` computes the DP matrix `M = maxDeqDP Ψ l₁ u₁ l₂ u₂`
at `base` and its maximum `matMaxPrefix M n (m * n)` in `dqAns` in at most
`m * (n * (T_ψ + 206) + 8) + 2` standard-basis Word-RAM instructions. -/
public theorem exec_maxDeq2D {Ψ : ℕ → ℕ → Bool} {psiCode : Code .standard 30} {T_ψ : ℕ}
    {base m n l₁ u₁ l₂ u₂ w : ℕ} {x : Data 30}
    (hl₁ : 1 ≤ l₁) (hlu₁ : l₁ ≤ u₁) (hl₂ : 1 ≤ l₂) (hlu₂ : l₂ ≤ u₂)
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hL1 : x.regs dqL1 = l₁) (hU1 : x.regs dqU1 = u₁)
    (hL2 : x.regs dqL2 = l₂) (hU2 : x.regs dqU2 = u₂)
    (hI0 : x.regs dqI = 0) (hAns0 : x.regs dqAns = 0)
    (hZero : ∀ k < deq2DSize m n, x.mem (base + k) = 0)
    (hFit : Fits w (base + deq2DSize m n + m + 8))
    (hPsi : ∀ (i j : ℕ) (s : Data 30), i < m → j < n →
      DeqConstEnv s → s.regs dqI = i → s.regs dqJ = j →
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
        r ≠ dqExtra0 → s.regs r = x.regs r) →
      Modifies (Block.mk base (deq2DSize m n)).footprint x.mem s.mem →
      ∃ y, ExecWithin w psiCode s y T_ψ ∧
        y.mem = s.mem ∧ y.regs dqRes = (if Ψ i j then 1 else 0) ∧
        DeqConstEnv y ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = s.regs r)) :
    let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
    ∃ y, ExecWithin w (maxDeq2DCode psiCode) x y (m * (n * (T_ψ + 206) + 8) + 2) ∧
      MatAt base m n M y.mem ∧
      y.regs dqAns = matMaxPrefix M n (m * n) ∧
      Modifies (Block.mk base (deq2DSize m n)).footprint x.mem y.mem := by
  let M := maxDeqDP Ψ l₁ u₁ l₂ u₂
  let K_cell := T_ψ + 204
  let I_out (s : Data 30) : Prop :=
    s.regs dqI ≤ m ∧ DeqConstEnv s ∧
    (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
      r ≠ dqExtra0 → s.regs r = x.regs r) ∧
    s.regs dqAns = matMaxPrefix M n (s.regs dqI * n) ∧
    (∀ r < s.regs dqI, ∀ c < n, s.mem (base + r * n + c) = M r c) ∧
    (∀ r, s.regs dqI ≤ r → r < m → ∀ c < n, s.mem (base + r * n + c) = 0) ∧
    Deq2DColsState base m n l₁ u₁ M (s.regs dqI) 0 s.mem ∧
    Modifies (Block.mk base (deq2DSize m n)).footprint x.mem s.mem
  let Φ_out (s : Data 30) : ℕ :=
    (m - s.regs dqI) * (n * (K_cell + 2) + 8) + 16 * colDeqPot base m n s.mem
  have hInitCols := deq2DColsState_zero_init (base := base) (m := m) (n := n) (l₁ := l₁)
    (u₁ := u₁) (M := M) hZero
  have hI_init : I_out x := by
    have h3mn : 3 * m * n = m * n + m * n + m * n := by ring
    refine ⟨by omega, hC, fun _ _ _ _ _ _ _ _ ↦ rfl,
      by rw [hI0, zero_mul, matMaxPrefix_zero, hAns0],
      fun _ hr ↦ by omega,
      fun r _ hrm c hcn ↦ by
        have hlt := matIdx_lt hrm hcn
        rw [Nat.add_assoc]; exact hZero _ (by simp only [deq2DSize_eq]; omega),
      by rw [hI0]; exact hInitCols.1, fun _ _ ↦ rfl⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_potential (cond := .lt dqI dqM)
    (body := .seq (ram[ dqJ ← #0; dqRHead ← #0; dqRTail ← #0 ])
      (.seq (.loop (.lt dqJ dqN) (maxDeq2DCellCode psiCode)) (ram[ dqI ← dqI + dqOne ])))
    I_out Φ_out
    (fun s hs hc ↦ by
      rcases hs with ⟨hsIle, hsC, hsFix, hsAns, hsDone, hsRest, hsCols, hsMod⟩
      have hsm : s.regs dqM = m := (hsFix _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hM
      set i := s.regs dqI with hi_eq
      have hi : i < m := by rw [Cond.holds_lt, hsm] at hc; exact hc
      have hreset : ExecWithin (B := .standard) w (ram[ dqJ ← #0; dqRHead ← #0; dqRTail ← #0 ]) s
          (((s.set dqJ 0).set dqRHead 0).set dqRTail 0) 3 := by wram_exec
      let t0 := ((s.set dqJ 0).set dqRHead 0).set dqRTail 0
      let I_in (u : Data 30) : Prop :=
        u.regs dqJ ≤ n ∧ u.regs dqI = i ∧ DeqConstEnv u ∧
        (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
          r ≠ dqExtra0 → u.regs r = x.regs r) ∧
        u.regs dqAns = matMaxPrefix M n (i * n + u.regs dqJ) ∧
        (∀ r < i, ∀ c < n, u.mem (base + r * n + c) = M r c) ∧
        (∀ c < u.regs dqJ, u.mem (base + i * n + c) = M i c) ∧
        (∀ c, u.regs dqJ ≤ c → c < n → u.mem (base + i * n + c) = 0) ∧
        (∀ r, i + 1 ≤ r → r < m → ∀ c < n, u.mem (base + r * n + c) = 0) ∧
        Deq2DColsState base m n l₁ u₁ M i (u.regs dqJ) u.mem ∧
        Deq2DRowState base m n l₁ u₁ l₂ u₂ M i (u.regs dqJ)
          (u.regs dqRHead) (u.regs dqRTail) u.mem ∧
        Modifies (Block.mk base (deq2DSize m n)).footprint x.mem u.mem
      let Φ_in (u : Data 30) : ℕ :=
        (n - u.regs dqJ) * (K_cell + 2) + 16 * colDeqPot base m n u.mem +
        16 * (u.regs dqRTail - u.regs dqRHead)
      have ht0Fix : ∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead →
          r ≠ dqRTail → r ≠ dqExtra0 → t0.regs r = x.regs r :=
        fun r hr hI' hJ' hA' hRH' hRT' hE' ↦ by
          have : t0.regs r = s.regs r := by simp [t0, Data.set, hJ', hRH', hRT']
          rw [this]; exact hsFix r hr hI' hJ' hA' hRH' hRT' hE'
      have hIin0 : I_in t0 := by
        have ht0J : t0.regs dqJ = 0 := rfl
        have ht0RH : t0.regs dqRHead = 0 := rfl
        have ht0RT : t0.regs dqRTail = 0 := rfl
        refine ⟨Nat.zero_le _, hi_eq.symm, ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, ht0Fix,
          by change s.regs dqAns = matMaxPrefix M n (i * n + 0); simpa using hsAns,
          hsDone, fun _ hc ↦ by rw [ht0J] at hc; omega, fun c _ hcn ↦ hsRest i le_rfl hi c hcn,
          fun r hr1 hr2 c hcn ↦ hsRest r (by omega) hr2 c hcn,
          hsCols, by rw [ht0J, ht0RH, ht0RT]; exact Deq2DRowState.empty, hsMod⟩
      obtain ⟨t1, T_in, ht1, hIt1, hstop_in, hTin⟩ := ExecWithin.loop_potential_retain
        (cond := .lt dqJ dqN) (body := maxDeq2DCellCode psiCode) I_in Φ_in
        (fun u hu hcu ↦ by
          rcases hu with ⟨_, huI, huC, huFix, huAns, huDone, huRowDone, huRowRest,
            huRest, huCols, huRow, huMod⟩
          have hun : u.regs dqN = n := (huFix _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hN
          set j := u.regs dqJ with hj_eq
          have hj : j < n := by rw [Cond.holds_lt, hun] at hcu; exact hcu
          obtain ⟨z, T_c, hz, hpot_c, hzI, hzJ, hzC, hzFix, hzAns, hzDone, hzRD, hzRR, hzRest,
            hzCols, hzRow, hzMod⟩ :=
            exec_maxDeq2DCell hl₁ hlu₁ hl₂ hlu₂ hi hj hBase hM hN hL1 hU1 hL2 hU2
              (hFit.of_le (by omega)) hPsi
              huI hj_eq.symm huC huFix huAns huDone huRowDone huRowRest huRest huCols huRow huMod
          refine ⟨z, T_c, hz, ⟨by omega, hzI, hzC, hzFix, by rw [hzJ]; exact hzAns, hzDone,
            by rw [hzJ]; exact hzRD, by rw [hzJ]; exact hzRR, hzRest,
            by rw [hzJ]; exact hzCols, by rw [hzJ]; exact hzRow, hzMod⟩, ?_⟩
          dsimp only [Φ_in, K_cell]
          rw [hzJ, ← hj_eq]
          have hmul_step : (n - j) * (T_ψ + 204 + 2) =
              (n - (j + 1)) * (T_ψ + 204 + 2) + (T_ψ + 206) := by
            have : n - j = (n - (j + 1)) + 1 := by omega
            rw [this]; ring
          omega)
        hIin0
      rcases hIt1 with ⟨_, ht1I, ht1C, ht1Fix, ht1Ans, ht1Done, ht1RowDone, _,
        ht1Rest, ht1Cols, _, ht1Mod⟩
      have ht1J : t1.regs dqJ = n := by
        have ht1N : t1.regs dqN = n := (ht1Fix _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hN
        simp only [Cond.holds_lt, ht1N] at hstop_in; omega
      have hincI : ExecWithin w (ram[ dqI ← dqI + dqOne ]) t1 (t1.set dqI (i + 1)) 1 := by
        have hFi1 : Fits w (i + 1) := hFit.of_le (by omega)
        wram_exec [ht1I, ht1C.hone]
      let t2 := t1.set dqI (i + 1)
      have hmul_idx : i * n + n = (i + 1) * n := by ring
      refine ⟨t2, 3 + T_in + 1, (hreset.seq (ht1.seq hincI)).mono (by omega), ?_, ?_⟩
      · refine ⟨by change i + 1 ≤ m; omega, ⟨ht1C.hzero, ht1C.hone, ht1C.htwo⟩,
          fun r hr h1 h2 h3 h4 h5 h6 ↦ by
            change (t1.set dqI (i + 1)).regs r = x.regs r
            simp only [Data.set, Function.update_of_ne h1]
            exact ht1Fix r hr h1 h2 h3 h4 h5 h6,
          by change t1.regs dqAns = matMaxPrefix M n ((i + 1) * n)
             rw [ht1Ans, ht1J, hmul_idx],
          fun r hr c hc ↦ by
            change r < i + 1 at hr
            by_cases hri : r = i
            · subst hri; exact ht1RowDone c (by omega)
            · exact ht1Done r (by omega) c hc,
          fun r hr1 hr2 c hc ↦ ht1Rest r hr1 hr2 c hc,
          by change Deq2DColsState base m n l₁ u₁ M (i + 1) 0 t1.mem
             rw [ht1J] at ht1Cols; exact ht1Cols.nextRow,
          ht1Mod⟩
      · dsimp only [Φ_out, Φ_in] at hTin ⊢
        have ht0J : t0.regs dqJ = 0 := rfl
        have ht0RH : t0.regs dqRHead = 0 := rfl
        have ht0RT : t0.regs dqRTail = 0 := rfl
        have ht0mem : t0.mem = s.mem := rfl
        rw [ht0J, ht0RH, ht0RT, ht0mem, Nat.sub_zero] at hTin
        have hm_step : (m - i) * (n * (K_cell + 2) + 8) =
            (m - (i + 1)) * (n * (K_cell + 2) + 8) + (n * (K_cell + 2) + 8) := by
          have : m - i = (m - (i + 1)) + 1 := by omega
          rw [this]; ring
        change 3 + T_in + 1 + 2 + ((m - (i + 1)) * (n * (K_cell + 2) + 8) +
          16 * colDeqPot base m n t1.mem) ≤ (m - i) * (n * (K_cell + 2) + 8) +
          16 * colDeqPot base m n s.mem
        omega)
    hI_init
  rcases hIy with ⟨hyIle, _, hyFix, hyAns, hyDone, _, _, hyMod⟩
  have hyI : y.regs dqI = m := by
    have hym : y.regs dqM = m := (hyFix _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hM
    simp only [Cond.holds_lt, hym] at hstop; omega
  have hΦ0 : Φ_out x = m * (n * (T_ψ + 206) + 8) := by
    dsimp only [Φ_out, K_cell]
    rw [hI0, Nat.sub_zero, hInitCols.2]; ring
  rw [hΦ0] at hy
  exact ⟨y, hy, ⟨fun r hr c hc ↦ hyDone r (by omega) c hc⟩, by rw [hyAns, hyI], hyMod⟩

/-! ## Theorem 2: `O(N)` Word-RAM Algorithm for `LCS-1C` -/

private def lcs1CPsiCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← dqVBase + dqI; dqS0 ← *dqS0;
      dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ])
    (.branch (.eq dqS0 dqS1) (ram[ dqRes ← #1 ]) (ram[ dqRes ← #0 ]))

private def lcs1CSetup : Code .standard 30 :=
  .seq (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqVBase ← #3; dqWBase ← dqVBase + dqM;
      dqS0 ← dqWBase + dqN;
      dqBase ← dqM + dqM; dqBase ← dqS0 + dqBase;
      dqAns ← #0; dqI ← #0 ])
    (.branch (.lt dqOne dqM)
      (ram[
        dqL1 ← *dqS0; dqL1 ← dqL1 + dqOne; dqL2 ← dqL1;
        dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ])
      (ram[ dqL1 ← #1; dqU1 ← #1; dqL2 ← #1; dqU2 ← #1 ]))

private def lcs1CCode : Code .standard 30 :=
  .seq lcs1CSetup (maxDeq2DCode lcs1CPsiCode)

/-- Fixed 30-register standard-basis Word-RAM program implementing the `O(N)` algorithm for
`LCS-1C` (Theorem 2, `main.tex:393-400`). -/
public def lcs1CProgram : Program .standard 30 :=
  lcs1CCode.program dqAns

/-- Full execution certificate for `lcs1CProgram` on any `LCS-1C` instance (`IsConstantGC`). -/
public theorem computesInTime_lcs1CProgram :
    lcs1CProgram.ComputesInTime
      (fun _ (I : { I : LCSMCInstance // ∃ c, IsConstantGC c I.gc }) ↦ I.1.encode)
      (fun I _ ↦ 224 * I.1.v.length * I.1.w.length + 8 * I.1.v.length + 30)
      (fun I w ↦ I.1.FitsWidth w)
      (fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) := by
  unfold lcs1CProgram
  refine lcs1CCode.computesInTime_program
    (encode := fun _ (I : { I : LCSMCInstance // ∃ c, IsConstantGC c I.gc }) ↦ I.1.encode)
    (time := fun I _ ↦ 224 * I.1.v.length * I.1.w.length + 8 * I.1.v.length + 29)
    (allowed := fun I w ↦ I.1.FitsWidth w)
    (f := fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) dqAns fun ⟨I, c0, hconst0⟩ w hw _ ↦ ?_
  set m := I.v.length
  set n := I.w.length
  have hFitBig : Fits w (8 * m * n + 4 * m + 4 * n + 32) := hw.1
  have hm_mem : (Data.init I.encode : Data 30).mem 1 = m := I.init_mem_m
  have hn_mem : (Data.init I.encode : Data 30).mem 2 = n := I.init_mem_n
  let s0 : Data 30 :=
    ((((((((((((Data.init I.encode : Data 30).set dqZero 0).set dqOne 1).set dqTwo 2).set
      dqM m).set dqN n).set dqVBase 3).set dqWBase (3 + m)).set dqS0 (3 + m + n)).set
      dqBase (m + m)).set dqBase (3 + m + n + (m + m))).set dqAns 0).set dqI 0
  have hpre : ExecWithin w (ram[
      dqZero ← #0; dqOne ← #1; dqTwo ← #2;
      dqM ← *dqOne; dqN ← *dqTwo;
      dqVBase ← #3; dqWBase ← dqVBase + dqM;
      dqS0 ← dqWBase + dqN;
      dqBase ← dqM + dqM; dqBase ← dqS0 + dqBase;
      dqAns ← #0; dqI ← #0 ]) (.init I.encode) s0 12 := by
    wram_exec [hm_mem, hn_mem]
  have hbase_eq : 3 + m + n + (m + m) = 3 + 3 * m + n := by omega
  let c : GapConstraint := if h : 1 < m then I.gc[0]'(by have := I.hgc_len; omega) else ⟨0, 0⟩
  have hconst : IsConstantGC c I.gc := by
    intro g hg
    by_cases hm1 : 1 < m
    · have h0 : 0 < I.gc.length := by have := I.hgc_len; omega
      have h1 := hconst0 g hg
      have h2 := hconst0 (I.gc[0]'h0) (List.getElem_mem h0)
      simp only [c, hm1, ↓reduceDIte]; rw [h1, h2]
    · have h0 : I.gc.length = 0 := by have := I.hgc_len; omega
      have : I.gc = [] := List.eq_nil_of_length_eq_zero h0
      simp [this] at hg
  have hcValid : c.Valid n := by
    by_cases hm1 : 1 < m
    · simp only [c, hm1, ↓reduceDIte]; exact I.hgc_valid _ (List.getElem_mem _)
    · simp only [c, hm1, ↓reduceDIte]; exact ⟨le_rfl, Nat.zero_le _⟩
  have hsetup : ∃ s1, ExecWithin w lcs1CSetup (.init I.encode) s1 21 ∧
      s1.mem = (Data.init I.encode : Data 30).mem ∧
      DeqConstEnv s1 ∧ s1.regs dqM = m ∧ s1.regs dqN = n ∧
      s1.regs dqVBase = 3 ∧ s1.regs dqWBase = 3 + m ∧
      s1.regs dqBase = 3 + 3 * m + n ∧ s1.regs dqAns = 0 ∧ s1.regs dqI = 0 ∧
      s1.regs dqL1 = c.lower + 1 ∧ s1.regs dqU1 = c.upper + 1 ∧
      s1.regs dqL2 = c.lower + 1 ∧ s1.regs dqU2 = c.upper + 1 := by
    by_cases hm1 : 1 < m
    · have hcM : (Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; exact hm1
      have h0 : 0 < I.gc.length := by have := I.hgc_len; omega
      have hc_eq : c = I.gc[0]'h0 := by simp [c, hm1]
      have hmlo : s0.mem (3 + m + n) = c.lower := by
        change (Data.init I.encode : Data 30).mem (3 + I.v.length + I.w.length) = c.lower
        rw [hc_eq]
        simpa only [Nat.mul_zero, Nat.add_zero] using I.init_mem_gc_lower (reg := 30) (r := 0) h0
      have hmhi : s0.mem (3 + m + n + 1) = c.upper := by
        change (Data.init I.encode : Data 30).mem (3 + I.v.length + I.w.length + 1) = c.upper
        rw [hc_eq]
        simpa only [Nat.mul_zero, Nat.add_zero] using I.init_mem_gc_upper (reg := 30) (r := 0) h0
      have hlu := hcValid.1; have hun := hcValid.2
      have hs0S0 : s0.regs dqS0 = 3 + m + n := rfl
      have hs0One : s0.regs dqOne = 1 := rfl
      have hbr : ExecWithin w (ram[
          dqL1 ← *dqS0; dqL1 ← dqL1 + dqOne; dqL2 ← dqL1;
          dqS0 ← dqS0 + dqOne; dqU1 ← *dqS0; dqU1 ← dqU1 + dqOne; dqU2 ← dqU1 ]) s0
          (((((((s0.set dqL1 c.lower).set dqL1 (c.lower + 1)).set dqL2 (c.lower + 1)).set
            dqS0 (3 + m + n + 1)).set dqU1 c.upper).set dqU1 (c.upper + 1)).set
            dqU2 (c.upper + 1)) 7 := by
        wram_exec [hs0S0, hs0One, hmlo, hmhi]
      exact ⟨_, (hpre.seq (ExecWithin.branch_pos hcM hbr)).mono (by omega), rfl,
        ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hbase_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hcM : ¬(Cond.lt dqOne dqM).Holds s0 := by rw [Cond.holds_lt]; exact hm1
      have hbr : ExecWithin (B := .standard) w
          (ram[ dqL1 ← #1; dqU1 ← #1; dqL2 ← #1; dqU2 ← #1 ]) s0
          ((((s0.set dqL1 1).set dqU1 1).set dqL2 1).set dqU2 1) 4 := by wram_exec
      have hc0 : c = ⟨0, 0⟩ := by simp [c, hm1]
      exact ⟨_, (hpre.seq (ExecWithin.branch_neg hcM hbr)).mono (by omega), rfl,
        ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hbase_eq, rfl, rfl,
        by rw [hc0]; rfl, by rw [hc0]; rfl, by rw [hc0]; rfl, by rw [hc0]; rfl⟩
  obtain ⟨s1, hs1, hs1mem, hs1C, hs1M, hs1N, hs1V, hs1W, hs1B, hs1Ans, hs1I,
    hs1L1, hs1U1, hs1L2, hs1U2⟩ := hsetup
  by_cases hm0 : m = 0
  · have hc0 : ¬(Cond.lt dqI dqM).Holds s1 := by rw [Cond.holds_lt, hs1I, hs1M, hm0]; omega
    obtain ⟨s2, hloop, hs2eq, _⟩ := ExecWithin.loop_potential (w := w)
      (cond := .lt dqI dqM)
      (body := .seq (ram[ dqJ ← #0; dqRHead ← #0; dqRTail ← #0 ])
        (.seq (.loop (.lt dqJ dqN) (maxDeq2DCellCode lcs1CPsiCode)) (ram[ dqI ← dqI + dqOne ])))
      (fun s ↦ s = s1) (fun _ ↦ 0) (fun s hs hc ↦ (hc0 (hs ▸ hc)).elim) rfl
    have hlcs0 : lcsMCLength I.v I.w I.gc = 0 := by
      have := lcsMCLength_le_left I.v I.w I.gc; omega
    exact ⟨s2, (hs1.seq hloop).mono (by omega), by rw [hs2eq, hs1Ans, hlcs0]⟩
  · have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by have := I.hmn; omega
    have hFit2D : Fits w ((3 + 3 * m + n) + deq2DSize m n + m + 8) := by
      have h2n : 2 * n ≤ 2 * m * n := by nlinarith
      exact hFitBig.of_le (by simp only [deq2DSize_eq]; nlinarith)
    have hZero : ∀ k < deq2DSize m n, s1.mem ((3 + 3 * m + n) + k) = 0 := fun k _ ↦ by
      rw [hs1mem]
      exact Data.init_mem_of_length_lt (by rw [I.length_encode]; omega)
    let Ψ : ℕ → ℕ → Bool := fun i j ↦
      if hi : i < I.v.length then
        if hj : j < I.w.length then decide (I.v[i] = I.w[j]) else false
      else false
    have hPsi : ∀ (i j : ℕ) (s : Data 30), i < m → j < n →
        DeqConstEnv s → s.regs dqI = i → s.regs dqJ = j →
        (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqI → r ≠ dqJ → r ≠ dqAns → r ≠ dqRHead → r ≠ dqRTail →
          r ≠ dqExtra0 → s.regs r = s1.regs r) →
        Modifies (Block.mk (3 + 3 * m + n) (deq2DSize m n)).footprint s1.mem s.mem →
        ∃ y, ExecWithin w lcs1CPsiCode s y 7 ∧
          y.mem = s.mem ∧ y.regs dqRes = (if Ψ i j then 1 else 0) ∧
          DeqConstEnv y ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = s.regs r) := by
      intro i j s hi hj hsC hsI hsJ hsFix hsMod
      have hsv : s.regs dqVBase = 3 := (hsFix _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hs1V
      have hsw : s.regs dqWBase = 3 + m := (hsFix _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hs1W
      have hmv : s.mem (3 + i) = I.v[i] := by
        rw [hsMod _ (by simp only [Block.mem_footprint, Block.Owns]; omega), hs1mem]
        exact I.init_mem_v hi
      have hmw : s.mem (3 + m + j) = I.w[j] := by
        rw [hsMod _ (by simp only [Block.mem_footprint, Block.Owns]; omega), hs1mem]
        exact I.init_mem_w hj
      have hfv : Fits w I.v[i] := hw.2.1 _ (List.getElem_mem hi)
      have hfw : Fits w I.w[j] := hw.2.2 _ (List.getElem_mem hj)
      have hld : ExecWithin w (ram[
          dqS0 ← dqVBase + dqI; dqS0 ← *dqS0; dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) s
          ((((s.set dqS0 (3 + i)).set dqS0 I.v[i]).set dqS1 (3 + m + j)).set dqS1 I.w[j]) 4 := by
        wram_exec [hsv, hsI, hmv, hsw, hsJ, hmw]
      let sa := (((s.set dqS0 (3 + i)).set dqS0 I.v[i]).set dqS1 (3 + m + j)).set dqS1 I.w[j]
      have hi' : i < I.v.length := hi
      have hj' : j < I.w.length := hj
      by_cases heq : I.v[i] = I.w[j]
      · have hceq : (Cond.eq dqS0 dqS1).Holds sa := by rw [Cond.holds_eq]; exact heq
        have hst : ExecWithin (B := .standard) w (ram[ dqRes ← #1 ]) sa (sa.set dqRes 1) 1 := by
          wram_exec
        refine ⟨sa.set dqRes 1, (hld.seq (ExecWithin.branch_pos hceq hst)).mono (by omega), rfl,
          by change 1 = _; simp [Ψ, hi', hj', heq], ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
          fun r hr ↦ by
            have h1 : r ≠ dqRes := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
            have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            have h3 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
            simp [sa, Data.set, h1, h2, h3]⟩
      · have hceq : ¬(Cond.eq dqS0 dqS1).Holds sa := by rw [Cond.holds_eq]; exact heq
        have hst : ExecWithin (B := .standard) w (ram[ dqRes ← #0 ]) sa (sa.set dqRes 0) 1 := by
          wram_exec
        refine ⟨sa.set dqRes 0, (hld.seq (ExecWithin.branch_neg hceq hst)).mono (by omega), rfl,
          by change 0 = _; simp [Ψ, hi', hj', heq], ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
          fun r hr ↦ by
            have h1 : r ≠ dqRes := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
            have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            have h3 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
            simp [sa, Data.set, h1, h2, h3]⟩
    obtain ⟨y, hy, _, hyAns, _⟩ := exec_maxDeq2D (x := s1) (Ψ := Ψ) (psiCode := lcs1CPsiCode)
      (T_ψ := 7) (by omega) (by have := hcValid.1; omega) (by omega) (by have := hcValid.1; omega)
      hs1C hs1B hs1M hs1N hs1L1 hs1U1 hs1L2 hs1U2 hs1I hs1Ans hZero hFit2D hPsi
    have hEqPref : ∀ t ≤ m * n,
        matMaxPrefix (maxDeqDP Ψ (c.lower + 1) (c.upper + 1)
          (c.lower + 1) (c.upper + 1)) n t = incMaxPrefix I t := by
      intro t ht
      induction t with
      | zero => rw [matMaxPrefix_zero, incMaxPrefix_zero]
      | succ t ih =>
        have hi_t : t / n < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hj_t : t % n < n := Nat.mod_lt t (by omega)
        have ht_eq : (t / n) * n + (t % n) = t := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod t n
        rw [← ht_eq, matMaxPrefix_succ _ hj_t, incMaxPrefix_succ I hj_t, ht_eq,
          ih (by omega), maxDeqDP_eq_incDP I hconst hcValid (t / n) hi_t (t % n) hj_t]
    have hEqMax : matMaxPrefix (maxDeqDP Ψ (c.lower + 1) (c.upper + 1)
        (c.lower + 1) (c.upper + 1)) n (m * n) = lcsMCLength I.v I.w I.gc :=
      (hEqPref (m * n) le_rfl).trans (incMaxPrefix_full_eq_lcsMCLength I)
    have htime : 21 + (m * (n * (7 + 206) + 8) + 2) ≤ 224 * m * n + 8 * m + 29 := by
      have h1 : m * (n * (7 + 206) + 8) = 213 * (m * n) + 8 * m := by ring
      have h2 : 224 * m * n = 224 * (m * n) := by ring
      omega
    refine ⟨y, (hs1.seq hy).mono htime, by rw [hyAns, hEqMax]⟩

/-- **Theorem 2 (`main.tex:393-395`)**: `LCS-1C` is uniformly computable on a standard-basis
Word-RAM in `O(|v| * |w| + |v| + 1)` instructions. -/
public theorem uniformComputableInTime_lcs1C :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance // ∃ c, IsConstantGC c I.gc } ↦ lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 224 * I.1.v.length * I.1.w.length + 8 * I.1.v.length + 30)
      (fun I w ↦ I.1.FitsWidth w) :=
  ⟨30, lcs1CProgram, computesInTime_lcs1CProgram, fun I ↦ LCSMCInstance.inputAdmissible I.1⟩

/-- Exact `O(N)` specialization of **Theorem 2 (`main.tex:393-395`)** for non-empty strings
(`N = |v| * |w| ≥ 1`): at most `262 * N` standard-basis Word-RAM instructions. -/
public theorem uniformComputableInTime_lcs1C_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance //
          (∃ c, IsConstantGC c I.gc) ∧ 1 ≤ I.v.length ∧ 1 ≤ I.w.length } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 262 * (I.1.v.length * I.1.w.length))
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨30, lcs1CProgram, ?_, fun I ↦ LCSMCInstance.inputAdmissible I.1⟩
  intro ⟨I, hconst, hm, hn⟩ w hw hfit
  obtain ⟨t, ht, htle⟩ := computesInTime_lcs1CProgram ⟨I, hconst⟩ w hw hfit
  refine ⟨t, ht, htle.trans ?_⟩
  have h1 : I.v.length ≤ I.v.length * I.w.length := Nat.le_mul_of_pos_right _ hn
  have h2 : 1 ≤ I.v.length * I.w.length := Nat.mul_pos hm hn
  nlinarith

/-- Non-vacuity witness for Lemma 4 / Theorem 2 on a concrete non-degenerate `LCS-1C` instance
with constant gap constraint `(1, 2)`, `|v| = 5`, `|w| = 6`, and `lcsMCLength = 3`. -/
public theorem lcs1C_nonvacuity_witness :
    ∃ (I : LCSMCInstance) (c : GapConstraint),
      IsConstantGC c I.gc ∧ I.v.length = 5 ∧ I.w.length = 6 ∧ lcsMCLength I.v I.w I.gc = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcs1CProgram (.init I.encode) 3 t ∧
          t ≤ 262 * (I.v.length * I.w.length) := by
  let c : GapConstraint := ⟨1, 2⟩
  let I : LCSMCInstance := {
    v := [1, 8, 2, 8, 3]
    w := [1, 9, 2, 9, 9, 3]
    gc := [c, c, c, c]
    hmn := by decide
    hgc_len := rfl
    hgc_valid := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  }
  have hconst : IsConstantGC c I.gc := by
    intro g hg
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rfl
  have hle3 : lcsMCLength I.v I.w I.gc ≤ 3 := by
    have hG := isGreatest_lcsMCLength I.v I.w I.gc
    by_contra hgt
    have h4 : HasCommonGCSubseqOfLen I.v I.w I.gc 4 :=
      hasCommonGCSubseqOfLen_mono (by omega) hG.1
    obtain ⟨s, hs, ⟨ev, _, hsatv⟩, _⟩ := h4
    have hg0 : 1 ≤ gapLen ev 0 (by omega) := (hsatv.2 0 (by omega) (by simp [I])).1
    have hg1 : 1 ≤ gapLen ev 1 (by omega) := (hsatv.2 1 (by omega) (by simp [I])).1
    have hg2 : 1 ≤ gapLen ev 2 (by omega) := (hsatv.2 2 (by omega) (by simp [I])).1
    have he0 := gapLen_add_eq ev 0 (by omega)
    have he1 := gapLen_add_eq ev 1 (by omega)
    have he2 := gapLen_add_eq ev 2 (by omega)
    have h01 : (ev ⟨0 + 1, by omega⟩).1 = (ev ⟨1, by omega⟩).1 := rfl
    have h12 : (ev ⟨1 + 1, by omega⟩).1 = (ev ⟨2, by omega⟩).1 := rfl
    have h23 : (ev ⟨2 + 1, by omega⟩).1 = (ev ⟨3, by omega⟩).1 := rfl
    have hlt3 := (ev ⟨3, by omega⟩).2
    simp only [I, List.length_cons, List.length_nil] at hlt3
    omega
  have hge3 : 3 ≤ lcsMCLength I.v I.w I.gc := by
    have h3 : HasCommonGCSubseqOfLen I.v I.w I.gc 3 := by
      let fv : Fin 3 → ℕ := ![0, 2, 4]
      let fw : Fin 3 → ℕ := ![0, 2, 5]
      let ev : Fin 3 ↪o Fin 5 :=
        ⟨⟨fun r ↦ ⟨fv r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fv] at h ⊢⟩,
          fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
      let ew : Fin 3 ↪o Fin 6 :=
        ⟨⟨fun r ↦ ⟨fw r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fw] at h ⊢⟩,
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
        · change 1 ≤ 4 - 2 - 1 ∧ 4 - 2 - 1 ≤ 2; omega
      · apply List.ext_getElem
        · simp
        · intro r hr1 _
          rw [getElem_subseqOf]
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr1; omega) with rfl | rfl | rfl <;> rfl
      · refine ⟨by decide, fun r hr _ ↦ ?_⟩
        rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
        · change 1 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 2; omega
        · change 1 ≤ 5 - 2 - 1 ∧ 5 - 2 - 1 ≤ 2; omega
    exact (isGreatest_lcsMCLength I.v I.w I.gc).2 h3
  have hlcs : lcsMCLength I.v I.w I.gc = 3 := by omega
  obtain ⟨w, hw, hif⟩ := LCSMCInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcs1CProgram ⟨I, ⟨c, hconst⟩⟩ w hw hif
  refine ⟨I, c, hconst, rfl, rfl, hlcs, w, hw, t, hlcs ▸ ht, htle.trans ?_⟩
  simp only [I, List.length_cons, List.length_nil]
  decide

end Papers.arxiv_2304_05270
