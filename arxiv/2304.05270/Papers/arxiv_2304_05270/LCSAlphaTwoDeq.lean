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
public import Papers.arxiv_2304_05270.LCSAlphaTwoDeqStep
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Multi-Deque `O(N * σ²)` Word-RAM Engine for Two-Sided `LCS-Σ`

Implements the Lemma 4 (`lem:maxdeq`) `O(N * σ²)` branch of Section 3.3 (`sec:alphc`,
`main.tex:493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`) for
two-sided alphabet-dependent gap constraints (`LCS-Σ`), composing the per-pair 2D max-deque step
kernels from `LCSAlphaTwoDeqStep` with an `O(σ)` cell write-back subroutine into the full
`O(N * σ²)` DP engine `alphaTwoDeqMainCode`.

## Main definitions

* `alphaTwoDeqMainCode`: 30-register standard-basis Word-RAM DP engine for `LCS-Σ` running in
  amortized `O(N * σ²)` time.

## Main results

* `exec_alphaTwoDeq`: exact correctness and amortized `O(N * σ²)` time certificate computing
  `matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (m * n)` in `dqAns`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Cell Write-Back and Main Engine Code -/

/-- Cell write-back for `LCS-Σ`: if `v[i] = w[j]`, update `dqAns ← max dqAns cand` and write
`cand` to cell `(i, j)` of the `σ` pair blocks `v[i] * σ + a` (`a < σ`); otherwise no-op. -/
private def alphaTwoDeqWriteCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← dqVBase + dqI; dqIdxBase ← *dqS0;
      dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ])
    (.branch (.eq dqIdxBase dqS1)
      (.seq (ram[ dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ])
        (.seq (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS0 ← dqZero ]))
          (.seq (ram[ dqKey ← dqI * dqN; dqKey ← dqKey + dqJ ])
            (.seq (ram[
                dqS0 ← #11; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0; dqS1 ← dqIdxBase * dqS1 ])
              (.seq (ram[
                  dqS0 ← #7; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0; dqBase ← dqBase + dqS1 ])
                (.seq (ram[
                    dqHead ← dqExtra0 + dqTwo; dqHead ← *dqHead;
                    dqTail ← *dqExtra0; dqExtra1 ← #0 ])
                  (.loop (.lt dqExtra1 dqTail)
                    (ram[
                      dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
                      dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]))))))))
      (ram[ dqS0 ← dqZero ]))

/-- Per-cell initialization before the `σ²`-pair loop: set `cand := 1`, `curP := 0`, `curA := 0`,
`dqBase := deqsBase`, `dqFlag := σ²`, `dqExtra1 := 0`. -/
private def alphaTwoDeqCellInitCode : Code .standard 30 :=
  .seq (ram[
      dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; *dqS0 ← dqOne;
      dqS0 ← dqS0 + dqOne; *dqS0 ← dqZero ])
    (.seq (ram[
        dqS0 ← dqS0 + dqOne; *dqS0 ← dqZero;
        dqS0 ← #7; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0 ])
      (ram[ dqS0 ← dqExtra0 + dqOne; dqFlag ← *dqS0; dqExtra1 ← #0 ]))

/-- Full `O(N * σ²)` multi-deque DP engine for two-sided `LCS-Σ`. -/
public def alphaTwoDeqMainCode : Code .standard 30 :=
  .seq (ram[ dqI ← #0; dqAns ← #0 ])
    (.loop (.lt dqI dqM)
      (.seq alphaTwoDeqResetCode
        (.seq (ram[ dqJ ← #0 ])
          (.seq (.loop (.lt dqJ dqN)
              (.seq alphaTwoDeqCellInitCode
                (.seq (.loop (.lt dqExtra1 dqFlag) alphaTwoDeqStepCode)
                  (.seq alphaTwoDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))))
            (ram[ dqI ← dqI + dqOne ])))))

/-! ## Helper Lemmas and Execution Certificates -/

/-- Exact equivalence between the `σ²`-pair loop candidate accumulation and `alphaDP`. -/
private theorem candAcc_eq_alphaDP {v w : List ℕ} {σ i j : ℕ} {leftFn rightFn : ℕ → GapConstraint}
    (hi : i < v.length) (hj : j < w.length) (hσ : 1 ≤ σ) (hva : v[i]'hi < σ)
    (hmatch : v[i]'hi = w[j]'hj) :
    max 1 ((Finset.range (σ * σ)).sup fun r ↦
      if r % σ = v[i]'hi then
        if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
            min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
          1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
            (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
            (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
            (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
            (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
        else 0
      else 0) =
    alphaDP v w σ leftFn rightFn (v[i]'hi) i j := by
  rw [alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hmatch, rfl⟩]
  set a := v[i]'hi
  apply le_antisymm
  · refine max_le (Nat.le_add_right 1 _) (Finset.sup_le fun r hr ↦ ?_)
    rw [Finset.mem_range] at hr
    by_cases hmod : r % σ = a
    · rw [ite_eq_left hmod, hmod]
      split_ifs with hle
      · refine Nat.add_le_add_left ?_ 1
        have hp : r / σ < σ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hmem := Finset.le_sup (f := fun p ↦
          if max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper then
            rectWindowMax (alphaDP v w σ leftFn rightFn p)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1) i j
          else 0) (Finset.mem_range.mpr hp)
        rw [ite_eq_left hle] at hmem
        exact hmem
      · omega
    · rw [ite_eq_right hmod]; omega
  · by_cases hex : ∃ p < σ, max (leftFn p).lower (rightFn a).lower ≤
        min (leftFn p).upper (rightFn a).upper
    · obtain ⟨p0, hp0, hle0⟩ := hex
      have hsup : 1 + (Finset.range σ).sup (fun p ↦
          if max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper then
            rectWindowMax (alphaDP v w σ leftFn rightFn p)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1) i j
          else 0) ≤
        (Finset.range (σ * σ)).sup fun r ↦
          if r % σ = a then
            if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
                min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
              1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
                (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
                (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
            else 0
          else 0 := by
        have hS_le : (Finset.range σ).sup (fun p ↦
            if max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper then
              rectWindowMax (alphaDP v w σ leftFn rightFn p)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1) i j
            else 0) + 1 ≤
          (Finset.range (σ * σ)).sup fun r ↦
            if r % σ = a then
              if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
                  min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
                1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
                  (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                  (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
                  (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                  (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
              else 0
            else 0 := by
          have h0 : ∀ p ∈ Finset.range σ, (if max (leftFn p).lower (rightFn a).lower ≤
                min (leftFn p).upper (rightFn a).upper then
              rectWindowMax (alphaDP v w σ leftFn rightFn p)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1) i j
            else 0) + 1 ≤
            (Finset.range (σ * σ)).sup fun r ↦
              if r % σ = a then
                if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
                    min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
                  1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
                    (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                    (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
                    (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                    (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
                else 0
              else 0 := by
            intro p hp
            rw [Finset.mem_range] at hp
            split_ifs with hle
            · have hr_lt : p * σ + a < σ * σ := by
                have h1 : (p + 1) * σ ≤ σ * σ := Nat.mul_le_mul_right σ hp
                rw [Nat.succ_mul] at h1; omega
              have hdiv : (p * σ + a) / σ = p := by
                rw [Nat.mul_comm, Nat.mul_add_div hσ, Nat.div_eq_of_lt hva, Nat.add_zero]
              have hmod : (p * σ + a) % σ = a := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hva]
              have hmem := Finset.le_sup (f := fun r ↦
                if r % σ = a then
                  if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
                      min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
                    1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
                      (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                      (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
                      (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                      (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
                  else 0
                else 0) (Finset.mem_range.mpr hr_lt)
              rw [hmod, hdiv, ite_eq_left rfl, ite_eq_left hle] at hmem
              omega
            · have hr0_lt : p0 * σ + a < σ * σ := by
                have h1 : (p0 + 1) * σ ≤ σ * σ := Nat.mul_le_mul_right σ hp0
                rw [Nat.succ_mul] at h1; omega
              have hdiv0 : (p0 * σ + a) / σ = p0 := by
                rw [Nat.mul_comm, Nat.mul_add_div hσ, Nat.div_eq_of_lt hva, Nat.add_zero]
              have hmod0 : (p0 * σ + a) % σ = a := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hva]
              have hmem := Finset.le_sup (f := fun r ↦
                if r % σ = a then
                  if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
                      min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
                    1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
                      (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                      (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
                      (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
                      (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
                  else 0
                else 0) (Finset.mem_range.mpr hr0_lt)
              rw [hmod0, hdiv0, ite_eq_left rfl, ite_eq_left hle0] at hmem
              omega
          have hne : (Finset.range σ).Nonempty := ⟨p0, Finset.mem_range.mpr hp0⟩
          obtain ⟨pm, hpm, hpm_eq⟩ := Finset.exists_mem_eq_sup (Finset.range σ) hne (fun p ↦
            if max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper then
              rectWindowMax (alphaDP v w σ leftFn rightFn p)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1)
                (max (leftFn p).lower (rightFn a).lower + 1)
                (min (leftFn p).upper (rightFn a).upper + 1) i j
            else 0)
          rw [hpm_eq]; exact h0 pm hpm
        omega
      exact le_trans hsup (le_max_right _ _)
    · have h0 : (Finset.range σ).sup (fun p ↦
          if max (leftFn p).lower (rightFn a).lower ≤ min (leftFn p).upper (rightFn a).upper then
            rectWindowMax (alphaDP v w σ leftFn rightFn p)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1)
              (max (leftFn p).lower (rightFn a).lower + 1)
              (min (leftFn p).upper (rightFn a).upper + 1) i j
          else 0) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun p hp ↦ ?_
        rw [Finset.mem_range] at hp
        rw [ite_eq_right (fun h ↦ hex ⟨p, hp, h⟩)]
      rw [h0, Nat.add_zero]
      exact le_max_left 1 _

/-- Execution certificate for `alphaTwoDeqCellInitCode` (`13` instructions). -/
private theorem exec_alphaTwoDeqCellInit {hdrBase m n σ width : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hT : x.regs dqExtra0 = hdrBase)
    (hH1 : x.mem (hdrBase + 1) = σ * σ)
    (hH7 : x.mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ))
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8)) :
    ∃ y, ExecWithin width alphaTwoDeqCellInitCode x y 13 ∧
      y.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ 0 ∧
      y.regs dqFlag = σ * σ ∧ y.regs dqExtra1 = 0 ∧
      y.mem (hdrBase + 8) = 1 ∧ y.mem (hdrBase + 9) = 0 ∧ y.mem (hdrBase + 10) = 0 ∧
      (∀ addr, addr ≠ hdrBase + 8 → addr ≠ hdrBase + 9 → addr ≠ hdrBase + 10 →
        y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  have hFhdr : Fits width (hdrBase + 12 + 2 * (σ * σ)) := hFit.of_le (by
    simp only [alphaTwoDeqTotalSize_eq]; omega)
  have h1 : ExecWithin (B := .standard) width (ram[
      dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; *dqS0 ← dqOne;
      dqS0 ← dqS0 + dqOne; *dqS0 ← dqZero ]) x
      (((((x.set dqS0 8).set dqS0 (hdrBase + 8)).write (hdrBase + 8) 1).set
        dqS0 (hdrBase + 9)).write (hdrBase + 9) 0) 5 := by
    wram_exec [hT, hC.hone, hC.hzero]
  let s1 := ((((x.set dqS0 8).set dqS0 (hdrBase + 8)).write (hdrBase + 8) 1).set
    dqS0 (hdrBase + 9)).write (hdrBase + 9) 0
  have hs1_7 : s1.mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ) := by
    change Function.update (Function.update x.mem (hdrBase + 8) 1) (hdrBase + 9) 0 (hdrBase + 7) = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hH7
  have hF10 : Fits width (hdrBase + 10) :=
    hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; omega)
  have hF7 : Fits width (hdrBase + 7) := hFit.of_le (by simp only [alphaTwoDeqTotalSize_eq]; omega)
  have h2 : ExecWithin (B := .standard) width (ram[
      dqS0 ← dqS0 + dqOne; *dqS0 ← dqZero;
      dqS0 ← #7; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0 ]) s1
      (((((s1.set dqS0 (hdrBase + 10)).write (hdrBase + 10) 0).set dqS0 7).set
        dqS0 (hdrBase + 7)).set dqBase (hdrBase + 12 + 2 * (σ * σ))) 5 := by
    have h91 : hdrBase + 9 + 1 = hdrBase + 10 := by omega
    wram_exec [show s1.regs dqS0 = hdrBase + 9 from by simp [s1, Data.set, Data.write],
      show s1.regs dqOne = 1 from by exact hC.hone,
      h91, hs1_7,
      show s1.regs dqZero = 0 from by exact hC.hzero,
      show s1.regs dqExtra0 = hdrBase from by exact hT,
      show (s1.write (hdrBase + 10) 0).mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ) from by
        change Function.update s1.mem (hdrBase + 10) 0 (hdrBase + 7) = _
        rw [Function.update_of_ne (by omega)]; exact hs1_7]
  let s2 := ((((s1.set dqS0 (hdrBase + 10)).write (hdrBase + 10) 0).set dqS0 7).set
    dqS0 (hdrBase + 7)).set dqBase (hdrBase + 12 + 2 * (σ * σ))
  have hs2_1 : s2.mem (hdrBase + 1) = σ * σ := by
    change Function.update (Function.update (Function.update x.mem (hdrBase + 8) 1)
      (hdrBase + 9) 0) (hdrBase + 10) 0 (hdrBase + 1) = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact hH1
  have h3 : ExecWithin (B := .standard) width (ram[
      dqS0 ← dqExtra0 + dqOne; dqFlag ← *dqS0; dqExtra1 ← #0 ]) s2
      (((s2.set dqS0 (hdrBase + 1)).set dqFlag (σ * σ)).set dqExtra1 0) 3 := by
    wram_exec [show s2.regs dqExtra0 = hdrBase from by exact hT,
      show s2.regs dqOne = 1 from by exact hC.hone, hs2_1]
  refine ⟨_, (h1.seq (h2.seq h3)).mono (by omega),
    by change hdrBase + 12 + 2 * (σ * σ) = _; simp only [alphaTwoDeqBlkBase_eq]; omega,
    rfl, rfl,
    by change Function.update (Function.update (Function.update x.mem (hdrBase + 8) 1)
        (hdrBase + 9) 0) (hdrBase + 10) 0 (hdrBase + 8) = 1
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_self],
    by change Function.update (Function.update (Function.update x.mem (hdrBase + 8) 1)
        (hdrBase + 9) 0) (hdrBase + 10) 0 (hdrBase + 9) = 0
       rw [Function.update_of_ne (by omega), Function.update_self],
    by change Function.update (Function.update (Function.update x.mem (hdrBase + 8) 1)
        (hdrBase + 9) 0) (hdrBase + 10) 0 (hdrBase + 10) = 0
       rw [Function.update_self],
    fun addr h8 h9 h10 ↦ by
      change Function.update (Function.update (Function.update x.mem (hdrBase + 8) 1)
        (hdrBase + 9) 0) (hdrBase + 10) 0 addr = x.mem addr
      rw [Function.update_of_ne h10, Function.update_of_ne h9, Function.update_of_ne h8],
    ⟨by exact hC.hzero,
     by exact hC.hone,
     by exact hC.htwo⟩,
    fun r hr hB hE ↦ by
      have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      have hf : r ≠ dqFlag := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s2, s1, Data.set, Data.write, h0, hf, hB, hE]⟩

/-- Execution certificate for `alphaTwoDeqWriteCode` (`≤ 6 * σ + 30` instructions). -/
private theorem exec_alphaTwoDeqWrite
    {vBase wBase leftBase rightBase hdrBase σ i j width : ℕ} {v w : List ℕ}
    {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hi : i < v.length) (hj : j < w.length) (hσ : 1 ≤ σ)
    (hva : ∀ c ∈ v, c < σ)
    (hC : DeqConstEnv x) (hN : x.regs dqN = w.length)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j)
    (hVB : x.regs dqVBase = vBase) (hWB : x.regs dqWBase = wBase)
    (hAns : x.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length
      (i * w.length + j))
    (hT : x.regs dqExtra0 = hdrBase)
    (hRO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn x.mem)
    (hMat : AlphaTwoMatState hdrBase v w σ leftFn rightFn i j x.mem)
    (hCand : v[i]'hi = w[j]'hj →
      x.mem (hdrBase + 8) = alphaDP v w σ leftFn rightFn (v[i]'hi) i j)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize v.length w.length σ + 8)) :
    let m := v.length
    let n := w.length
    ∃ y, ExecWithin width alphaTwoDeqWriteCode x y (6 * σ + 30) ∧
      y.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
      AlphaTwoMatState hdrBase v w σ leftFn rightFn i (j + 1) y.mem ∧
      (∀ addr, (∀ a < σ, addr ≠ alphaTwoDeqBlkBase hdrBase m n σ (v[i]'hi * σ + a) + i * n + j) →
        y.mem addr = x.mem addr) ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 → y.regs r = x.regs r) := by
  intro m n
  have hi' : i < m := hi
  have hj' : j < n := hj
  change Fits width (hdrBase + alphaTwoDeqTotalSize m n σ + 8) at hFit
  change x.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) at hAns
  have hmn1 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hsig_le : σ ≤ σ * σ := Nat.le_mul_self σ
  have hD1 : deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hσ hσ)
  have hF_v : Fits width (vBase + i) := hFit.of_le (by
    have := hRO.hdv; simp only [alphaTwoDeqTotalSize_eq]; omega)
  have hF_w : Fits width (wBase + j) := hFit.of_le (by
    have := hRO.hdw; simp only [alphaTwoDeqTotalSize_eq]; omega)
  have hF_hdr : Fits width (hdrBase + 12 + 2 * (σ * σ)) := hFit.of_le (by
    simp only [alphaTwoDeqTotalSize_eq]; omega)
  have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
  have hF_ij : Fits width (i * n + j) := hFit.of_le (by
    have := matIdx_lt hi' hj'; simp only [alphaTwoDeqTotalSize_eq, deq2DSize_eq] at *; omega)
  have hp1 : ∃ s0, ExecWithin (B := .standard) width (ram[
        dqS0 ← dqVBase + dqI; dqIdxBase ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x s0 4 ∧
      s0.mem = x.mem ∧ s0.regs dqIdxBase = v[i]'hi ∧ s0.regs dqS1 = w[j]'hj ∧
      (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqIdxBase → r ≠ dqS1 → s0.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        dqS0 ← dqVBase + dqI; dqIdxBase ← *dqS0;
        dqS1 ← dqWBase + dqJ; dqS1 ← *dqS1 ]) x
        ((((x.set dqS0 (vBase + i)).set dqIdxBase (v[i]'hi)).set dqS1 (wBase + j)).set
          dqS1 (w[j]'hj)) 4 := by wram_exec [hVB, hI, hRO.hv i hi, hWB, hJ, hRO.hw j hj]
    exact ⟨_, hst, rfl, rfl, rfl,
      fun r h0 hIB h1 ↦ by simp [Data.set, h0, hIB, h1]⟩
  obtain ⟨s0, hs0, hs0mem, hs0Sym, hs0W, hs0Keep⟩ := hp1
  by_cases hmatch : v[i]'hi = w[j]'hj
  · have hceq : (Cond.eq dqIdxBase dqS1).Holds s0 := by
      rw [Cond.holds_eq, hs0Sym, hs0W]; exact hmatch
    set sym := v[i]'hi
    have hsym_lt : sym < σ := hva _ (List.getElem_mem hi)
    have hcell_eq : alphaCellBest v w σ leftFn rightFn i j =
        alphaDP v w σ leftFn rightFn sym i j := by
      simp only [alphaCellBest_eq]; rw [dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch]
    have hval_eq : x.mem (hdrBase + 8) = alphaDP v w σ leftFn rightFn sym i j := hCand hmatch
    have hs1_ex : ∃ s1, ExecWithin (B := .standard) width
          (ram[ dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ]) s0 s1 3 ∧
        s1.mem = x.mem ∧ s1.regs dqVal = alphaDP v w σ leftFn rightFn sym i j ∧
        s1.regs dqIdxBase = sym ∧
        (∀ r : Fin 30, r ≠ dqS0 → r ≠ dqIdxBase → r ≠ dqS1 → r ≠ dqVal → s1.regs r = x.regs r) := by
      have hst : ExecWithin (B := .standard) width
          (ram[ dqS0 ← #8; dqS0 ← dqExtra0 + dqS0; dqVal ← *dqS0 ]) s0
          (((s0.set dqS0 8).set dqS0 (hdrBase + 8)).set
            dqVal (alphaDP v w σ leftFn rightFn sym i j)) 3 := by
        wram_exec [(hs0Keep dqExtra0 (by decide) (by decide) (by decide)).trans hT,
          hs0mem.symm ▸ hval_eq]
      exact ⟨_, hst, hs0mem, rfl, by exact hs0Sym,
        fun r h0 hIB h1 hV ↦ by
          simp only [Data.set, Function.update_of_ne hV, Function.update_of_ne h0]
          exact hs0Keep r h0 hIB h1⟩
    obtain ⟨s1, hs1, hs1mem, hs1Val, hs1Sym, hs1Keep⟩ := hs1_ex
    have hs1Ans : s1.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) :=
      (hs1Keep dqAns (by decide) (by decide) (by decide) (by decide)).trans hAns
    have hbrA : ∃ s2, ExecWithin (B := .standard) width
          (.branch (.lt dqAns dqVal) (ram[ dqAns ← dqVal ]) (ram[ dqS0 ← dqZero ])) s1 s2 3 ∧
        s2.mem = x.mem ∧ s2.regs dqVal = alphaDP v w σ leftFn rightFn sym i j ∧
        s2.regs dqIdxBase = sym ∧
        s2.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
        DeqConstEnv s2 ∧
        (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqAns → s2.regs r = x.regs r) := by
      by_cases hlt : matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) <
          alphaDP v w σ leftFn rightFn sym i j
      · have hc : (Cond.lt dqAns dqVal).Holds s1 := by rw [Cond.holds_lt, hs1Ans, hs1Val]; exact hlt
        have hmv : ExecWithin (B := .standard) width (ram[ dqAns ← dqVal ]) s1
            (s1.set dqAns (alphaDP v w σ leftFn rightFn sym i j)) 1 := by wram_exec [hs1Val]
        refine ⟨s1.set dqAns (alphaDP v w σ leftFn rightFn sym i j),
          (ExecWithin.branch_pos hc hmv).mono (by omega), hs1mem,
          by exact hs1Val, by exact hs1Sym,
          by rw [matMaxPrefix_succ _ hj', hcell_eq]; simp only [Data.set, Function.update_self]
             omega,
          ⟨by exact (hs1Keep dqZero (by decide) (by decide) (by decide) (by decide)).trans hC.hzero,
           by exact (hs1Keep dqOne (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
           by exact (hs1Keep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hC.htwo⟩,
          fun r hr hA ↦ by
            simp only [Data.set, Function.update_of_ne hA]
            exact hs1Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
              (Fin.ne_of_val_ne (by change r.1 ≠ 3; omega))
              (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))
              (Fin.ne_of_val_ne (by change r.1 ≠ 8; omega))⟩
      · have hc : ¬(Cond.lt dqAns dqVal).Holds s1 := by
          rw [Cond.holds_lt, hs1Ans, hs1Val]; exact hlt
        have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s1
            (s1.set dqS0 0) 1 := by
          wram_exec [(hs1Keep dqZero (by decide) (by decide) (by decide)
            (by decide)).trans hC.hzero]
        refine ⟨s1.set dqS0 0, (ExecWithin.branch_neg hc hnp).mono (by omega), hs1mem,
          hs1Val, hs1Sym,
          by rw [matMaxPrefix_succ _ hj', hcell_eq]; change s1.regs dqAns = _; rw [hs1Ans]; omega,
          ⟨by exact (hs1Keep dqZero (by decide) (by decide) (by decide) (by decide)).trans hC.hzero,
           by exact (hs1Keep dqOne (by decide) (by decide) (by decide) (by decide)).trans hC.hone,
           by exact (hs1Keep dqTwo (by decide) (by decide) (by decide) (by decide)).trans hC.htwo⟩,
          fun r hr _ ↦ by
            have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            simp only [Data.set, Function.update_of_ne h0]
            exact hs1Keep r h0 (Fin.ne_of_val_ne (by change r.1 ≠ 3; omega))
              (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))
              (Fin.ne_of_val_ne (by change r.1 ≠ 8; omega))⟩
    obtain ⟨s2, hs2, hs2mem, hs2Val, hs2Sym, hs2Ans, hs2C, hs2Hi⟩ := hbrA
    have hmul_sym : sym * (σ * deq2DSize m n) = (sym * σ) * deq2DSize m n :=
      (Nat.mul_assoc _ _ _).symm
    have hsym_le : (sym * σ + σ) * deq2DSize m n ≤ (σ * σ) * deq2DSize m n := by
      refine Nat.mul_le_mul_right _ ?_
      have := Nat.mul_le_mul_right σ hsym_lt
      rw [Nat.succ_mul] at this; exact this
    have hF_symD : Fits width (sym * (σ * deq2DSize m n)) := hFit.of_le (by
      rw [hmul_sym]; have : sym * σ * deq2DSize m n ≤ (sym * σ + σ) * deq2DSize m n :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      simp only [alphaTwoDeqTotalSize_eq]; omega)
    have hF_base0 : Fits width (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ)) := hFit.of_le (by
      have : sym * σ * deq2DSize m n ≤ (sym * σ + σ) * deq2DSize m n :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      simp only [alphaTwoDeqBlkBase_eq, alphaTwoDeqTotalSize_eq]; omega)
    have hkey : ExecWithin (B := .standard) width (ram[ dqKey ← dqI * dqN; dqKey ← dqKey + dqJ ]) s2
        ((s2.set dqKey (i * n)).set dqKey (i * n + j)) 2 := by
      wram_exec [(hs2Hi dqI (by decide) (by decide)).trans hI,
        (hs2Hi dqN (by decide) (by decide)).trans hN,
        (hs2Hi dqJ (by decide) (by decide)).trans hJ]
    let s3 := (s2.set dqKey (i * n)).set dqKey (i * n + j)
    have hbase1 : ExecWithin (B := .standard) width (ram[
        dqS0 ← #11; dqS0 ← dqExtra0 + dqS0; dqS1 ← *dqS0; dqS1 ← dqIdxBase * dqS1 ]) s3
        ((((s3.set dqS0 11).set dqS0 (hdrBase + 11)).set dqS1 (σ * deq2DSize m n)).set
          dqS1 (sym * (σ * deq2DSize m n))) 4 := by
      wram_exec [show s3.regs dqExtra0 =
        hdrBase from by exact (hs2Hi dqExtra0 (by decide) (by decide)).trans hT,
        show s3.mem (hdrBase + 11) = σ * deq2DSize m n from hs2mem.symm ▸ hRO.hhdr.2.2.2.2.2.2.2.2,
        show s3.regs dqIdxBase = sym from by exact hs2Sym]
    let s4 := (((s3.set dqS0 11).set dqS0 (hdrBase + 11)).set dqS1 (σ * deq2DSize m n)).set
      dqS1 (sym * (σ * deq2DSize m n))
    have hbase2 : ExecWithin (B := .standard) width (ram[
        dqS0 ← #7; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0; dqBase ← dqBase + dqS1 ]) s4
        ((((s4.set dqS0 7).set dqS0 (hdrBase + 7)).set dqBase (hdrBase + 12 + 2 * (σ * σ))).set
          dqBase (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ))) 4 := by
      have hF_base0' : Fits width (hdrBase + 12 + 2 * (σ * σ) + sym * (σ * deq2DSize m n)) := by
        rw [hmul_sym]; exact hF_base0
      have hst : ExecWithin (B := .standard) width (ram[
          dqS0 ← #7; dqS0 ← dqExtra0 + dqS0; dqBase ← *dqS0; dqBase ← dqBase + dqS1 ]) s4
          ((((s4.set dqS0 7).set dqS0 (hdrBase + 7)).set dqBase (hdrBase + 12 + 2 * (σ * σ))).set
            dqBase (hdrBase + 12 + 2 * (σ * σ) + sym * (σ * deq2DSize m n))) 4 := by
        wram_exec [show s4.regs dqExtra0 =
          hdrBase from by exact (hs2Hi dqExtra0 (by decide) (by decide)).trans hT,
          show s4.mem (hdrBase + 7) = hdrBase + 12 + 2 * (σ * σ) from
            hs2mem.symm ▸ hRO.hhdr.2.2.2.2.2.2.2.1,
          show s4.regs dqS1 = sym * (σ * deq2DSize m n) from by simp [s4, Data.set]]
      rwa [hmul_sym] at hst
    let s5 := (((s4.set dqS0 7).set dqS0 (hdrBase + 7)).set dqBase (hdrBase + 12 + 2 * (σ * σ))).set
      dqBase (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ))
    have hlpInit : ExecWithin (B := .standard) width (ram[
        dqHead ← dqExtra0 + dqTwo; dqHead ← *dqHead; dqTail ← *dqExtra0; dqExtra1 ← #0 ]) s5
        ((((s5.set dqHead (hdrBase + 2)).set dqHead (deq2DSize m n)).set dqTail σ).set
          dqExtra1 0) 4 := by
      wram_exec [show s5.regs dqExtra0 =
        hdrBase from by exact (hs2Hi dqExtra0 (by decide) (by decide)).trans hT,
        show s5.regs dqTwo = 2 from by exact hs2C.htwo,
        show s5.mem (hdrBase + 2) = deq2DSize m n from hs2mem.symm ▸ hRO.hhdr.2.2.1,
        show s5.mem hdrBase = σ from hs2mem.symm ▸ hRO.hhdr.1]
    let s6 := (((s5.set dqHead (hdrBase + 2)).set dqHead (deq2DSize m n)).set dqTail σ).set
      dqExtra1 0
    have hs6Keep : ∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 →
        s6.regs r = x.regs r := fun r hr hB hA hE ↦ by
      have h1 : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
      have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      have h3 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
      have h4 : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
      have h5 : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
      simp only [s6, s5, s4, s3, Data.set, Function.update_of_ne hE, Function.update_of_ne h5,
        Function.update_of_ne h4, Function.update_of_ne hB, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h1]
      exact hs2Hi r hr hA
    let WInvAt (k : ℕ) (s : Data 30) : Prop :=
      k ≤ σ ∧ s.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) ∧
      s.regs dqKey = i * n + j ∧ s.regs dqVal = alphaDP v w σ leftFn rightFn sym i j ∧
      s.regs dqHead = deq2DSize m n ∧ s.regs dqTail = σ ∧
      s.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j + 1) ∧
      (∀ a < k, s.mem (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + a) + i * n + j) =
        alphaDP v w σ leftFn rightFn sym i j) ∧
      (∀ addr, (∀ a < k, addr ≠ alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + a) + i * n + j) →
        s.mem addr = x.mem addr) ∧
      DeqConstEnv s ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqBase → r ≠ dqAns → r ≠ dqExtra1 → s.regs r = x.regs r)
    let WInv (s : Data 30) : Prop := ∃ k, s.regs dqExtra1 = k ∧ WInvAt k s
    let WPhi (s : Data 30) : ℕ := (σ - s.regs dqExtra1) * 6
    have hW0 : WInv s6 := ⟨0, rfl, Nat.zero_le _,
      rfl,
      rfl,
      by exact hs2Val,
      rfl,
      rfl,
      by exact hs2Ans,
      fun _ ha ↦ by omega, fun _ _ ↦ hs2mem ▸ rfl,
      ⟨by exact hs2C.hzero,
       by exact hs2C.hone,
       by exact hs2C.htwo⟩, hs6Keep⟩
    obtain ⟨y, hy, hWy, hstop⟩ := ExecWithin.loop_potential (w := width)
      (cond := .lt dqExtra1 dqTail)
      (body := ram[
        dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
        dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) WInv WPhi
      (fun s ⟨k, hsE, hkle, hsBase, hsKey, hsVal, hsHd, hsTl, hsAns, hdone, hkeep, hsC,
        hsHi⟩ hc ↦ by
        have hk : k < σ := by rw [Cond.holds_lt, hsE, hsTl] at hc; exact hc
        have hD_le : (sym * σ + k + 1) * deq2DSize m n ≤ (σ * σ) * deq2DSize m n :=
          Nat.mul_le_mul_right _ (by
            have := Nat.mul_le_mul_right σ hsym_lt; rw [Nat.succ_mul] at this; omega)
        have hD_mul : (sym * σ + k) * deq2DSize m n + deq2DSize m n =
            (sym * σ + k + 1) * deq2DSize m n := by ring
        have hij_lt : i * n + j < deq2DSize m n := by
          have := matIdx_lt hi' hj'; simp only [deq2DSize_eq]; omega
        have hFaddr : Fits width (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + (i * n + j)) :=
          hFit.of_le (by simp only [alphaTwoDeqBlkBase_eq, alphaTwoDeqTotalSize_eq]; omega)
        have hFnext : Fits width (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + deq2DSize m n) :=
          hFit.of_le (by simp only [alphaTwoDeqBlkBase_eq, alphaTwoDeqTotalSize_eq]; omega)
        have hFk1 : Fits width (k + 1) := hF_hdr.of_le (by omega)
        have hst : ExecWithin (B := .standard) width (ram[
            dqS0 ← dqBase + dqKey; *dqS0 ← dqVal;
            dqBase ← dqBase + dqHead; dqExtra1 ← dqExtra1 + dqOne ]) s
            ((((s.set dqS0 (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + (i * n + j))).write
              (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + (i * n + j))
              (alphaDP v w σ leftFn rightFn sym i j)).set
              dqBase (alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + deq2DSize m n)).set
              dqExtra1 (k + 1)) 4 := by wram_exec [hsBase, hsKey, hsVal, hsHd, hsE, hsC.hone]
        have ha_eq : alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + (i * n + j) =
            alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + i * n + j := by omega
        refine ⟨_, 4, hst, ⟨k + 1, rfl, by omega,
          (by change alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + k) + deq2DSize m n =
                alphaTwoDeqBlkBase hdrBase m n σ (sym * σ + (k + 1))
              rw [show sym * σ + (k + 1) = sym * σ + k + 1 by omega]
              simp only [alphaTwoDeqBlkBase_eq]; omega),
          by exact hsKey,
          by exact hsVal,
          by exact hsHd,
          by exact hsTl,
          by exact hsAns,
          fun a ha ↦ by
            change Function.update s.mem _ _ _ = _
            rw [ha_eq]
            by_cases hak : a = k
            · subst hak; rw [Function.update_self]
            · rw [Function.update_of_ne]
              · exact hdone a (by omega)
              · intro heq
                have hlt : a < k := by omega
                have h1 : (sym * σ + a + 1) * deq2DSize m n ≤ (sym * σ + k) * deq2DSize m n :=
                  Nat.mul_le_mul_right _ (by omega)
                have h2 : (sym * σ + a) * deq2DSize m n + deq2DSize m n =
                    (sym * σ + a + 1) * deq2DSize m n := by ring
                simp only [alphaTwoDeqBlkBase_eq] at heq; omega,
          fun addr hne ↦ by
            change Function.update s.mem _ _ addr = x.mem addr
            rw [ha_eq, Function.update_of_ne (hne k (Nat.lt_succ_self k))]
            exact hkeep addr fun a ha ↦ hne a (by omega),
          ⟨by exact hsC.hzero,
           by exact hsC.hone,
           by exact hsC.htwo⟩,
          fun r hr hB hA hE' ↦ by
            have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
            simp only [Data.set, Data.write, Function.update_of_ne hE', Function.update_of_ne hB,
              Function.update_of_ne h1]
            exact hsHi r hr hB hA hE'⟩, by
            dsimp only [WPhi]; rw [hsE]; change 4 + 2 + (σ - (k + 1)) * 6 ≤ (σ - k) * 6
            have : σ - k = (σ - (k + 1)) + 1 := by omega
            omega⟩) hW0
    rcases hWy with ⟨kEnd, hyE, _, _, _, _, _, hyTl, hyAns, hydone, hykeep, hyC, hyHi⟩
    have hkEnd : kEnd = σ := by rw [Cond.holds_lt, hyE, hyTl] at hstop; omega
    rw [hkEnd] at hydone hykeep
    have hyMat : AlphaTwoMatState hdrBase v w σ leftFn rightFn i (j + 1) y.mem := by
      intro p hp a ha r hr c hc
      change r < m at hr; change c < n at hc
      change y.mem (alphaTwoDeqBlkBase hdrBase m n σ (p * σ + a) + r * n + c) = _
      by_cases hrc : r = i ∧ c = j
      · rw [hrc.1, hrc.2, ite_eq_left (Or.inr ⟨rfl, Nat.lt_succ_self j⟩)]
        by_cases hps : p = sym
        · subst hps; exact hydone a ha
        · rw [hykeep _ fun b hb heq ↦ by
            have hij_lt : i * n + j < m * n := matIdx_lt hi' hj'
            have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
            have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
            have hne_idx : p * σ + a ≠ sym * σ + b := fun h' ↦ by
              have hdiv1 : (p * σ + a) / σ = p := by
                rw [Nat.mul_comm, Nat.mul_add_div hσ, Nat.div_eq_of_lt ha, Nat.add_zero]
              have hdiv2 : (sym * σ + b) / σ = sym := by
                rw [Nat.mul_comm, Nat.mul_add_div hσ, Nat.div_eq_of_lt hb, Nat.add_zero]
              rw [h'] at hdiv1; exact hps (hdiv1.symm.trans hdiv2)
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · have h1 : (p * σ + a + 1) * deq2DSize m n ≤ (sym * σ + b) * deq2DSize m n :=
                Nat.mul_le_mul_right _ hlt
              have h2 : (p * σ + a) * deq2DSize m n + deq2DSize m n =
                  (p * σ + a + 1) * deq2DSize m n := by ring
              simp only [alphaTwoDeqBlkBase_eq] at heq; omega
            · have h1 : (sym * σ + b + 1) * deq2DSize m n ≤ (p * σ + a) * deq2DSize m n :=
                Nat.mul_le_mul_right _ hgt
              have h2 : (sym * σ + b) * deq2DSize m n + deq2DSize m n =
                  (sym * σ + b + 1) * deq2DSize m n := by ring
              simp only [alphaTwoDeqBlkBase_eq] at heq; omega]
          have hm0 := hMat p hp a ha i hi j hj
          rw [ite_eq_right (by omega)] at hm0
          rw [hm0, alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_right (fun h ↦ hps h.2.symm)]
      · rw [hykeep _ fun b hb heq ↦ by
          have hlt1 : r * n + c < m * n := matIdx_lt hr hc
          have hlt2 : i * n + j < m * n := matIdx_lt hi' hj'
          have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
          have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
          rcases lt_trichotomy (p * σ + a) (sym * σ + b) with hlt | heq' | hgt
          · have h1 : (p * σ + a + 1) * deq2DSize m n ≤ (sym * σ + b) * deq2DSize m n :=
              Nat.mul_le_mul_right _ hlt
            have h2 : (p * σ + a) * deq2DSize m n + deq2DSize m n =
                (p * σ + a + 1) * deq2DSize m n := by ring
            simp only [alphaTwoDeqBlkBase_eq] at heq; omega
          · rw [heq'] at heq
            have := matIdx_inj hc hj' heq; omega
          · have h1 : (sym * σ + b + 1) * deq2DSize m n ≤ (p * σ + a) * deq2DSize m n :=
              Nat.mul_le_mul_right _ hgt
            have h2 : (sym * σ + b) * deq2DSize m n + deq2DSize m n =
                (sym * σ + b + 1) * deq2DSize m n := by ring
            simp only [alphaTwoDeqBlkBase_eq] at heq; omega]
        have hm := hMat p hp a ha r hr c hc
        have hiff : (r < i ∨ r = i ∧ c < j) ↔ (r < i ∨ r = i ∧ c < j + 1) := by omega
        rw [hm, if_congr hiff rfl rfl]
    refine ⟨y, (hs0.seq (ExecWithin.branch_pos hceq
      (hs1.seq (hs2.seq (hkey.seq (hbase1.seq (hbase2.seq (hlpInit.seq hy)))))))).mono (by
        dsimp only [WPhi]; rw [show s6.regs dqExtra1 = 0 from rfl, Nat.sub_zero]; omega),
      hyAns, hyMat, hykeep, hyC, hyHi⟩
  · have hceq : ¬(Cond.eq dqIdxBase dqS1).Holds s0 := by
      rw [Cond.holds_eq, hs0Sym, hs0W]; exact hmatch
    have hnp : ExecWithin (B := .standard) width (ram[ dqS0 ← dqZero ]) s0 (s0.set dqS0 0) 1 := by
      wram_exec [(hs0Keep dqZero (by decide) (by decide) (by decide)).trans hC.hzero]
    have hcb0 : alphaCellBest v w σ leftFn rightFn i j = 0 := by
      simp only [alphaCellBest_eq]; rw [dite_eq_left ⟨hi, hj⟩, ite_eq_right hmatch]
    refine ⟨s0.set dqS0 0, (hs0.seq (ExecWithin.branch_neg hceq hnp)).mono (by omega),
      by rw [matMaxPrefix_succ _ hj', hcb0]
         simp only [Data.set, Function.update_of_ne (by decide : dqAns ≠ dqS0)]
         rw [hs0Keep dqAns (by decide) (by decide) (by decide), hAns]; omega,
      fun p hp a ha r hr c hc ↦ by
        change s0.mem _ = _; rw [hs0mem, hMat p hp a ha r hr c hc]
        by_cases hrc : r = i ∧ c = j
        · rw [hrc.1, hrc.2, ite_eq_right (by omega), ite_eq_left (Or.inr ⟨rfl, Nat.lt_succ_self j⟩),
            alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_right (fun h ↦ hmatch h.1)]
        · exact if_congr (by omega) rfl rfl,
      fun _ _ ↦ hs0mem ▸ rfl,
      ⟨by simp only [Data.set, Function.update_of_ne (by decide : dqZero ≠ dqS0)]
          exact (hs0Keep dqZero (by decide) (by decide) (by decide)).trans hC.hzero,
       by simp only [Data.set, Function.update_of_ne (by decide : dqOne ≠ dqS0)]
          exact (hs0Keep dqOne (by decide) (by decide) (by decide)).trans hC.hone,
       by simp only [Data.set, Function.update_of_ne (by decide : dqTwo ≠ dqS0)]
          exact (hs0Keep dqTwo (by decide) (by decide) (by decide)).trans hC.htwo⟩,
      fun r hr _ _ _ ↦ by
        have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        simp only [Data.set, Function.update_of_ne h0]
        exact hs0Keep r h0 (Fin.ne_of_val_ne (by change r.1 ≠ 3; omega))
          (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))⟩

/-- Per-cell loop invariant at `(i, j)` for `alphaTwoDeqMainCode`. -/
private def AlphaTwoColInvAt (vBase wBase leftBase rightBase hdrBase σ : ℕ)
    (v w : List ℕ) (leftFn rightFn : ℕ → GapConstraint) (i j : ℕ) (t : Data 30) : Prop :=
  let m := v.length
  let n := w.length
  j ≤ n ∧
  t.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) ∧
  AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn t.mem ∧
  AlphaTwoMatState hdrBase v w σ leftFn rightFn i j t.mem ∧
  (∀ r < σ * σ, pairActive leftFn rightFn (r / σ) (r % σ) →
    let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
    let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
    Deq2DColsState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
      (alphaDP v w σ leftFn rightFn (r / σ)) i j t.mem ∧
    Deq2DRowState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
      (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn (r / σ)) i j
      (t.mem (hdrBase + 12 + r)) (t.mem (hdrBase + 12 + σ * σ + r)) t.mem) ∧
  DeqConstEnv t ∧ t.regs dqI = i ∧ t.regs dqM = m ∧ t.regs dqN = n ∧
  t.regs dqVBase = vBase ∧ t.regs dqWBase = wBase ∧ t.regs dqExtra0 = hdrBase

/-- Single-cell execution certificate `(i, j) → (i, j + 1)` factored out of `exec_alphaTwoDeq`
to keep kernel checking fast. -/
private theorem exec_alphaTwoDeqCell {vBase wBase leftBase rightBase hdrBase σ i j width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {t : Data 30}
    (hσ : 1 ≤ σ) (hi : i < v.length) (hj : j < w.length)
    (hva : ∀ c ∈ v, c < σ)
    (hleftV : ∀ c < σ, (leftFn c).Valid w.length)
    (hrightV : ∀ c < σ, (rightFn c).Valid w.length)
    (htJ : t.regs dqJ = j)
    (htInv : AlphaTwoColInvAt vBase wBase leftBase rightBase hdrBase σ v w leftFn rightFn i j t)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize v.length w.length σ + 8)) :
    let m := v.length
    let n := w.length
    ∃ t' T, ExecWithin width
        (.seq alphaTwoDeqCellInitCode
          (.seq (.loop (.lt dqExtra1 dqFlag) alphaTwoDeqStepCode)
            (.seq alphaTwoDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))) t t' T ∧
      t'.regs dqJ = j + 1 ∧
      AlphaTwoColInvAt vBase wBase leftBase rightBase hdrBase σ v w leftFn rightFn i (j + 1) t' ∧
      T + 16 * (alphaTwoColPot hdrBase m n σ t'.mem + alphaTwoRowPot hdrBase σ t'.mem) ≤
        278 * (σ * σ) + 50 +
          16 * (alphaTwoColPot hdrBase m n σ t.mem + alphaTwoRowPot hdrBase σ t.mem) := by
  intro m n
  have hsig_le : σ ≤ σ * σ := Nat.le_mul_self σ
  rcases htInv with ⟨hjle, htAns, htRO, htMat, htState, htC, htI, htM, htN, htVB, htWB, htT⟩
  obtain ⟨ta, hta, htaBase, htaFl, htaE, hta8, hta9, hta10, htaOther, htaC, htaHi⟩ :=
    exec_alphaTwoDeqCellInit htC htT htRO.hhdr.2.1 htRO.hhdr.2.2.2.2.2.2.2.1 hFit
  let candTerm (r : ℕ) : ℕ :=
    if r % σ = v[i]'hi then
      if max (leftFn (r / σ)).lower (rightFn (r % σ)).lower ≤
          min (leftFn (r / σ)).upper (rightFn (r % σ)).upper then
        1 + rectWindowMax (alphaDP v w σ leftFn rightFn (r / σ))
          (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
          (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1)
          (max (leftFn (r / σ)).lower (rightFn (r % σ)).lower + 1)
          (min (leftFn (r / σ)).upper (rightFn (r % σ)).upper + 1) i j
      else 0
    else 0
  let RInvAt (k : ℕ) (u : Data 30) : Prop :=
    k ≤ σ * σ ∧ u.regs dqBase = alphaTwoDeqBlkBase hdrBase m n σ k ∧
    u.regs dqFlag = σ * σ ∧ u.mem (hdrBase + 9) = k / σ ∧ u.mem (hdrBase + 10) = k % σ ∧
    u.mem (hdrBase + 8) = max 1 ((Finset.range k).sup candTerm) ∧
    AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn u.mem ∧
    AlphaTwoMatState hdrBase v w σ leftFn rightFn i j u.mem ∧
    (∀ r < k, pairActive leftFn rightFn (r / σ) (r % σ) →
      let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
      let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
      Deq2DColsState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
        (alphaDP v w σ leftFn rightFn (r / σ)) i (j + 1) u.mem ∧
      Deq2DRowState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
        (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn (r / σ)) i (j + 1)
        (u.mem (hdrBase + 12 + r)) (u.mem (hdrBase + 12 + σ * σ + r)) u.mem) ∧
    (∀ r, k ≤ r → r < σ * σ → pairActive leftFn rightFn (r / σ) (r % σ) →
      let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
      let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
      Deq2DColsState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
        (alphaDP v w σ leftFn rightFn (r / σ)) i j u.mem ∧
      Deq2DRowState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
        (lo + 1) (hi' + 1) (alphaDP v w σ leftFn rightFn (r / σ)) i j
        (u.mem (hdrBase + 12 + r)) (u.mem (hdrBase + 12 + σ * σ + r)) u.mem) ∧
    DeqConstEnv u ∧ u.regs dqI = i ∧ u.regs dqJ = j ∧ u.regs dqM = m ∧ u.regs dqN = n ∧
    u.regs dqVBase = vBase ∧ u.regs dqWBase = wBase ∧
    u.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n + j) ∧
    u.regs dqExtra0 = hdrBase
  let RInv (u : Data 30) : Prop := ∃ k, u.regs dqExtra1 = k ∧ RInvAt k u
  let RPhi (u : Data 30) : ℕ :=
    (σ * σ - u.regs dqExtra1) * 272 +
      16 * (alphaTwoColPot hdrBase m n σ u.mem + alphaTwoRowPot hdrBase σ u.mem)
  have hta_ge12 : ∀ addr, hdrBase + 12 ≤ addr → ta.mem addr = t.mem addr := fun addr h12 ↦
    htaOther addr (by omega) (by omega) (by omega)
  have hta_pot : alphaTwoColPot hdrBase m n σ ta.mem = alphaTwoColPot hdrBase m n σ t.mem ∧
      alphaTwoRowPot hdrBase σ ta.mem = alphaTwoRowPot hdrBase σ t.mem :=
    ⟨Finset.sum_congr rfl fun r _ ↦ colDeqPot_of_mem_eq fun addr h1 _ ↦
        hta_ge12 addr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega),
     Finset.sum_congr rfl fun r _ ↦ by rw [hta_ge12 _ (by omega), hta_ge12 _ (by omega)]⟩
  have hR0 : RInv ta := ⟨0, htaE, Nat.zero_le _, htaBase, htaFl,
    by rw [hta9]; simp, by rw [hta10]; simp, by rw [hta8]; simp,
    htRO.of_mut (fun addr h ↦ htaOther addr (by omega) (by omega) (by omega)),
    fun p hp a ha r hr c hc ↦ by
      rw [hta_ge12 _ (by simp only [alphaTwoDeqBlkBase_eq]; omega)]
      exact htMat p hp a ha r hr c hc,
    fun _ hr ↦ by omega,
    fun r _ hr hact ↦ ⟨(htState r hr hact).1.of_mem_eq (by omega) hi (by omega) fun addr h1 _ ↦
        hta_ge12 addr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega),
      (by rw [hta_ge12 _ (by omega), hta_ge12 _ (by omega)]
          exact (htState r hr hact).2.of_mem_eq (by omega) (by omega) fun addr h1 _ ↦
            hta_ge12 addr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega))⟩,
    htaC,
    (htaHi dqI (by decide) (by decide) (by decide)).trans htI,
    (htaHi dqJ (by decide) (by decide) (by decide)).trans htJ,
    (htaHi dqM (by decide) (by decide) (by decide)).trans htM,
    (htaHi dqN (by decide) (by decide) (by decide)).trans htN,
    (htaHi dqVBase (by decide) (by decide) (by decide)).trans htVB,
    (htaHi dqWBase (by decide) (by decide) (by decide)).trans htWB,
    (htaHi dqAns (by decide) (by decide) (by decide)).trans htAns,
    (htaHi dqExtra0 (by decide) (by decide) (by decide)).trans htT⟩
  obtain ⟨tb, Tr, htb, hRtb, hstopR, hpotR⟩ := ExecWithin.loop_potential_retain
    (w := width) (cond := .lt dqExtra1 dqFlag) (body := alphaTwoDeqStepCode) RInv RPhi
    (fun u ⟨r, huE, hrle, huBase, huFl, huP, huA, huCand, huRO, huMat, huDone, huRem,
        huC, huI, huJ, huM, huN, huVB, huWB, huAns, huT⟩ hcr ↦ by
      have hr : r < σ * σ := by rw [Cond.holds_lt, huE, huFl] at hcr; exact hcr
      obtain ⟨u', Ts, hu', hpotS, hu'Base, hu'E, hu'Fl, hu'P, hu'A, hu'State, hu'CandEq,
        hu'CandNe, hu'Other, hu'C, hu'Hi⟩ := exec_alphaTwoDeqStep hσ hi hj hr hleftV hrightV
        huC huBase huM huN huI huJ huVB huT huE huRO huP huA huMat
        (fun hact ↦ (huRem r le_rfl hr hact).1)
        (fun hact ↦ (huRem r le_rfl hr hact).2) hFit
      have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
      have h2mn : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
      change Ts + 16 * (colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n u'.mem +
          (u'.mem (hdrBase + 12 + σ * σ + r) - u'.mem (hdrBase + 12 + r))) ≤
        16 * (colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n u.mem +
          (u.mem (hdrBase + 12 + σ * σ + r) - u.mem (hdrBase + 12 + r))) + 270 at hpotS
      change ∀ addr, addr ≠ hdrBase + 8 → addr ≠ hdrBase + 9 → addr ≠ hdrBase + 10 →
        addr ≠ hdrBase + 12 + r → addr ≠ hdrBase + 12 + σ * σ + r →
        addr ∉ (Block.mk (alphaTwoDeqBlkBase hdrBase m n σ r + m * n)
          (2 * m * n + 5 * n)).footprint → u'.mem addr = u.mem addr at hu'Other
      have hblk_disj : ∀ q < σ * σ, q ≠ r → ∀ addr,
          alphaTwoDeqBlkBase hdrBase m n σ q ≤ addr →
          addr < alphaTwoDeqBlkBase hdrBase m n σ q + deq2DSize m n →
          u'.mem addr = u.mem addr := fun q hq hne addr h1 h2 ↦ by
        refine hu'Other addr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)
          (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)
          (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)
          (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)
          (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega) ?_
        simp only [Block.mem_footprint, Block.Owns]
        intro ⟨h3, h4⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1' : (q + 1) * deq2DSize m n ≤ r * deq2DSize m n := Nat.mul_le_mul_right _ hlt
          have h2' : q * deq2DSize m n + deq2DSize m n = (q + 1) * deq2DSize m n := by ring
          simp only [alphaTwoDeqBlkBase_eq] at h2 h3; omega
        · have h1' : (r + 1) * deq2DSize m n ≤ q * deq2DSize m n := Nat.mul_le_mul_right _ hgt
          have h2' : r * deq2DSize m n + deq2DSize m n = (r + 1) * deq2DSize m n := by ring
          have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
          simp only [alphaTwoDeqBlkBase_eq] at h1 h4; omega
      have hu'RO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ
          leftFn rightFn u'.mem :=
        huRO.of_mut fun addr h ↦ hu'Other addr (by omega) (by omega) (by omega)
          (by omega) (by omega) (by
            simp only [Block.mem_footprint, Block.Owns]
            simp only [alphaTwoDeqBlkBase_eq]; omega)
      have hu'Mat : AlphaTwoMatState hdrBase v w σ leftFn rightFn i j u'.mem :=
        fun p hp a ha row hrow col hcol ↦ by
          change row < m at hrow; change col < n at hcol
          change u'.mem (alphaTwoDeqBlkBase hdrBase m n σ (p * σ + a) + row * n + col) = _
          have hpa_lt : p * σ + a < σ * σ := by
            have h1 : (p + 1) * σ ≤ σ * σ := Nat.mul_le_mul_right σ hp
            rw [Nat.succ_mul] at h1; omega
          by_cases hpar : p * σ + a = r
          · rw [hpar, hu'Other _ (by simp only [alphaTwoDeqBlkBase_eq]; omega)
              (by simp only [alphaTwoDeqBlkBase_eq]; omega)
                (by simp only [alphaTwoDeqBlkBase_eq]; omega)
              (by simp only [alphaTwoDeqBlkBase_eq]; omega)
                (by simp only [alphaTwoDeqBlkBase_eq]; omega)
              (by simp only [Block.mem_footprint, Block.Owns]
                  have := matIdx_lt hrow hcol; omega)]
            rw [← hpar]; exact huMat p hp a ha row hrow col hcol
          · rw [hblk_disj (p * σ + a) hpa_lt hpar _ (by omega)
              (by have := matIdx_lt hrow hcol; simp only [deq2DSize_eq]; omega)]
            exact huMat p hp a ha row hrow col hcol
      have hu'Cand : u'.mem (hdrBase + 8) =
        max 1 ((Finset.range (r + 1)).sup candTerm) := by
        rw [Finset.range_add_one, Finset.sup_insert, max_comm (candTerm r), ← max_assoc]
        by_cases hmod : r % σ = v[i]'hi
        · rw [hu'CandEq hmod, huCand]; dsimp only [candTerm]; rw [ite_eq_left hmod]
        · rw [hu'CandNe hmod, huCand]; dsimp only [candTerm]; rw [ite_eq_right hmod]
          exact (Nat.max_zero _).symm
      have hRowPtr_other : ∀ q < σ * σ, q ≠ r →
          u'.mem (hdrBase + 12 + q) = u.mem (hdrBase + 12 + q) ∧
          u'.mem (hdrBase + 12 + σ * σ + q) = u.mem (hdrBase + 12 + σ * σ + q) :=
        fun q _ hqr ↦
          ⟨hu'Other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              simp only [Block.mem_footprint, Block.Owns]
              simp only [alphaTwoDeqBlkBase_eq]; omega),
           hu'Other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              simp only [Block.mem_footprint, Block.Owns]
              simp only [alphaTwoDeqBlkBase_eq]; omega)⟩
      have hpot_step : Ts + 2 + RPhi u' ≤ RPhi u := by
        dsimp only [RPhi]; rw [hu'E, huE]
        have hmemR : r ∈ Finset.range (σ * σ) := Finset.mem_range.mpr hr
        have hcol_split : alphaTwoColPot hdrBase m n σ u'.mem +
            colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n u.mem =
            alphaTwoColPot hdrBase m n σ u.mem +
            colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ r) m n u'.mem := by
          simp only [alphaTwoColPot_eq]
          rw [← Finset.add_sum_erase _ (fun q ↦ colDeqPot
              (alphaTwoDeqBlkBase hdrBase m n σ q) m n u'.mem) hmemR,
            ← Finset.add_sum_erase _ (fun q ↦ colDeqPot
              (alphaTwoDeqBlkBase hdrBase m n σ q) m n u.mem) hmemR]
          have hsum_eq :
              ((Finset.range (σ * σ)).erase r).sum (fun q ↦
                colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ q) m n u'.mem) =
              ((Finset.range (σ * σ)).erase r).sum (fun q ↦
                colDeqPot (alphaTwoDeqBlkBase hdrBase m n σ q) m n u.mem) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_erase, Finset.mem_range] at hq
            exact colDeqPot_of_mem_eq fun addr h1 h2 ↦
              hblk_disj q hq.2 hq.1 addr (by omega) (by simp only [deq2DSize_eq]; omega)
          rw [hsum_eq]; omega
        have hrow_split : alphaTwoRowPot hdrBase σ u'.mem +
            (u.mem (hdrBase + 12 + σ * σ + r) - u.mem (hdrBase + 12 + r)) =
            alphaTwoRowPot hdrBase σ u.mem +
            (u'.mem (hdrBase + 12 + σ * σ + r) - u'.mem (hdrBase + 12 + r)) := by
          simp only [alphaTwoRowPot_eq]
          rw [← Finset.add_sum_erase _ (fun q ↦ u'.mem (hdrBase + 12 + σ * σ + q) -
              u'.mem (hdrBase + 12 + q)) hmemR,
            ← Finset.add_sum_erase _ (fun q ↦ u.mem (hdrBase + 12 + σ * σ + q) -
              u.mem (hdrBase + 12 + q)) hmemR]
          have hsum_eq :
              ((Finset.range (σ * σ)).erase r).sum (fun q ↦
                u'.mem (hdrBase + 12 + σ * σ + q) - u'.mem (hdrBase + 12 + q)) =
              ((Finset.range (σ * σ)).erase r).sum (fun q ↦
                u.mem (hdrBase + 12 + σ * σ + q) - u.mem (hdrBase + 12 + q)) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_erase, Finset.mem_range] at hq
            obtain ⟨h1, h2⟩ := hRowPtr_other q hq.2 hq.1
            rw [h1, h2]
          rw [hsum_eq]; omega
        have hsub : σ * σ - r = (σ * σ - (r + 1)) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]; omega
      refine ⟨u', Ts, hu', ⟨r + 1, hu'E, by omega, hu'Base, hu'Fl, hu'P, hu'A, hu'Cand,
        hu'RO, hu'Mat,
        fun q hq hact ↦ by
          by_cases hqr : q = r
          · subst hqr; exact hu'State hact
          · obtain ⟨hC_q, hR_q⟩ := huDone q (by omega) hact
            obtain ⟨hRH_q, hRT_q⟩ := hRowPtr_other q (by omega) hqr
            exact ⟨hC_q.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
                hblk_disj q (by omega) hqr addr (by omega) (by simp only [deq2DSize_eq]; omega),
              (by rw [hRH_q, hRT_q]
                  exact hR_q.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
                    hblk_disj q (by omega) hqr addr (by omega)
                      (by simp only [deq2DSize_eq]; omega))⟩,
        fun q hq1 hq2 hact ↦ by
          have hqr : q ≠ r := by omega
          obtain ⟨hC_q, hR_q⟩ := huRem q (by omega) hq2 hact
          obtain ⟨hRH_q, hRT_q⟩ := hRowPtr_other q hq2 hqr
          exact ⟨hC_q.of_mem_eq (by omega) hi (by omega) fun addr h1 h2 ↦
              hblk_disj q hq2 hqr addr (by omega) (by simp only [deq2DSize_eq]; omega),
            (by rw [hRH_q, hRT_q]
                exact hR_q.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦
                  hblk_disj q hq2 hqr addr (by omega) (by simp only [deq2DSize_eq]; omega))⟩,
        hu'C,
        (hu'Hi dqI (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huI,
        (hu'Hi dqJ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huJ,
        (hu'Hi dqM (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huM,
        (hu'Hi dqN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huN,
        (hu'Hi dqVBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huVB,
        (hu'Hi dqWBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huWB,
        (hu'Hi dqAns (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huAns,
        (hu'Hi dqExtra0 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans huT⟩,
        hpot_step⟩) hR0
  rcases hRtb with ⟨rEnd, htbE, _, _, htbFl, _, _, htbCand, htbRO, htbMat, htbDone, _,
    htbC, htbI, htbJ, htbM, htbN, htbVB, htbWB, htbAns, htbT⟩
  have hrEnd : rEnd = σ * σ := by rw [Cond.holds_lt, htbE, htbFl] at hstopR; omega
  rw [hrEnd] at htbDone htbCand
  obtain ⟨tc, htc, htcAns, htcMat, htcKeep, htcC, htcHi⟩ := exec_alphaTwoDeqWrite
    hi hj hσ hva htbC htbN htbI htbJ htbVB htbWB htbAns htbT htbRO htbMat
    (fun hmatch ↦ htbCand.trans (candAcc_eq_alphaDP hi hj hσ
      (hva _ (List.getElem_mem hi)) hmatch)) hFit
  have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
  change tc.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n
    (i * n + j + 1) at htcAns
  change ∀ addr, (∀ a < σ, addr ≠ alphaTwoDeqBlkBase hdrBase m n σ
    (v[i]'hi * σ + a) + i * n + j) → tc.mem addr = tb.mem addr at htcKeep
  have hFj1 : Fits width (j + 1) := hFit.of_le (by
    have := htRO.hdw; simp only [alphaTwoDeqTotalSize_eq]; omega)
  have hincJ : ExecWithin (B := .standard) width (ram[ dqJ ← dqJ + dqOne ]) tc
      (tc.set dqJ (j + 1)) 1 := by
    wram_exec [(htcHi dqJ (by decide) (by decide) (by decide) (by decide)).trans htbJ, htcC.hone]
  have htc_nonmat : ∀ r < σ * σ, ∀ addr,
      alphaTwoDeqBlkBase hdrBase m n σ r + m * n ≤ addr →
      addr < alphaTwoDeqBlkBase hdrBase m n σ r + deq2DSize m n →
      tc.mem addr = tb.mem addr := fun r hr addr h1 h2 ↦
    htcKeep addr fun a ha heq ↦ by
      have hij_lt : i * n + j < m * n := matIdx_lt hi hj
      rcases lt_trichotomy (v[i]'hi * σ + a) r with hlt | heq' | hgt
      · have h1' : (v[i]'hi * σ + a + 1) * deq2DSize m n ≤ r * deq2DSize m n :=
          Nat.mul_le_mul_right _ hlt
        have h2' : (v[i]'hi * σ + a) * deq2DSize m n + deq2DSize m n =
            (v[i]'hi * σ + a + 1) * deq2DSize m n := by ring
        have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
        simp only [alphaTwoDeqBlkBase_eq] at h1 heq; omega
      · simp only [alphaTwoDeqBlkBase_eq] at h1 heq; rw [heq'] at heq; omega
      · have h1' : (r + 1) * deq2DSize m n ≤ (v[i]'hi * σ + a) * deq2DSize m n :=
          Nat.mul_le_mul_right _ hgt
        have h2' : r * deq2DSize m n + deq2DSize m n = (r + 1) * deq2DSize m n := by ring
        have hD : deq2DSize m n = 3 * m * n + 5 * n := rfl
        simp only [alphaTwoDeqBlkBase_eq] at h2 heq; omega
  have htc_rowptr : ∀ r < σ * σ, tc.mem (hdrBase + 12 + r) = tb.mem (hdrBase + 12 + r) ∧
      tc.mem (hdrBase + 12 + σ * σ + r) = tb.mem (hdrBase + 12 + σ * σ + r) := fun r _ ↦
    ⟨htcKeep _ fun a _ ↦ by simp only [alphaTwoDeqBlkBase_eq]; omega,
     htcKeep _ fun a _ ↦ by simp only [alphaTwoDeqBlkBase_eq]; omega⟩
  have htc_colPot : alphaTwoColPot hdrBase m n σ tc.mem =
      alphaTwoColPot hdrBase m n σ tb.mem :=
    Finset.sum_congr rfl fun r hr ↦ colDeqPot_of_mem_eq fun addr h1 h2 ↦
      htc_nonmat r (Finset.mem_range.mp hr) addr (by omega) (by simp only [deq2DSize_eq]; omega)
  have htc_rowPot : alphaTwoRowPot hdrBase σ tc.mem = alphaTwoRowPot hdrBase σ tb.mem :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [(htc_rowptr r hr).1, (htc_rowptr r hr).2]
  have hpotR_clean :
      Tr + 16 * (alphaTwoColPot hdrBase m n σ tb.mem + alphaTwoRowPot hdrBase σ tb.mem) ≤
        272 * (σ * σ) + 2 +
          16 * (alphaTwoColPot hdrBase m n σ t.mem + alphaTwoRowPot hdrBase σ t.mem) := by
    dsimp only [RPhi] at hpotR
    rw [htbE, hrEnd, Nat.sub_self, Nat.zero_mul, Nat.zero_add, htaE, Nat.sub_zero,
      hta_pot.1, hta_pot.2] at hpotR
    have hmul : (σ * σ) * 272 = 272 * (σ * σ) := Nat.mul_comm (σ * σ) 272
    change Tr + 16 * _ ≤ (σ * σ) * 272 + 16 * _ + 2 at hpotR
    omega
  refine ⟨tc.set dqJ (j + 1), 13 + Tr + (6 * σ + 30) + 1,
    (hta.seq (htb.seq (htc.seq hincJ))).mono (by omega), rfl,
    ⟨by omega, htcAns,
      htbRO.of_mut (fun addr h ↦
        htcKeep addr fun a _ ↦ by simp only [alphaTwoDeqBlkBase_eq]; omega),
      htcMat,
      fun r hr hact ↦ ⟨(htbDone r hr hact).1.of_mem_eq (by omega) hi (by omega)
          fun addr h1 h2 ↦ by
            change alphaTwoDeqBlkBase hdrBase m n σ r + m * n ≤ addr at h1
            change addr < alphaTwoDeqBlkBase hdrBase m n σ r + 3 * m * n + 3 * n at h2
            exact htc_nonmat r hr addr h1 (by simp only [deq2DSize_eq]; omega),
        (by change Deq2DRowState _ _ _ _ _ _ _ _ _ _ (tc.mem _) (tc.mem _) tc.mem
            rw [(htc_rowptr r hr).1, (htc_rowptr r hr).2]
            exact (htbDone r hr hact).2.of_mem_eq (by omega) (by omega) fun addr h1 h2 ↦ by
              change alphaTwoDeqBlkBase hdrBase m n σ r + 3 * m * n + 3 * n ≤ addr at h1
              change addr < alphaTwoDeqBlkBase hdrBase m n σ r + 3 * m * n + 5 * n at h2
              exact htc_nonmat r hr addr (by omega) (by simp only [deq2DSize_eq]; omega))⟩,
      ⟨htcC.hzero, htcC.hone, htcC.htwo⟩,
      (htcHi dqI (by decide) (by decide) (by decide) (by decide)).trans htbI,
      (htcHi dqM (by decide) (by decide) (by decide) (by decide)).trans htbM,
      (htcHi dqN (by decide) (by decide) (by decide) (by decide)).trans htbN,
      (htcHi dqVBase (by decide) (by decide) (by decide) (by decide)).trans htbVB,
      (htcHi dqWBase (by decide) (by decide) (by decide) (by decide)).trans htbWB,
      (htcHi dqExtra0 (by decide) (by decide) (by decide) (by decide)).trans htbT⟩, by
      change 13 + Tr + (6 * σ + 30) + 1 + 16 * (alphaTwoColPot hdrBase m n σ tc.mem +
        alphaTwoRowPot hdrBase σ tc.mem) ≤ _
      rw [htc_colPot, htc_rowPot]; omega⟩

/-- Full `O(N * σ²)` execution certificate for `alphaTwoDeqMainCode`: computes
`matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (m * n)` in `dqAns`. -/
public theorem exec_alphaTwoDeq {vBase wBase leftBase rightBase hdrBase σ width : ℕ}
    {v w : List ℕ} {leftFn rightFn : ℕ → GapConstraint} {x : Data 30}
    (hσ : 1 ≤ σ) (hva : ∀ c ∈ v, c < σ)
    (hleftV : ∀ c < σ, (leftFn c).Valid w.length)
    (hrightV : ∀ c < σ, (rightFn c).Valid w.length)
    (hC : DeqConstEnv x) (hM : x.regs dqM = v.length) (hN : x.regs dqN = w.length)
    (hVB : x.regs dqVBase = vBase) (hWB : x.regs dqWBase = wBase)
    (hT : x.regs dqExtra0 = hdrBase)
    (hRO : AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn x.mem)
    (hZero : ∀ k, 12 ≤ k → k < alphaTwoDeqTotalSize v.length w.length σ → x.mem (hdrBase + k) = 0)
    (hFit : Fits width (hdrBase + alphaTwoDeqTotalSize v.length w.length σ + 8)) :
    ∃ y, ExecWithin width alphaTwoDeqMainCode x y
        (v.length * (w.length * (278 * (σ * σ) + 52) + 7 * (σ * σ) + 18) + 6) ∧
      y.regs dqAns =
        matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length (v.length * w.length) := by
  set m := v.length
  set n := w.length
  have hsig_le : σ ≤ σ * σ := Nat.le_mul_self σ
  have hinit : ExecWithin (B := .standard) width (ram[ dqI ← #0; dqAns ← #0 ]) x
      ((x.set dqI 0).set dqAns 0) 2 := by wram_exec
  let s0 := (x.set dqI 0).set dqAns 0
  let RowInvAt (i : ℕ) (s : Data 30) : Prop :=
    i ≤ m ∧
    s.regs dqAns = matMaxPrefix (alphaCellBest v w σ leftFn rightFn) n (i * n) ∧
    AlphaTwoDeqReadOnly vBase wBase leftBase rightBase hdrBase v w σ leftFn rightFn s.mem ∧
    AlphaTwoMatState hdrBase v w σ leftFn rightFn i 0 s.mem ∧
    (∀ r < σ * σ, pairActive leftFn rightFn (r / σ) (r % σ) →
      let lo := max (leftFn (r / σ)).lower (rightFn (r % σ)).lower
      let hi' := min (leftFn (r / σ)).upper (rightFn (r % σ)).upper
      Deq2DColsState (alphaTwoDeqBlkBase hdrBase m n σ r) m n (lo + 1) (hi' + 1)
        (alphaDP v w σ leftFn rightFn (r / σ)) i 0 s.mem) ∧
    DeqConstEnv s ∧
    s.regs dqM = m ∧ s.regs dqN = n ∧ s.regs dqVBase = vBase ∧ s.regs dqWBase = wBase ∧
    s.regs dqExtra0 = hdrBase
  let OuterInv (s : Data 30) : Prop := ∃ i, s.regs dqI = i ∧ RowInvAt i s
  let OuterPhi (s : Data 30) : ℕ :=
    (m - s.regs dqI) * (n * (278 * (σ * σ) + 52) + 7 * (σ * σ) + 18) +
      16 * alphaTwoColPot hdrBase m n σ s.mem
  have h0r : ∀ r < σ * σ, ∀ k < deq2DSize m n,
      s0.mem (alphaTwoDeqBlkBase hdrBase m n σ r + k) = 0 := by
    intro r hr k hk
    have h1 : (r + 1) * deq2DSize m n ≤ (σ * σ) * deq2DSize m n := Nat.mul_le_mul_right _ hr
    have h2 : r * deq2DSize m n + deq2DSize m n = (r + 1) * deq2DSize m n := by ring
    have heq : alphaTwoDeqBlkBase hdrBase m n σ r + k =
        hdrBase + (12 + 2 * (σ * σ) + r * deq2DSize m n + k) := by
      simp only [alphaTwoDeqBlkBase_eq]; omega
    rw [heq]; exact hZero _ (by omega) (by simp only [alphaTwoDeqTotalSize_eq]; omega)
  have hO0 : OuterInv s0 := ⟨0, rfl, Nat.zero_le _, by simp [s0, matMaxPrefix_zero], hRO,
    fun p hp a ha r hr c hc ↦ by
      rw [ite_eq_right (by omega)]
      have hpr_lt : p * σ + a < σ * σ := by
        have h1 : (p + 1) * σ ≤ σ * σ := Nat.mul_le_mul_right σ hp
        rw [Nat.succ_mul] at h1; omega
      have hrc_lt : r * n + c < deq2DSize m n := by
        have h1 : r * n + c < m * n := matIdx_lt hr hc
        have h3mn : 3 * m * n = 3 * (m * n) := Nat.mul_assoc 3 m n
        simp only [deq2DSize_eq]; omega
      rw [show alphaTwoDeqBlkBase hdrBase m n σ (p * σ + a) + r * n + c =
          alphaTwoDeqBlkBase hdrBase m n σ (p * σ + a) + (r * n + c) by omega]
      exact h0r (p * σ + a) hpr_lt (r * n + c) hrc_lt,
    fun r hr _ ↦ (deq2DColsState_zero_init (h0r r hr)).1,
    ⟨hC.hzero, hC.hone, hC.htwo⟩, hM, hN, hVB, hWB, hT⟩
  have hPot0 : alphaTwoColPot hdrBase m n σ s0.mem = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      (deq2DColsState_zero_init (l₁ := 1) (u₁ := 1) (M := alphaDP v w σ leftFn rightFn (r / σ))
        (h0r r (Finset.mem_range.mp hr))).2
  obtain ⟨y, hy, hOy, hstop⟩ := ExecWithin.loop_potential (w := width) (cond := .lt dqI dqM)
    (body := .seq alphaTwoDeqResetCode
      (.seq (ram[ dqJ ← #0 ])
        (.seq (.loop (.lt dqJ dqN)
            (.seq alphaTwoDeqCellInitCode
              (.seq (.loop (.lt dqExtra1 dqFlag) alphaTwoDeqStepCode)
                (.seq alphaTwoDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))))
          (ram[ dqI ← dqI + dqOne ])))) OuterInv OuterPhi
    (fun s ⟨i, hsI, hile, hsAns, hsRO, hsMat, hsCols, hsC, hsM, hsN, hsVB, hsWB, hsT⟩ hc ↦ by
      have hi : i < m := by rw [Cond.holds_lt, hsI, hsM] at hc; exact hc
      obtain ⟨s1, hs1, hs1zero, hs1Mod, hs1C, hs1Hi⟩ := exec_alphaTwoDeqReset hsC hsT
        hsRO.hhdr.2.1 hsRO.hhdr.2.2.2.2.2.1 hsRO.hhdr.2.2.2.2.2.2.1 hFit
      have hs1_out : ∀ addr, addr < hdrBase + 12 ∨ hdrBase + 12 + 2 * (σ * σ) ≤ addr →
          s1.mem addr = s.mem addr := fun addr h ↦
        hs1Mod addr (by simp only [Block.mem_footprint, Block.Owns]; omega)
      have hj0 : ExecWithin (B := .standard) width (ram[ dqJ ← #0 ]) s1 (s1.set dqJ 0) 1 := by
        wram_exec
      let sa := s1.set dqJ 0
      let InnerInv (t : Data 30) : Prop :=
        ∃ j, t.regs dqJ = j ∧
          AlphaTwoColInvAt vBase wBase leftBase rightBase hdrBase σ v w leftFn rightFn i j t
      let InnerPhi (t : Data 30) : ℕ :=
        (n - t.regs dqJ) * (278 * (σ * σ) + 52) +
          16 * (alphaTwoColPot hdrBase m n σ t.mem + alphaTwoRowPot hdrBase σ t.mem)
      have hI0 : InnerInv sa := ⟨0, rfl, Nat.zero_le _,
        by change s1.regs dqAns = _; rw [hs1Hi dqAns (by decide) (by decide), hsAns, Nat.add_zero],
        hsRO.of_mut (fun addr h ↦ hs1_out addr (Or.inl (by omega))),
        fun p hp a ha r hr c hc ↦ by
          change s1.mem _ = _
          rw [hs1_out _ (Or.inr (by simp only [alphaTwoDeqBlkBase_eq]; omega))]
          exact hsMat p hp a ha r hr c hc,
        fun r hr hact ↦ ⟨(hsCols r hr hact).of_mem_eq (by omega) hi (by omega) fun addr h1 _ ↦
            hs1_out addr (Or.inr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)),
          by change Deq2DRowState _ _ _ _ _ _ _ _ _ _ (s1.mem _) (s1.mem _) s1.mem
             rw [(hs1zero r hr).1, (hs1zero r hr).2]; exact Deq2DRowState.empty⟩,
        ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
        (hs1Hi dqI (by decide) (by decide)).trans hsI,
        (hs1Hi dqM (by decide) (by decide)).trans hsM,
        (hs1Hi dqN (by decide) (by decide)).trans hsN,
        (hs1Hi dqVBase (by decide) (by decide)).trans hsVB,
        (hs1Hi dqWBase (by decide) (by decide)).trans hsWB,
        (hs1Hi dqExtra0 (by decide) (by decide)).trans hsT⟩
      have hsa_pot : alphaTwoColPot hdrBase m n σ sa.mem = alphaTwoColPot hdrBase m n σ s.mem ∧
          alphaTwoRowPot hdrBase σ sa.mem = 0 := by
        refine ⟨Finset.sum_congr rfl fun r _ ↦ colDeqPot_of_mem_eq fun addr h1 _ ↦
            hs1_out addr (Or.inr (by simp only [alphaTwoDeqBlkBase_eq] at h1; omega)),
          Finset.sum_eq_zero fun r hr ↦ ?_⟩
        rw [Finset.mem_range] at hr
        change s1.mem _ - s1.mem _ = 0; rw [(hs1zero r hr).1, (hs1zero r hr).2]
      obtain ⟨sb, T_in, hsb, hIsb, hstopJ, hpot_in⟩ := ExecWithin.loop_potential_retain
        (w := width) (cond := .lt dqJ dqN)
        (body := .seq alphaTwoDeqCellInitCode
          (.seq (.loop (.lt dqExtra1 dqFlag) alphaTwoDeqStepCode)
            (.seq alphaTwoDeqWriteCode (ram[ dqJ ← dqJ + dqOne ])))) InnerInv InnerPhi
        (fun t ⟨j, htJ, htInv⟩ hcj ↦ by
          have hj : j < n := by rw [Cond.holds_lt, htJ, htInv.2.2.2.2.2.2.2.2.1] at hcj; exact hcj
          obtain ⟨t', Tc, ht', ht'J, ht'Inv, hpotC⟩ :=
            exec_alphaTwoDeqCell hσ hi hj hva hleftV hrightV htJ htInv hFit
          change Tc + 16 * (alphaTwoColPot hdrBase m n σ t'.mem + alphaTwoRowPot hdrBase σ t'.mem) ≤
            278 * (σ * σ) + 50 +
              16 * (alphaTwoColPot hdrBase m n σ t.mem + alphaTwoRowPot hdrBase σ t.mem) at hpotC
          refine ⟨t', Tc, ht', ⟨j + 1, ht'J, ht'Inv⟩, by
            dsimp only [InnerPhi]; rw [ht'J, htJ]
            have hsub : n - j = (n - (j + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩) hI0
      rcases hIsb with ⟨jEnd, hsbJ, _, hsbAns, hsbRO, hsbMat, hsbState, hsbC, hsbI, hsbM, hsbN,
        hsbVB, hsbWB, hsbT⟩
      have hjEnd : jEnd = n := by rw [Cond.holds_lt, hsbJ, hsbN] at hstopJ; omega
      rw [hjEnd] at hsbAns hsbMat hsbState
      have hFi1 : Fits width (i + 1) := hFit.of_le (by
        have := hRO.hdv; simp only [alphaTwoDeqTotalSize_eq]; omega)
      have hincI : ExecWithin (B := .standard) width (ram[ dqI ← dqI + dqOne ]) sb
          (sb.set dqI (i + 1)) 1 := by wram_exec [hsbI, hsbC.hone]
      have hin_mul : (i + 1) * n = i * n + n := Nat.succ_mul i n
      refine ⟨sb.set dqI (i + 1), (7 * (σ * σ) + 12) + 1 + T_in + 1,
        (hs1.seq (hj0.seq (hsb.seq hincI))).mono (by omega),
        ⟨i + 1, rfl, by omega, by rw [hin_mul]; exact hsbAns, hsbRO,
          fun p hp a ha r hr c hc ↦ by
            change sb.mem _ = _; rw [hsbMat p hp a ha r hr c hc]
            exact if_congr (by omega) rfl rfl,
          fun r hr hact ↦ (hsbState r hr hact).1.nextRow, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
          hsbM, hsbN, hsbVB, hsbWB, hsbT⟩, by
            dsimp only [OuterPhi, InnerPhi] at hpot_in ⊢
            simp only [Data.set, Function.update_self]
            rw [hsbJ, hjEnd, Nat.sub_self, Nat.zero_mul, Nat.zero_add,
              show sa.regs dqJ = 0 from rfl, Nat.sub_zero, hsa_pot.1, hsa_pot.2,
              Nat.add_zero] at hpot_in
            rw [hsI]
            have hsub : m - i = (m - (i + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega⟩) hO0
  rcases hOy with ⟨iEnd, hyI, _, hyAns, _, _, _, _, hyM, _, _, _, _⟩
  have hiEnd : iEnd = m := by rw [Cond.holds_lt, hyI, hyM] at hstop; omega
  rw [hiEnd] at hyAns
  exact ⟨y, (hinit.seq hy).mono (by
    dsimp only [OuterPhi]; rw [show s0.regs dqI = 0 from rfl, Nat.sub_zero, hPot0]; omega), hyAns⟩

end Papers.arxiv_2304_05270
