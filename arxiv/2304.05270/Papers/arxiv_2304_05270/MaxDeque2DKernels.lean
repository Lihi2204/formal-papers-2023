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
public import Papers.arxiv_2304_05270.MaxDeque1D
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable 2D Sliding-Window Max-Deque Kernels on a Word-RAM

Provides the contiguous `3 * m * n + 5 * n` memory layout (`deq2DSize`), column/row deque state
invariants (`Deq2DColsState`, `Deq2DRowState`, `colDeqPot`), and amortized `O(1)` Word-RAM step
subroutines (`deq2DColStepCode`, `deq2DRowStepCode`) shared across Lemma 4 (`MaxDeque.lean`),
Theorem 2 (`LCS-1C`), Theorem 3 (`LCSSync.lean`), and Section 3.3 (`LCSAlpha.lean`).

## Main definitions

* `deq2DSize`: memory footprint `3 * m * n + 5 * n` of one 2D max-deque instance.
* `Deq2DColsState`, `colDeqPot`, `Deq2DRowState`: column/row deque invariants and potential.
* `deq2DColStepCode`, `deq2DRowStepCode`: amortized `O(1)` Word-RAM column and row update steps.

## Main results

* `deq2DColsState_zero_init`, `Deq2DColsState.nextRow`: zero initialization and row transition.
* `exec_deq2DColStep`, `exec_deq2DRowStep`: amortized `O(1)` Word-RAM execution certificates.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Contiguous `3 * m * n + 5 * n` 2D Max-Deque Layout & Invariants -/

/-- Memory footprint size `3 * m * n + 5 * n` of a single 2D max-deque block (holding `M`,
`n` column deques `colIdx`/`colVal`/`colHead`/`colTail`/`colMax`, and row deque `rowIdx`/`rowVal`).
-/
@[expose] public def deq2DSize (m n : ℕ) : ℕ := 3 * m * n + 5 * n

/-- Explicit formula for `deq2DSize m n`. -/
public theorem deq2DSize_eq (m n : ℕ) : deq2DSize m n = 3 * m * n + 5 * n := rfl

/-- Invariant of all `n` column deques and `colMax` entries inside a `deq2DSize m n` block at
`base` when scanning cell `(i, j)` in row-major order. -/
public def Deq2DColsState (base m n l₁ u₁ : ℕ) (M : ℕ → ℕ → ℕ) (i j : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  (∀ c < j,
    MonotoneDeq (fun r ↦ M r c) (i - u₁) (i + 1 - l₁)
      (mem (base + 3 * m * n + c)) (mem (base + 3 * m * n + n + c))
      (fun k ↦ mem (base + m * n + c * m + k))
      (fun k ↦ mem (base + 2 * m * n + c * m + k)) ∧
    mem (base + 3 * m * n + 2 * n + c) = windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁)) ∧
  (∀ c, j ≤ c → c < n →
    MonotoneDeq (fun r ↦ M r c) (if i = 0 then 0 else (i - 1) - u₁) (i - l₁)
      (mem (base + 3 * m * n + c)) (mem (base + 3 * m * n + n + c))
      (fun k ↦ mem (base + m * n + c * m + k))
      (fun k ↦ mem (base + 2 * m * n + c * m + k)))

/-- Total current size of all `n` column deques (the amortized potential across rows). -/
public def colDeqPot (base m n : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ c ∈ Finset.range n, (mem (base + 3 * m * n + n + c) - mem (base + 3 * m * n + c))

/-- Invariant of the row deque `(rHead, rTail, rowIdx, rowVal)` at cell `(i, j)`. -/
public def Deq2DRowState (base m n l₁ u₁ l₂ u₂ : ℕ) (M : ℕ → ℕ → ℕ)
    (i j rHead rTail : ℕ) (mem : ℕ → ℕ) : Prop :=
  MonotoneDeq (fun c ↦ windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁))
    (if j = 0 then 0 else (j - 1) - u₂) (j - l₂) rHead rTail
    (fun k ↦ mem (base + 3 * m * n + 3 * n + k))
    (fun k ↦ mem (base + 3 * m * n + 4 * n + k))

/-- Zero-initialized memory satisfies `Deq2DColsState` at `(0, 0)` with `colDeqPot = 0`. -/
public theorem deq2DColsState_zero_init {base m n l₁ u₁ : ℕ} {M : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hzero : ∀ k < deq2DSize m n, mem (base + k) = 0) :
    Deq2DColsState base m n l₁ u₁ M 0 0 mem ∧ colDeqPot base m n mem = 0 := by
  have hH : ∀ c < n, mem (base + 3 * m * n + c) = 0 := fun c hc ↦ by
    have : base + 3 * m * n + c = base + (3 * m * n + c) := by omega
    rw [this]; exact hzero _ (by unfold deq2DSize; omega)
  have hT : ∀ c < n, mem (base + 3 * m * n + n + c) = 0 := fun c hc ↦ by
    have : base + 3 * m * n + n + c = base + (3 * m * n + n + c) := by omega
    rw [this]; exact hzero _ (by unfold deq2DSize; omega)
  refine ⟨⟨fun _ hc ↦ by omega, fun c _ hc ↦ ?_⟩, ?_⟩
  · simp only [hH c hc, hT c hc, Nat.zero_sub, ↓reduceIte]
    exact MonotoneDeq.empty _ 0 _ _
  · unfold colDeqPot
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_range] at hc
    simp only [hH c hc, hT c hc, Nat.sub_self]

/-- Transitioning `Deq2DColsState` from end of row `i` (`j = n`) to start of row `i + 1` (`j = 0`).
-/
public theorem Deq2DColsState.nextRow {base m n l₁ u₁ : ℕ} {M : ℕ → ℕ → ℕ} {i : ℕ} {mem : ℕ → ℕ}
    (h : Deq2DColsState base m n l₁ u₁ M i n mem) :
    Deq2DColsState base m n l₁ u₁ M (i + 1) 0 mem := by
  refine ⟨fun _ hc ↦ by omega, fun c _ hc ↦ ?_⟩
  simpa using (h.1 c hc).1

/-- Reading `colMax[c]` from `Deq2DColsState` for any already-updated column `c < j`. -/
public theorem Deq2DColsState.colMax_eq {base m n l₁ u₁ : ℕ} {M : ℕ → ℕ → ℕ} {i j : ℕ}
    {mem : ℕ → ℕ} (h : Deq2DColsState base m n l₁ u₁ M i j mem) {c : ℕ} (hc : c < j) :
    mem (base + 3 * m * n + 2 * n + c) = windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁) :=
  (h.1 c hc).2

/-- Empty row deque `(rHead = 0, rTail = 0)` satisfies `Deq2DRowState` at `j = 0`. -/
public theorem Deq2DRowState.empty {base m n l₁ u₁ l₂ u₂ : ℕ} {M : ℕ → ℕ → ℕ} {i : ℕ}
    {mem : ℕ → ℕ} :
    Deq2DRowState base m n l₁ u₁ l₂ u₂ M i 0 0 0 mem := by
  simpa [Deq2DRowState] using MonotoneDeq.empty _ 0 _ _

/-- `Deq2DColsState` is preserved when memory agrees on `[base + m * n, base + 3 * m * n + 3 * n)`.
-/
public theorem Deq2DColsState.of_mem_eq {base m n l₁ u₁ : ℕ} {M : ℕ → ℕ → ℕ} {i j : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hl₁ : 1 ≤ l₁) (hi : i < m) (hj : j ≤ n)
    (h : Deq2DColsState base m n l₁ u₁ M i j mem₁)
    (heq : ∀ a, base + m * n ≤ a → a < base + 3 * m * n + 3 * n → mem₂ a = mem₁ a) :
    Deq2DColsState base m n l₁ u₁ M i j mem₂ := by
  have h2mn : 2 * m * n = m * n + m * n := by ring
  have h3mn : 3 * m * n = m * n + m * n + m * n := by ring
  have hcm : ∀ c < n, c * m + m ≤ m * n := fun c hc ↦ by
    have h1 : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right m hc
    have h2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
    have h3 : n * m = m * n := Nat.mul_comm n m
    omega
  refine ⟨fun c hc ↦ ?_, fun c hc1 hc2 ↦ ?_⟩
  · have hcn : c < n := by omega
    have hcm' := hcm c hcn
    obtain ⟨hD, hMax⟩ := h.1 c hc
    rw [heq _ (by omega) (by omega), heq _ (by omega) (by omega), heq _ (by omega) (by omega)]
    refine ⟨hD.congr (fun _ _ _ ↦ rfl) (fun k _ hk2 ↦ heq _ (by omega) (by have := hD.htp; omega))
      (fun k _ hk2 ↦ heq _ (by omega) (by have := hD.htp; omega)), hMax⟩
  · have hcm' := hcm c hc2
    have hD := h.2 c hc1 hc2
    rw [heq _ (by omega) (by omega), heq _ (by omega) (by omega)]
    exact hD.congr (fun _ _ _ ↦ rfl) (fun k _ hk2 ↦ heq _ (by omega) (by have := hD.htp; omega))
      (fun k _ hk2 ↦ heq _ (by omega) (by have := hD.htp; omega))

/-- `colDeqPot` is preserved when memory agrees on `[base + 3 * m * n, base + 3 * m * n + 2 * n)`.
-/
public theorem colDeqPot_of_mem_eq {base m n : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ a, base + 3 * m * n ≤ a → a < base + 3 * m * n + 2 * n → mem₂ a = mem₁ a) :
    colDeqPot base m n mem₂ = colDeqPot base m n mem₁ := by
  unfold colDeqPot
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  rw [heq _ (by omega) (by omega), heq _ (by omega) (by omega)]

/-- `Deq2DRowState` is preserved when memory agrees on
`[base + 3 * m * n + 3 * n, base + 3 * m * n + 5 * n)`. -/
public theorem Deq2DRowState.of_mem_eq {base m n l₁ u₁ l₂ u₂ : ℕ} {M : ℕ → ℕ → ℕ}
    {i j rHead rTail : ℕ} {mem₁ mem₂ : ℕ → ℕ} (hl₂ : 1 ≤ l₂) (hj : j ≤ n)
    (h : Deq2DRowState base m n l₁ u₁ l₂ u₂ M i j rHead rTail mem₁)
    (heq : ∀ a, base + 3 * m * n + 3 * n ≤ a → a < base + 3 * m * n + 5 * n → mem₂ a = mem₁ a) :
    Deq2DRowState base m n l₁ u₁ l₂ u₂ M i j rHead rTail mem₂ :=
  h.congr (fun _ _ _ ↦ rfl)
    (fun k _ hk2 ↦ heq _ (by omega) (by have := h.htp; omega))
    (fun k _ hk2 ↦ heq _ (by omega) (by have := h.htp; omega))

/-- Updating a single column's `tail - head` changes `colDeqPot` by the exact delta. -/
private theorem colDeqPot_update {base m n j oldH oldT newH newT : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hj : j < n)
    (h1H : mem₁ (base + 3 * m * n + j) = oldH) (h1T : mem₁ (base + 3 * m * n + n + j) = oldT)
    (h2H : mem₂ (base + 3 * m * n + j) = newH) (h2T : mem₂ (base + 3 * m * n + n + j) = newT)
    (hother : ∀ c < n, c ≠ j →
      mem₂ (base + 3 * m * n + c) = mem₁ (base + 3 * m * n + c) ∧
      mem₂ (base + 3 * m * n + n + c) = mem₁ (base + 3 * m * n + n + c)) :
    colDeqPot base m n mem₂ + (oldT - oldH) = colDeqPot base m n mem₁ + (newT - newH) := by
  unfold colDeqPot
  have hmem : j ∈ Finset.range n := Finset.mem_range.mpr hj
  have hs1 := (Finset.add_sum_erase (Finset.range n)
    (fun c ↦ mem₁ (base + 3 * m * n + n + c) - mem₁ (base + 3 * m * n + c)) hmem).symm
  have hs2 := (Finset.add_sum_erase (Finset.range n)
    (fun c ↦ mem₂ (base + 3 * m * n + n + c) - mem₂ (base + 3 * m * n + c)) hmem).symm
  have hrest : ∑ c ∈ (Finset.range n).erase j,
      (mem₂ (base + 3 * m * n + n + c) - mem₂ (base + 3 * m * n + c)) =
      ∑ c ∈ (Finset.range n).erase j,
      (mem₁ (base + 3 * m * n + n + c) - mem₁ (base + 3 * m * n + c)) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hne, hcr⟩ := Finset.mem_erase.mp hc
    obtain ⟨hH, hT⟩ := hother c (Finset.mem_range.mp hcr) hne
    rw [hH, hT]
  rw [hs1, hs2, hrest, h1H, h1T, h2H, h2T]
  omega

/-! ## Word-RAM 2D Column & Row Step Subroutines -/

/-- Standard-basis Word-RAM subroutine updating column deque `j` at row `i` and storing its
front maximum into `colMax[j]`. -/
public def deq2DColStepCode : Code .standard 30 :=
  .seq (ram[
      dqS2 ← dqM * dqN;
      dqS0 ← dqJ * dqM;
      dqIdxBase ← dqBase + dqS2;
      dqIdxBase ← dqIdxBase + dqS0;
      dqValBase ← dqIdxBase + dqS2;
      dqS1 ← dqS2 + dqS2;
      dqS1 ← dqS1 + dqS2;
      dqS1 ← dqBase + dqS1;
      dqS0 ← dqS1 + dqJ;
      dqHead ← *dqS0;
      dqS0 ← dqS0 + dqN;
      dqTail ← *dqS0 ])
    (.seq (.branch (.lt dqI dqL1)
        (ram[ dqS0 ← dqZero ])
        (.seq (ram[ dqKey ← dqI - dqU1 ])
          (.seq deqEvictCode
            (.seq (ram[
                dqKey ← dqI - dqL1;
                dqS0 ← dqKey * dqN;
                dqS0 ← dqS0 + dqJ;
                dqS0 ← dqBase + dqS0;
                dqVal ← *dqS0 ])
              (.seq deqPushCode
                (ram[
                  dqS2 ← dqM * dqN;
                  dqS1 ← dqS2 + dqS2;
                  dqS1 ← dqS1 + dqS2;
                  dqS1 ← dqBase + dqS1;
                  dqS0 ← dqS1 + dqJ;
                  *dqS0 ← dqHead;
                  dqS0 ← dqS0 + dqN;
                  *dqS0 ← dqTail ]))))))
      (.seq deqFrontCode
        (ram[
          dqS2 ← dqM * dqN;
          dqS1 ← dqS2 + dqS2;
          dqS1 ← dqS1 + dqS2;
          dqS1 ← dqBase + dqS1;
          dqS0 ← dqS1 + dqN;
          dqS0 ← dqS0 + dqN;
          dqS0 ← dqS0 + dqJ;
          *dqS0 ← dqRes ])))

/-- Standard-basis Word-RAM subroutine updating the row deque at `(i, j)` and computing
`rectWindowMax M l₁ u₁ l₂ u₂ i j` into `dqRes`. -/
public def deq2DRowStepCode : Code .standard 30 :=
  .seq (ram[
      dqS2 ← dqM * dqN;
      dqS1 ← dqS2 + dqS2;
      dqS1 ← dqS1 + dqS2;
      dqS1 ← dqBase + dqS1;
      dqS0 ← dqN + dqN;
      dqS0 ← dqS0 + dqN;
      dqIdxBase ← dqS1 + dqS0;
      dqValBase ← dqIdxBase + dqN;
      dqHead ← dqRHead;
      dqTail ← dqRTail ])
    (.seq (.branch (.lt dqJ dqL2)
        (ram[ dqS0 ← dqZero ])
        (.seq (ram[ dqKey ← dqJ - dqU2 ])
          (.seq deqEvictCode
            (.seq (ram[
                dqKey ← dqJ - dqL2;
                dqS0 ← dqIdxBase - dqN;
                dqS0 ← dqS0 + dqKey;
                dqVal ← *dqS0 ])
              (.seq deqPushCode
                (ram[ dqRHead ← dqHead; dqRTail ← dqTail ]))))))
      deqFrontCode)

/-- Helper: setup prefix of `deq2DColStepCode` with opaque output state `s0`. -/
private theorem exec_colStepPre {base m n j head0 tail0 w : ℕ} {x : Data 30}
    (hm : 1 ≤ m) (hj : j < n) (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hJ : x.regs dqJ = j)
    (hHmem : x.mem (base + 3 * m * n + j) = head0)
    (hTmem : x.mem (base + 3 * m * n + n + j) = tail0)
    (hFit : Fits w (base + deq2DSize m n + 8)) (_hFitH : Fits w head0) (_hFitT : Fits w tail0) :
    ∃ s0, ExecWithin w (ram[
        dqS2 ← dqM * dqN; dqS0 ← dqJ * dqM;
        dqIdxBase ← dqBase + dqS2; dqIdxBase ← dqIdxBase + dqS0;
        dqValBase ← dqIdxBase + dqS2;
        dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2; dqS1 ← dqBase + dqS1;
        dqS0 ← dqS1 + dqJ; dqHead ← *dqS0;
        dqS0 ← dqS0 + dqN; dqTail ← *dqS0 ]) x s0 12 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqIdxBase = base + m * n + j * m ∧
      s0.regs dqValBase = base + 2 * m * n + j * m ∧
      s0.regs dqHead = head0 ∧ s0.regs dqTail = tail0 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → s0.regs r = x.regs r) := by
  have h3mn : m * n + m * n + m * n = 3 * m * n := by ring
  have hjm : j * m + m ≤ m * n := by
    have h1 : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
    nlinarith
  have hH' : x.mem (base + (m * n + m * n + m * n) + j) = head0 := by rw [h3mn]; exact hHmem
  have hT' : x.mem (base + (m * n + m * n + m * n) + j + n) = tail0 := by
    have : base + (m * n + m * n + m * n) + j + n = base + 3 * m * n + n + j := by omega
    rw [this]; exact hTmem
  have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
    simpa [deq2DSize, Nat.add_assoc] using hFit
  have hpre : ExecWithin w (ram[
      dqS2 ← dqM * dqN; dqS0 ← dqJ * dqM;
      dqIdxBase ← dqBase + dqS2; dqIdxBase ← dqIdxBase + dqS0;
      dqValBase ← dqIdxBase + dqS2;
      dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2; dqS1 ← dqBase + dqS1;
      dqS0 ← dqS1 + dqJ; dqHead ← *dqS0;
      dqS0 ← dqS0 + dqN; dqTail ← *dqS0 ]) x
      ((((((((((((x.set dqS2 (m * n)).set dqS0 (j * m)).set dqIdxBase (base + m * n)).set
        dqIdxBase (base + m * n + j * m)).set dqValBase (base + m * n + j * m + m * n)).set
        dqS1 (m * n + m * n)).set dqS1 (m * n + m * n + m * n)).set
        dqS1 (base + (m * n + m * n + m * n))).set
        dqS0 (base + (m * n + m * n + m * n) + j)).set dqHead head0).set
        dqS0 (base + (m * n + m * n + m * n) + j + n)).set dqTail tail0) 12 := by
    wram_exec [hM, hN, hJ, hBase, hH', hT']
  refine ⟨_, hpre, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl,
    (by change base + m * n + j * m + m * n = base + 2 * m * n + j * m; ring), rfl, rfl,
    fun r hr ↦ ?_⟩
  have h1 : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
  have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h3 : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
  have h4 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
  have h5 : r ≠ dqValBase := Fin.ne_of_val_ne (by change r.1 ≠ 4; omega)
  have h6 : r ≠ dqIdxBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
  have h7 : r ≠ dqS2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
  simp [Data.set, h1, h2, h3, h4, h5, h6, h7]

/-- Helper: storing updated `(head1, tail1)` into `colHead[j], colTail[j]` with opaque output. -/
private theorem exec_colStepStoreHT {base m n j head1 tail1 w : ℕ} {x : Data 30}
    (hj : j < n) (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hJ : x.regs dqJ = j) (hH : x.regs dqHead = head1) (hT : x.regs dqTail = tail1)
    (hFit : Fits w (base + deq2DSize m n + 8)) (_hFitH : Fits w head1) (_hFitT : Fits w tail1) :
    ∃ s1, ExecWithin w (ram[
        dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
        dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqJ; *dqS0 ← dqHead;
        dqS0 ← dqS0 + dqN; *dqS0 ← dqTail ]) x s1 8 ∧
      s1.mem = Function.update (Function.update x.mem (base + 3 * m * n + j) head1)
        (base + 3 * m * n + n + j) tail1 ∧
      DeqConstEnv s1 ∧ s1.regs dqIdxBase = x.regs dqIdxBase ∧
      s1.regs dqValBase = x.regs dqValBase ∧
      s1.regs dqHead = head1 ∧ s1.regs dqTail = tail1 ∧
      (∀ r : Fin 30, 14 ≤ r.1 → s1.regs r = x.regs r) := by
  have h3mn : m * n + m * n + m * n = 3 * m * n := by ring
  have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
    simpa [deq2DSize, Nat.add_assoc] using hFit
  have hst : ExecWithin w (ram[
      dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
      dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqJ; *dqS0 ← dqHead;
      dqS0 ← dqS0 + dqN; *dqS0 ← dqTail ]) x
      ((((((((x.set dqS2 (m * n)).set dqS1 (m * n + m * n)).set
        dqS1 (m * n + m * n + m * n)).set dqS1 (base + (m * n + m * n + m * n))).set
        dqS0 (base + (m * n + m * n + m * n) + j)).write
        (base + (m * n + m * n + m * n) + j) head1).set
        dqS0 (base + (m * n + m * n + m * n) + j + n)).write
        (base + (m * n + m * n + m * n) + j + n) tail1) 8 := by
    wram_exec [hM, hN, hBase, hJ, hH, hT]
  have haddrH : base + (m * n + m * n + m * n) + j = base + 3 * m * n + j := by omega
  have haddrT : base + (m * n + m * n + m * n) + j + n = base + 3 * m * n + n + j := by omega
  refine ⟨_, hst, (by
      change Function.update (Function.update x.mem _ head1) _ tail1 = _
      rw [haddrT, haddrH]),
    ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, hH, hT, fun r hr ↦ ?_⟩
  have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h2 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
  have h3 : r ≠ dqS2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
  simp [Data.set, Data.write, h1, h2, h3]

/-- Helper: storing `colMax[j] := val` with opaque output. -/
private theorem exec_colStepStoreMax {base m n j val w : ℕ} {x : Data 30}
    (hj : j < n) (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hJ : x.regs dqJ = j) (hRes : x.regs dqRes = val)
    (hFit : Fits w (base + deq2DSize m n + 8)) (_hFitV : Fits w val) :
    ∃ y, ExecWithin w (ram[
        dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
        dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqN; dqS0 ← dqS0 + dqN;
        dqS0 ← dqS0 + dqJ; *dqS0 ← dqRes ]) x y 8 ∧
      y.mem = Function.update x.mem (base + 3 * m * n + 2 * n + j) val ∧
      DeqConstEnv y ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = x.regs r) := by
  have h3mn : m * n + m * n + m * n = 3 * m * n := by ring
  have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
    simpa [deq2DSize, Nat.add_assoc] using hFit
  have hwr : ExecWithin w (ram[
      dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
      dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqN; dqS0 ← dqS0 + dqN;
      dqS0 ← dqS0 + dqJ; *dqS0 ← dqRes ]) x
      ((((((((x.set dqS2 (m * n)).set dqS1 (m * n + m * n)).set
        dqS1 (m * n + m * n + m * n)).set dqS1 (base + (m * n + m * n + m * n))).set
        dqS0 (base + (m * n + m * n + m * n) + n)).set
        dqS0 (base + (m * n + m * n + m * n) + n + n)).set
        dqS0 (base + (m * n + m * n + m * n) + n + n + j)).write
        (base + (m * n + m * n + m * n) + n + n + j) val) 8 := by
    wram_exec [hM, hN, hBase, hJ, hRes]
  have haddr : base + (m * n + m * n + m * n) + n + n + j = base + 3 * m * n + 2 * n + j := by
    omega
  refine ⟨_, hwr, (by change Function.update x.mem _ val = _; rw [haddr]),
    ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr ↦ ?_⟩
  have h1 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h2 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
  have h3 : r ≠ dqS2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
  simp [Data.set, Data.write, h1, h2, h3]

/-- Amortized `O(1)` Word-RAM execution certificate for `deq2DColStepCode`: updates column `j`
for row `i`, modifies only `Block.mk (base + m * n) (2 * m * n + 3 * n)`, preserves all caller
registers `14..29` and constants, and satisfies
`T + 16 * colDeqPot(after) ≤ 16 * colDeqPot(before) + 100`. -/
public theorem exec_deq2DColStep {base m n l₁ u₁ i j w : ℕ} {M : ℕ → ℕ → ℕ} {x : Data 30}
    (hl₁ : 1 ≤ l₁) (hlu₁ : l₁ ≤ u₁) (hi : i < m) (hj : j < n)
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hL1 : x.regs dqL1 = l₁) (hU1 : x.regs dqU1 = u₁)
    (hI : x.regs dqI = i) (hJ : x.regs dqJ = j)
    (hMat : ∀ r < i, M r j = x.mem (base + r * n + j))
    (hCols : Deq2DColsState base m n l₁ u₁ M i j x.mem)
    (hFit : Fits w (base + deq2DSize m n + 8))
    (hFitM : ∀ r < i, Fits w (M r j)) :
    ∃ y T, ExecWithin w deq2DColStepCode x y T ∧
      T + 16 * colDeqPot base m n y.mem ≤ 16 * colDeqPot base m n x.mem + 100 ∧
      Deq2DColsState base m n l₁ u₁ M i (j + 1) y.mem ∧
      Modifies (Block.mk (base + m * n) (2 * m * n + 3 * n)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = x.regs r) := by
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_le_mn : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
  have h2mn_eq : 2 * m * n = m * n + m * n := by ring
  have h3mn_eq : 3 * m * n = m * n + m * n + m * n := by ring
  have hjm : j * m + m ≤ m * n := by
    have h1 : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
    nlinarith
  have hColJ := hCols.2 j le_rfl hj
  set head0 := x.mem (base + 3 * m * n + j)
  set tail0 := x.mem (base + 3 * m * n + n + j)
  have hFitH0 : Fits w head0 := hFit.of_le (by
    have := hColJ.hht; have := hColJ.htp; unfold deq2DSize; omega)
  have hFitT0 : Fits w tail0 := hFit.of_le (by
    have := hColJ.htp; unfold deq2DSize; omega)
  obtain ⟨s0, hpre, hs0mem, hs0C, hs0IB, hs0VB, hs0H, hs0T, hs0Hi⟩ :=
    exec_colStepPre hm1 hj hC hBase hM hN hJ rfl rfl hFit hFitH0 hFitT0
  have hmid : ∃ s1 T_mid, ExecWithin w
      (.branch (.lt dqI dqL1)
        (ram[ dqS0 ← dqZero ])
        (.seq (ram[ dqKey ← dqI - dqU1 ])
          (.seq deqEvictCode
            (.seq (ram[
                dqKey ← dqI - dqL1; dqS0 ← dqKey * dqN; dqS0 ← dqS0 + dqJ;
                dqS0 ← dqBase + dqS0; dqVal ← *dqS0 ])
              (.seq deqPushCode
                (ram[
                  dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
                  dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqJ; *dqS0 ← dqHead;
                  dqS0 ← dqS0 + dqN; *dqS0 ← dqTail ])))))) s0 s1 T_mid ∧
      T_mid + 16 * colDeqPot base m n s1.mem ≤ 16 * colDeqPot base m n x.mem + 76 ∧
      MonotoneDeq (fun r ↦ M r j) (i - u₁) (i + 1 - l₁)
        (s1.regs dqHead) (s1.regs dqTail)
        (fun k ↦ s1.mem (base + m * n + j * m + k))
        (fun k ↦ s1.mem (base + 2 * m * n + j * m + k)) ∧
      s1.mem (base + 3 * m * n + j) = s1.regs dqHead ∧
      s1.mem (base + 3 * m * n + n + j) = s1.regs dqTail ∧
      (∀ c < j, s1.mem (base + 3 * m * n + 2 * n + c) = x.mem (base + 3 * m * n + 2 * n + c)) ∧
      (∀ c < n, c ≠ j →
        s1.mem (base + 3 * m * n + c) = x.mem (base + 3 * m * n + c) ∧
        s1.mem (base + 3 * m * n + n + c) = x.mem (base + 3 * m * n + n + c) ∧
        (∀ k < m, s1.mem (base + m * n + c * m + k) = x.mem (base + m * n + c * m + k) ∧
                  s1.mem (base + 2 * m * n + c * m + k) = x.mem (base + 2 * m * n + c * m + k))) ∧
      Modifies (Block.mk (base + m * n) (2 * m * n + 3 * n)).footprint x.mem s1.mem ∧
      DeqConstEnv s1 ∧ s1.regs dqIdxBase = base + m * n + j * m ∧
      s1.regs dqValBase = base + 2 * m * n + j * m ∧
      (∀ r : Fin 30, 14 ≤ r.1 → s1.regs r = x.regs r) := by
    by_cases hlt : i < l₁
    · have hc : (Cond.lt dqI dqL1).Holds s0 := by
        rw [Cond.holds_lt, hs0Hi _ (by decide), hs0Hi _ (by decide), hI, hL1]; exact hlt
      have hnoop : ExecWithin (B := .standard) w (ram[ dqS0 ← dqZero ]) s0 (s0.set dqS0 0) 1 := by
        wram_exec [hs0C.hzero]
      let s1 := s0.set dqS0 0
      have hDeq1 : MonotoneDeq (fun r ↦ M r j) (i - u₁) (i + 1 - l₁) head0 tail0
          (fun k ↦ x.mem (base + m * n + j * m + k))
          (fun k ↦ x.mem (base + 2 * m * n + j * m + k)) := by
        have h1 : i - u₁ = 0 := by omega
        have h2 : i + 1 - l₁ = 0 := by omega
        have h3 : i - l₁ = 0 := by omega
        have hht := hColJ.hht
        have htp := hColJ.htp
        rw [h3] at htp
        have hh0 : head0 = 0 := by omega
        have ht0 : tail0 = 0 := by omega
        rw [h1, h2, hh0, ht0]; exact MonotoneDeq.empty _ 0 _ _
      have hs1mem : s1.mem = x.mem := hs0mem
      refine ⟨s1, 2, (ExecWithin.branch_pos hc hnoop).mono (by omega), by rw [hs1mem]; omega,
        (by
          rw [hs1mem]
          change MonotoneDeq _ _ _ (s0.regs dqHead) (s0.regs dqTail) _ _
          rw [hs0H, hs0T]; exact hDeq1),
        (by rw [hs1mem]; change head0 = s0.regs dqHead; exact hs0H.symm),
        (by rw [hs1mem]; change tail0 = s0.regs dqTail; exact hs0T.symm),
        fun _ _ ↦ by rw [hs1mem], fun _ _ _ ↦ ⟨by rw [hs1mem], by rw [hs1mem],
          fun _ _ ↦ ⟨by rw [hs1mem], by rw [hs1mem]⟩⟩,
        (by rw [hs1mem]; exact fun _ _ ↦ rfl), ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, hs0IB, hs0VB,
        fun r hr ↦ by
          have hr0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          change (s0.set dqS0 0).regs r = x.regs r
          simp only [Data.set, Function.update_of_ne hr0]; exact hs0Hi r hr⟩
    · have hc : ¬(Cond.lt dqI dqL1).Holds s0 := by
        rw [Cond.holds_lt, hs0Hi _ (by decide), hs0Hi _ (by decide), hI, hL1]; exact hlt
      have hk1 : ExecWithin w (ram[ dqKey ← dqI - dqU1 ]) s0 (s0.set dqKey (i - u₁)) 1 := by
        have hFi : Fits w i := hFit.of_le (by unfold deq2DSize; omega)
        wram_exec [show s0.regs dqI = i from (hs0Hi _ (by decide)).trans hI,
          show s0.regs dqU1 = u₁ from (hs0Hi _ (by decide)).trans hU1]
      let sa := s0.set dqKey (i - u₁)
      have hsaC : DeqConstEnv sa := ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩
      have hsaHi : ∀ r : Fin 30, 14 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
        have hrK : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
        change (s0.set dqKey _).regs r = x.regs r
        simp only [Data.set, Function.update_of_ne hrK]; exact hs0Hi r hr
      have hmin_le : (if i = 0 then 0 else i - 1 - u₁) ≤ i - u₁ := by split_ifs <;> omega
      obtain ⟨sb, T_ev, hsb, hpot_ev, hsbmem, hDeq_ev, hsbC, hsbIB, hsbVB, hsbT, hsbHi⟩ :=
        exec_deqEvict (x := sa) (a := fun r ↦ M r j) (idxBase := base + m * n + j * m)
          (valBase := base + 2 * m * n + j * m) (minIdx := if i = 0 then 0 else i - 1 - u₁)
          (minIdx' := i - u₁) (pushed := i - l₁) (head := head0) (tail := tail0)
          hsaC hs0IB hs0VB hs0H hs0T rfl hmin_le
          (by rw [show sa.mem = x.mem from hs0mem]; exact hColJ)
          (hFit.of_le (by have := hColJ.htp; unfold deq2DSize; omega))
      have hsbmem' : sb.mem = x.mem := hsbmem.trans hs0mem
      set head1 := sb.regs dqHead with hh1_eq
      have hril : i - l₁ < i := by omega
      have hlt_mn : (i - l₁) * n + j < m * n := matIdx_lt (by omega) hj
      have hMval : sb.mem (base + ((i - l₁) * n + j)) = M (i - l₁) j := by
        rw [← Nat.add_assoc, hsbmem']; exact (hMat (i - l₁) hril).symm
      have hFitMv : Fits w (M (i - l₁) j) := hFitM (i - l₁) hril
      have hldM_ex : ∃ sc, ExecWithin w (ram[
          dqKey ← dqI - dqL1; dqS0 ← dqKey * dqN; dqS0 ← dqS0 + dqJ;
          dqS0 ← dqBase + dqS0; dqVal ← *dqS0 ]) sb sc 5 ∧
          sc.mem = sb.mem ∧ DeqConstEnv sc ∧
          sc.regs dqIdxBase = base + m * n + j * m ∧
          sc.regs dqValBase = base + 2 * m * n + j * m ∧
          sc.regs dqHead = head1 ∧ sc.regs dqTail = tail0 ∧
          sc.regs dqKey = i - l₁ ∧ sc.regs dqVal = M (i - l₁) j ∧
          (∀ r : Fin 30, 14 ≤ r.1 → sc.regs r = x.regs r) := by
        have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
          simpa [deq2DSize, Nat.add_assoc] using hFit
        have hld : ExecWithin w (ram[
            dqKey ← dqI - dqL1; dqS0 ← dqKey * dqN; dqS0 ← dqS0 + dqJ;
            dqS0 ← dqBase + dqS0; dqVal ← *dqS0 ]) sb
            (((((sb.set dqKey (i - l₁)).set dqS0 ((i - l₁) * n)).set dqS0 ((i - l₁) * n + j)).set
              dqS0 (base + ((i - l₁) * n + j))).set dqVal (M (i - l₁) j)) 5 := by
          wram_exec [show sb.regs dqI =
            i from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hI),
            show sb.regs dqL1 =
              l₁ from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hL1),
            show sb.regs dqN = n from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hN),
            show sb.regs dqJ = j from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hJ),
            show sb.regs dqBase =
              base from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hBase),
            hMval]
        refine ⟨_, hld, rfl, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, hsbIB, hsbVB, hh1_eq.symm,
          hsbT, rfl, rfl, fun r hr ↦ ?_⟩
        have h1 : r ≠ dqVal := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
        have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        have h3 : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
        exact (hsbHi r hr).trans (hsaHi r hr)
      obtain ⟨sc, hldM, hscmem, hscC, hscIB, hscVB, hscH, hscT, hscKey, hscVal, hscHi⟩ := hldM_ex
      have hdisj_col : base + m * n + j * m + m ≤ base + 2 * m * n + j * m := by omega
      obtain ⟨sd, T_pu, hsd, hpot_pu, hDeq_pu, hMod_pu, hsdC, hsdIB, hsdVB, hsdH, hsdHi⟩ :=
        exec_deqPush (x := sc) (a := fun r ↦ M r j) (idxBase := base + m * n + j * m)
          (valBase := base + 2 * m * n + j * m) (cap := m) (minIdx := i - u₁)
          (pushed := i - l₁) (head := head1) (tail := tail0)
          hscC hscIB hscVB hscH hscT hscKey hscVal (by omega) (by omega)
          (Or.inl hdisj_col) (by rw [hscmem]; exact hDeq_ev)
          (hFit.of_le (by unfold deq2DSize; omega))
          (fun s hs ↦ hFitM s (by omega))
      set tail1 := sd.regs dqTail with ht1_eq
      have hFitH1 : Fits w head1 := hFit.of_le (by
        have := hDeq_pu.hht; have := hDeq_pu.htp; unfold deq2DSize; omega)
      have hFitT1 : Fits w tail1 := hFit.of_le (by
        have := hDeq_pu.htp; unfold deq2DSize; omega)
      obtain ⟨s1, hstore, hs1mem_eq, hs1C, hs1IB, hs1VB, hs1H, hs1T, hs1Hi⟩ :=
        exec_colStepStoreHT hj hsdC
          ((hsdHi _ (by decide)).trans ((hscHi _ (by decide)).trans hBase))
          ((hsdHi _ (by decide)).trans ((hscHi _ (by decide)).trans hM))
          ((hsdHi _ (by decide)).trans ((hscHi _ (by decide)).trans hN))
          ((hsdHi _ (by decide)).trans ((hscHi _ (by decide)).trans hJ))
          hsdH ht1_eq.symm hFit hFitH1 hFitT1
      have hMod_sd : Modifies ((Block.mk (base + m * n + j * m) m).footprint ∪
          (Block.mk (base + 2 * m * n + j * m) m).footprint) x.mem sd.mem := by
        rw [← hsbmem', ← hscmem]; exact hMod_pu
      have hMod_s1 : Modifies (Block.mk (base + m * n) (2 * m * n +
        3 * n)).footprint x.mem s1.mem := by
        intro addr hnot
        rw [hs1mem_eq]
        have hnot' : ¬(base + m * n ≤ addr ∧ addr < base + m * n + (2 * m * n + 3 * n)) := by
          simpa only [Block.mem_footprint, Block.Owns] using hnot
        have hneT : addr ≠ base + 3 * m * n + n + j := fun h ↦ hnot' (by omega)
        have hneH : addr ≠ base + 3 * m * n + j := fun h ↦ hnot' (by omega)
        rw [Function.update_of_ne hneT, Function.update_of_ne hneH]
        refine hMod_sd addr fun hu ↦ hnot' ?_
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hs1Hmem : s1.mem (base + 3 * m * n + j) = head1 := by
        rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_self]
      have hs1Tmem : s1.mem (base + 3 * m * n + n + j) = tail1 := by
        rw [hs1mem_eq, Function.update_self]
      have hother : ∀ c < n, c ≠ j →
          s1.mem (base + 3 * m * n + c) = x.mem (base + 3 * m * n + c) ∧
          s1.mem (base + 3 * m * n + n + c) = x.mem (base + 3 * m * n + n + c) ∧
          (∀ k < m, s1.mem (base + m * n + c * m + k) = x.mem (base + m * n + c * m + k) ∧
                    s1.mem (base + 2 * m * n + c * m + k) =
                      x.mem (base + 2 * m * n + c * m + k)) := by
        intro c hc hne
        have hcm : c * m + m ≤ m * n := by
          have h1 : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right m hc
          have h2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
          have h3 : n * m = m * n := Nat.mul_comm n m
          omega
        have h1 : s1.mem (base + 3 * m * n + c) = x.mem (base + 3 * m * n + c) := by
          rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          refine hMod_sd _ fun hu ↦ ?_
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
          rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        have h2 : s1.mem (base + 3 * m * n + n + c) = x.mem (base + 3 * m * n + n + c) := by
          rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          refine hMod_sd _ fun hu ↦ ?_
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
          rcases hu with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> omega
        refine ⟨h1, h2, fun k hk ↦ ⟨?_, ?_⟩⟩
        · rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          refine hMod_sd _ fun hu ↦ ?_
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
          rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have hlt1 : (c + 1) * m ≤ j * m := Nat.mul_le_mul_right m hlt'
              have hlt2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
              omega
            · have hgt1 : (j + 1) * m ≤ c * m := Nat.mul_le_mul_right m hgt'
              have hgt2 : (j + 1) * m = j * m + m := Nat.succ_mul j m
              omega
          · omega
        · rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          refine hMod_sd _ fun hu ↦ ?_
          simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
          rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · omega
          · rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have hlt1 : (c + 1) * m ≤ j * m := Nat.mul_le_mul_right m hlt'
              have hlt2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
              omega
            · have hgt1 : (j + 1) * m ≤ c * m := Nat.mul_le_mul_right m hgt'
              have hgt2 : (j + 1) * m = j * m + m := Nat.succ_mul j m
              omega
      have hcolMax_pres : ∀ c < j,
          s1.mem (base + 3 * m * n + 2 * n + c) = x.mem (base + 3 * m * n + 2 * n + c) := by
        intro c hc
        rw [hs1mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        refine hMod_sd _ fun hu ↦ ?_
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu
        rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hpot_delta := colDeqPot_update hj rfl rfl hs1Hmem hs1Tmem
        (fun c hc hne ↦ ⟨(hother c hc hne).1, (hother c hc hne).2.1⟩)
      have hbr : ExecWithin w
          (.branch (.lt dqI dqL1)
            (ram[ dqS0 ← dqZero ])
            (.seq (ram[ dqKey ← dqI - dqU1 ])
              (.seq deqEvictCode
                (.seq (ram[
                    dqKey ← dqI - dqL1; dqS0 ← dqKey * dqN; dqS0 ← dqS0 + dqJ;
                    dqS0 ← dqBase + dqS0; dqVal ← *dqS0 ])
                  (.seq deqPushCode
                    (ram[
                      dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2;
                      dqS1 ← dqBase + dqS1; dqS0 ← dqS1 + dqJ; *dqS0 ← dqHead;
                      dqS0 ← dqS0 + dqN; *dqS0 ← dqTail ])))))) s0 s1
          (2 + (1 + T_ev + 5 + T_pu + 8)) :=
        (ExecWithin.branch_neg hc (hk1.seq (hsb.seq (hldM.seq (hsd.seq hstore))))).mono (by omega)
      have hDeq_s1 : MonotoneDeq (fun r ↦ M r j) (i - u₁) (i + 1 - l₁) head1 tail1
          (fun k ↦ s1.mem (base + m * n + j * m + k))
          (fun k ↦ s1.mem (base + 2 * m * n + j * m + k)) := by
        have heq_p : i - l₁ + 1 = i + 1 - l₁ := by omega
        rw [← heq_p]
        refine hDeq_pu.congr (fun _ _ _ ↦ rfl) (fun k _ hk2 ↦ ?_) (fun k _ hk2 ↦ ?_)
        · rw [hs1mem_eq, Function.update_of_ne (by have := hDeq_pu.htp; omega),
            Function.update_of_ne (by have := hDeq_pu.htp; omega)]
        · rw [hs1mem_eq, Function.update_of_ne (by have := hDeq_pu.htp; omega),
            Function.update_of_ne (by have := hDeq_pu.htp; omega)]
      refine ⟨s1, 2 + (1 + T_ev + 5 + T_pu + 8), hbr, by omega,
        by rw [hs1H, hs1T]; exact hDeq_s1,
        by rw [hs1H]; exact hs1Hmem, by rw [hs1T]; exact hs1Tmem,
        hcolMax_pres, hother, hMod_s1, hs1C, hs1IB.trans hsdIB, hs1VB.trans hsdVB,
        fun r hr ↦ (hs1Hi r hr).trans ((hsdHi r hr).trans (hscHi r hr))⟩
  obtain ⟨s1, T_mid, hs1, hpot_mid, hDeq1, hs1Hmem, hs1Tmem, hcolMax_pres, hother, hMod1,
    hs1C, hs1IB, hs1VB, hs1Hi⟩ := hmid
  obtain ⟨s2, hs2, hs2mem, hs2Res, hs2Regs⟩ := exec_deqFront (x := s1) hs1VB rfl rfl hDeq1
    (hFit.of_le (by have := hDeq1.htp; unfold deq2DSize; omega))
    (fun hlt ↦ by
      obtain ⟨_, hm2, hveq⟩ := hDeq1.hmem (s1.regs dqHead) le_rfl hlt
      rw [hveq]; exact hFitM _ (by omega))
  have hFitRes : Fits w (windowMax1D (fun r ↦ M r j) (i - u₁) (i + 1 - l₁)) := by
    by_cases hlt : s1.regs dqHead < s1.regs dqTail
    · rw [← hDeq1.front_eq, ite_eq_left hlt]
      obtain ⟨_, hm2, hveq⟩ := hDeq1.hmem (s1.regs dqHead) le_rfl hlt
      rw [hveq]; exact hFitM _ (by omega)
    · rw [← hDeq1.front_eq, ite_eq_right hlt]; exact hFit.of_le (Nat.zero_le _)
  have hs2C : DeqConstEnv s2 :=
    ⟨(hs2Regs _ (by decide) (by decide)).trans hs1C.hzero,
     (hs2Regs _ (by decide) (by decide)).trans hs1C.hone,
     (hs2Regs _ (by decide) (by decide)).trans hs1C.htwo⟩
  obtain ⟨y, hwrMax, hymem_s2, hyC, hyHi⟩ := exec_colStepStoreMax hj hs2C
    ((hs2Regs _ (by decide) (by decide)).trans ((hs1Hi _ (by decide)).trans hBase))
    ((hs2Regs _ (by decide) (by decide)).trans ((hs1Hi _ (by decide)).trans hM))
    ((hs2Regs _ (by decide) (by decide)).trans ((hs1Hi _ (by decide)).trans hN))
    ((hs2Regs _ (by decide) (by decide)).trans ((hs1Hi _ (by decide)).trans hJ))
    hs2Res hFit hFitRes
  have hymem_eq : y.mem = Function.update s1.mem (base + 3 * m * n + 2 * n + j)
      (windowMax1D (fun r ↦ M r j) (i - u₁) (i + 1 - l₁)) := by
    rw [hymem_s2, hs2mem]
  have hpot_y : colDeqPot base m n y.mem = colDeqPot base m n s1.mem := by
    unfold colDeqPot
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_range] at hc
    rw [hymem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hMod_y : Modifies (Block.mk (base + m * n) (2 * m * n + 3 * n)).footprint x.mem y.mem := by
    intro addr hnot
    have hnot' : ¬(base + m * n ≤ addr ∧ addr < base + m * n + (2 * m * n + 3 * n)) := by
      simpa only [Block.mem_footprint, Block.Owns] using hnot
    rw [hymem_eq, Function.update_of_ne (fun h ↦ hnot' (by omega))]
    exact hMod1 addr hnot
  have hCols_y : Deq2DColsState base m n l₁ u₁ M i (j + 1) y.mem := by
    refine ⟨fun c hc ↦ ?_, fun c hc1 hc2 ↦ ?_⟩
    · by_cases hcj : c = j
      · subst hcj
        refine ⟨?_, by rw [hymem_eq, Function.update_self]⟩
        rw [hymem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hs1Hmem, hs1Tmem]
        exact hDeq1.congr (fun _ _ _ ↦ rfl)
          (fun k _ hk2 ↦ Function.update_of_ne (by have := hDeq1.htp; omega) _ _)
          (fun k _ hk2 ↦ Function.update_of_ne (by have := hDeq1.htp; omega) _ _)
      · have hclt : c < j := by omega
        have hcm : c * m + m ≤ m * n := by
          have h1 : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
          have h2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
          have h3 : n * m = m * n := Nat.mul_comm n m
          omega
        obtain ⟨hDc, hMc⟩ := hCols.1 c hclt
        obtain ⟨hH, hT, hArr⟩ := hother c (by omega) hcj
        refine ⟨?_, ?_⟩
        · rw [hymem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hH, hT]
          exact hDc.congr (fun _ _ _ ↦ rfl)
            (fun k _ hk2 ↦ by
              rw [Function.update_of_ne (by have := hDc.htp; omega)]
              exact (hArr k (by have := hDc.htp; omega)).1)
            (fun k _ hk2 ↦ by
              rw [Function.update_of_ne (by have := hDc.htp; omega)]
              exact (hArr k (by have := hDc.htp; omega)).2)
        · rw [hymem_eq, Function.update_of_ne (by omega), hcolMax_pres c hclt, hMc]
    · have hne : c ≠ j := by omega
      have hcm : c * m + m ≤ m * n := by
        have h1 : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right m hc2
        have h2 : (c + 1) * m = c * m + m := Nat.succ_mul c m
        have h3 : n * m = m * n := Nat.mul_comm n m
        omega
      have hDc := hCols.2 c (by omega) hc2
      obtain ⟨hH, hT, hArr⟩ := hother c hc2 hne
      rw [hymem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hH, hT]
      exact hDc.congr (fun _ _ _ ↦ rfl)
        (fun k _ hk2 ↦ by
          rw [Function.update_of_ne (by have := hDc.htp; omega)]
          exact (hArr k (by have := hDc.htp; omega)).1)
        (fun k _ hk2 ↦ by
          rw [Function.update_of_ne (by have := hDc.htp; omega)]
          exact (hArr k (by have := hDc.htp; omega)).2)
  refine ⟨y, 12 + T_mid + 4 + 8, (hpre.seq (hs1.seq (hs2.seq hwrMax))).mono (by omega),
    by rw [hpot_y]; omega, hCols_y, hMod_y, hyC, fun r hr ↦ ?_⟩
  have h1 : r ≠ dqRes := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
  have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  rw [hyHi r hr, hs2Regs r h1 h2, hs1Hi r hr]

/-- Helper: setup prefix of `deq2DRowStepCode` with opaque output state `s0`. -/
private theorem exec_rowStepPre {base m n rHead rTail w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hRH : x.regs dqRHead = rHead) (hRT : x.regs dqRTail = rTail)
    (hFit : Fits w (base + deq2DSize m n + 8)) (_hFitRH : Fits w rHead) (_hFitRT : Fits w rTail) :
    ∃ s0, ExecWithin w (ram[
        dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2; dqS1 ← dqBase + dqS1;
        dqS0 ← dqN + dqN; dqS0 ← dqS0 + dqN;
        dqIdxBase ← dqS1 + dqS0; dqValBase ← dqIdxBase + dqN;
        dqHead ← dqRHead; dqTail ← dqRTail ]) x s0 10 ∧
      s0.mem = x.mem ∧ DeqConstEnv s0 ∧
      s0.regs dqIdxBase = base + 3 * m * n + 3 * n ∧
      s0.regs dqValBase = base + 3 * m * n + 4 * n ∧
      s0.regs dqHead = rHead ∧ s0.regs dqTail = rTail ∧
      (∀ r : Fin 30, 14 ≤ r.1 → s0.regs r = x.regs r) := by
  have h3mn : m * n + m * n + m * n = 3 * m * n := by ring
  have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
    simpa [deq2DSize, Nat.add_assoc] using hFit
  have hpre : ExecWithin w (ram[
      dqS2 ← dqM * dqN; dqS1 ← dqS2 + dqS2; dqS1 ← dqS1 + dqS2; dqS1 ← dqBase + dqS1;
      dqS0 ← dqN + dqN; dqS0 ← dqS0 + dqN;
      dqIdxBase ← dqS1 + dqS0; dqValBase ← dqIdxBase + dqN;
      dqHead ← dqRHead; dqTail ← dqRTail ]) x
      ((((((((((x.set dqS2 (m * n)).set dqS1 (m * n + m * n)).set
        dqS1 (m * n + m * n + m * n)).set dqS1 (base + (m * n + m * n + m * n))).set
        dqS0 (n + n)).set dqS0 (n + n + n)).set
        dqIdxBase (base + (m * n + m * n + m * n) + (n + n + n))).set
        dqValBase (base + (m * n + m * n + m * n) + (n + n + n) + n)).set
        dqHead rHead).set dqTail rTail) 10 := by
    wram_exec [hM, hN, hBase, hRH, hRT]
  refine ⟨_, hpre, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
    by change base + (m * n + m * n + m * n) + (n + n + n) = _; omega,
    by change base + (m * n + m * n + m * n) + (n + n + n) + n = _; omega,
    rfl, rfl, fun r hr ↦ ?_⟩
  have h1 : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
  have h2 : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
  have h3 : r ≠ dqValBase := Fin.ne_of_val_ne (by change r.1 ≠ 4; omega)
  have h4 : r ≠ dqIdxBase := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
  have h5 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h6 : r ≠ dqS1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
  have h7 : r ≠ dqS2 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
  simp [Data.set, h1, h2, h3, h4, h5, h6, h7]

/-- Amortized `O(1)` Word-RAM execution certificate for `deq2DRowStepCode`: updates the row deque
for `(i, j)`, modifies only `Block.mk (base + 3 * m * n + 3 * n) (2 * n)`, outputs
`rectWindowMax M l₁ u₁ l₂ u₂ i j` in `dqRes`, updates `(dqRHead, dqRTail)`, preserves all other
caller registers `14..29` and constants, and satisfies
`T + 16 * (rTail' - rHead') ≤ 16 * (rTail - rHead) + 80`. -/
public theorem exec_deq2DRowStep {base m n l₁ u₁ l₂ u₂ i j rHead rTail w : ℕ} {M : ℕ → ℕ → ℕ}
    {x : Data 30}
    (hl₂ : 1 ≤ l₂) (hlu₂ : l₂ ≤ u₂) (_hi : i < m) (hj : j < n)
    (hC : DeqConstEnv x)
    (hBase : x.regs dqBase = base) (hM : x.regs dqM = m) (hN : x.regs dqN = n)
    (hL2 : x.regs dqL2 = l₂) (hU2 : x.regs dqU2 = u₂) (hJ : x.regs dqJ = j)
    (hRH : x.regs dqRHead = rHead) (hRT : x.regs dqRTail = rTail)
    (hColMax : ∀ c < j, x.mem (base + 3 * m * n + 2 * n + c) =
      windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁))
    (hRow : Deq2DRowState base m n l₁ u₁ l₂ u₂ M i j rHead rTail x.mem)
    (hFit : Fits w (base + deq2DSize m n + 8))
    (hFitCM : ∀ c < j, Fits w (windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁))) :
    ∃ y T, ExecWithin w deq2DRowStepCode x y T ∧
      T + 16 * (y.regs dqRTail - y.regs dqRHead) ≤ 16 * (rTail - rHead) + 80 ∧
      y.regs dqRes = rectWindowMax M l₁ u₁ l₂ u₂ i j ∧
      Deq2DRowState base m n l₁ u₁ l₂ u₂ M i (j + 1) (y.regs dqRHead) (y.regs dqRTail) y.mem ∧
      Modifies (Block.mk (base + 3 * m * n + 3 * n) (2 * n)).footprint x.mem y.mem ∧
      DeqConstEnv y ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqRHead → r ≠ dqRTail → y.regs r = x.regs r) := by
  let colMaxFn : ℕ → ℕ := fun c ↦ windowMax1D (fun r ↦ M r c) (i - u₁) (i + 1 - l₁)
  have hFitRH : Fits w rHead := hFit.of_le (by
    have := hRow.hht; have := hRow.htp; unfold deq2DSize; omega)
  have hFitRT : Fits w rTail := hFit.of_le (by
    have := hRow.htp; unfold deq2DSize; omega)
  obtain ⟨s0, hpre, hs0mem, hs0C, hs0IB, hs0VB, hs0H, hs0T, hs0Hi⟩ :=
    exec_rowStepPre hC hBase hM hN hRH hRT hFit hFitRH hFitRT
  have hmid : ∃ s1 T_mid, ExecWithin w
      (.branch (.lt dqJ dqL2)
        (ram[ dqS0 ← dqZero ])
        (.seq (ram[ dqKey ← dqJ - dqU2 ])
          (.seq deqEvictCode
            (.seq (ram[
                dqKey ← dqJ - dqL2; dqS0 ← dqIdxBase - dqN;
                dqS0 ← dqS0 + dqKey; dqVal ← *dqS0 ])
              (.seq deqPushCode
                (ram[ dqRHead ← dqHead; dqRTail ← dqTail ])))))) s0 s1 T_mid ∧
      T_mid + 16 * (s1.regs dqRTail - s1.regs dqRHead) ≤ 16 * (rTail - rHead) + 64 ∧
      s1.regs dqHead = s1.regs dqRHead ∧ s1.regs dqTail = s1.regs dqRTail ∧
      MonotoneDeq colMaxFn (j - u₂) (j + 1 - l₂)
        (s1.regs dqHead) (s1.regs dqTail)
        (fun k ↦ s1.mem (base + 3 * m * n + 3 * n + k))
        (fun k ↦ s1.mem (base + 3 * m * n + 4 * n + k)) ∧
      Modifies (Block.mk (base + 3 * m * n + 3 * n) (2 * n)).footprint x.mem s1.mem ∧
      DeqConstEnv s1 ∧ s1.regs dqValBase = base + 3 * m * n + 4 * n ∧
      (∀ r : Fin 30, 14 ≤ r.1 → r ≠ dqRHead → r ≠ dqRTail → s1.regs r = x.regs r) := by
    by_cases hlt : j < l₂
    · have hc : (Cond.lt dqJ dqL2).Holds s0 := by
        rw [Cond.holds_lt, hs0Hi _ (by decide), hs0Hi _ (by decide), hJ, hL2]; exact hlt
      have hnoop : ExecWithin (B := .standard) w (ram[ dqS0 ← dqZero ]) s0 (s0.set dqS0 0) 1 := by
        wram_exec [hs0C.hzero]
      let s1 := s0.set dqS0 0
      have hs1mem : s1.mem = x.mem := hs0mem
      have hDeq1 : MonotoneDeq colMaxFn (j - u₂) (j + 1 - l₂) rHead rTail
          (fun k ↦ x.mem (base + 3 * m * n + 3 * n + k))
          (fun k ↦ x.mem (base + 3 * m * n + 4 * n + k)) := by
        have h1 : j - u₂ = 0 := by omega
        have h2 : j + 1 - l₂ = 0 := by omega
        have h3 : j - l₂ = 0 := by omega
        have hht := hRow.hht
        have htp := hRow.htp
        rw [h3] at htp
        have hr0 : rHead = 0 := by omega
        have rt0 : rTail = 0 := by omega
        rw [h1, h2, hr0, rt0]; exact MonotoneDeq.empty _ 0 _ _
      have hs1RH : s1.regs dqRHead = rHead := (hs0Hi _ (by decide)).trans hRH
      have hs1RT : s1.regs dqRTail = rTail := (hs0Hi _ (by decide)).trans hRT
      refine ⟨s1, 2, (ExecWithin.branch_pos hc hnoop).mono (by omega),
        (by rw [hs1RH, hs1RT]; omega),
        (by rw [hs1RH]; exact hs0H), (by rw [hs1RT]; exact hs0T),
        (by
          rw [hs1mem]
          change MonotoneDeq _ _ _ (s0.regs dqHead) (s0.regs dqTail) _ _
          rw [hs0H, hs0T]; exact hDeq1),
        (by rw [hs1mem]; exact fun _ _ ↦ rfl), ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩, hs0VB,
        fun r hr _ _ ↦ by
          have h0 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          change (s0.set dqS0 0).regs r = x.regs r
          simp only [Data.set, Function.update_of_ne h0]; exact hs0Hi r hr⟩
    · have hc : ¬(Cond.lt dqJ dqL2).Holds s0 := by
        rw [Cond.holds_lt, hs0Hi _ (by decide), hs0Hi _ (by decide), hJ, hL2]; exact hlt
      have hk1 : ExecWithin w (ram[ dqKey ← dqJ - dqU2 ]) s0 (s0.set dqKey (j - u₂)) 1 := by
        have hFj : Fits w j := hFit.of_le (by unfold deq2DSize; omega)
        wram_exec [show s0.regs dqJ = j from (hs0Hi _ (by decide)).trans hJ,
          show s0.regs dqU2 = u₂ from (hs0Hi _ (by decide)).trans hU2]
      let sa := s0.set dqKey (j - u₂)
      have hsaC : DeqConstEnv sa := ⟨hs0C.hzero, hs0C.hone, hs0C.htwo⟩
      have hsaHi : ∀ r : Fin 30, 14 ≤ r.1 → sa.regs r = x.regs r := fun r hr ↦ by
        have hrK : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
        change (s0.set dqKey _).regs r = x.regs r
        simp only [Data.set, Function.update_of_ne hrK]; exact hs0Hi r hr
      have hmin_le : (if j = 0 then 0 else j - 1 - u₂) ≤ j - u₂ := by split_ifs <;> omega
      obtain ⟨sb, T_ev, hsb, hpot_ev, hsbmem, hDeq_ev, hsbC, hsbIB, hsbVB, hsbT, hsbHi⟩ :=
        exec_deqEvict (x := sa) (a := colMaxFn) (idxBase := base + 3 * m * n + 3 * n)
          (valBase := base + 3 * m * n + 4 * n) (minIdx := if j = 0 then 0 else j - 1 - u₂)
          (minIdx' := j - u₂) (pushed := j - l₂) (head := rHead) (tail := rTail)
          hsaC hs0IB hs0VB hs0H hs0T rfl hmin_le
          (by rw [show sa.mem = x.mem from hs0mem]; exact hRow)
          (hFit.of_le (by have := hRow.htp; unfold deq2DSize; omega))
      have hsbmem' : sb.mem = x.mem := hsbmem.trans hs0mem
      set head1 := sb.regs dqHead with hh1_eq
      have hjl : j - l₂ < j := by omega
      have hCMval : sb.mem (base + 3 * m * n + 3 * n - n + (j - l₂)) = colMaxFn (j - l₂) := by
        have haddr : base + 3 * m * n + 3 * n - n + (j - l₂) =
            base + 3 * m * n + 2 * n + (j - l₂) := by omega
        rw [haddr, hsbmem']; exact hColMax (j - l₂) hjl
      have hFitC : Fits w (colMaxFn (j - l₂)) := hFitCM (j - l₂) hjl
      have hldC_ex : ∃ sc, ExecWithin w (ram[
          dqKey ← dqJ - dqL2; dqS0 ← dqIdxBase - dqN;
          dqS0 ← dqS0 + dqKey; dqVal ← *dqS0 ]) sb sc 4 ∧
          sc.mem = sb.mem ∧ DeqConstEnv sc ∧
          sc.regs dqIdxBase = base + 3 * m * n + 3 * n ∧
          sc.regs dqValBase = base + 3 * m * n + 4 * n ∧
          sc.regs dqHead = head1 ∧ sc.regs dqTail = rTail ∧
          sc.regs dqKey = j - l₂ ∧ sc.regs dqVal = colMaxFn (j - l₂) ∧
          (∀ r : Fin 30, 14 ≤ r.1 → sc.regs r = x.regs r) := by
        have hFit3 : Fits w (base + 3 * m * n + 5 * n + 8) := by
          simpa [deq2DSize, Nat.add_assoc] using hFit
        have hld : ExecWithin w (ram[
            dqKey ← dqJ - dqL2; dqS0 ← dqIdxBase - dqN; dqS0 ← dqS0 + dqKey; dqVal ← *dqS0 ]) sb
            ((((sb.set dqKey (j - l₂)).set dqS0 (base + 3 * m * n + 3 * n - n)).set
              dqS0 (base + 3 * m * n + 3 * n - n + (j - l₂))).set dqVal (colMaxFn (j - l₂))) 4 := by
          wram_exec [show sb.regs dqJ =
            j from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hJ),
            show sb.regs dqL2 =
              l₂ from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hL2),
            hsbIB, show sb.regs dqN =
              n from (hsbHi _ (by decide)).trans ((hsaHi _ (by decide)).trans hN),
            hCMval]
        refine ⟨_, hld, rfl, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, hsbIB, hsbVB, hh1_eq.symm,
          hsbT, rfl, rfl, fun r hr ↦ ?_⟩
        have h1 : r ≠ dqVal := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
        have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
        have h3 : r ≠ dqKey := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
        simp only [Data.set, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
        exact (hsbHi r hr).trans (hsaHi r hr)
      obtain ⟨sc, hldC, hscmem, hscC, hscIB, hscVB, hscH, hscT, hscKey, hscVal, hscHi⟩ := hldC_ex
      obtain ⟨sd, T_pu, hsd, hpot_pu, hDeq_pu, hMod_pu, hsdC, hsdIB, hsdVB, hsdH, hsdHi⟩ :=
        exec_deqPush (x := sc) (a := colMaxFn) (idxBase := base + 3 * m * n + 3 * n)
          (valBase := base + 3 * m * n + 4 * n) (cap := n) (minIdx := j - u₂)
          (pushed := j - l₂) (head := head1) (tail := rTail)
          hscC hscIB hscVB hscH hscT hscKey hscVal (by omega) (by omega)
          (Or.inl (by omega)) (by rw [hscmem]; exact hDeq_ev)
          (hFit.of_le (by unfold deq2DSize; omega))
          (fun s hs ↦ hFitCM s (by omega))
      set tail1 := sd.regs dqTail with ht1_eq
      have hFitH1 : Fits w head1 := hFit.of_le (by
        have := hDeq_pu.hht; have := hDeq_pu.htp; unfold deq2DSize; omega)
      have hFitT1 : Fits w tail1 := hFit.of_le (by
        have := hDeq_pu.htp; unfold deq2DSize; omega)
      have hsave : ExecWithin (B := .standard) w (ram[ dqRHead ← dqHead; dqRTail ← dqTail ]) sd
          ((sd.set dqRHead head1).set dqRTail tail1) 2 := by
        wram_exec [hsdH, ← ht1_eq]
      let s1 := (sd.set dqRHead head1).set dqRTail tail1
      have hMod_s1 : Modifies (Block.mk (base + 3 * m * n +
        3 * n) (2 * n)).footprint x.mem s1.mem := by
        intro addr hnot
        have hmem_sd : s1.mem = sd.mem := rfl
        rw [hmem_sd]
        have hMod_sd : Modifies ((Block.mk (base + 3 * m * n + 3 * n) n).footprint ∪
            (Block.mk (base + 3 * m * n + 4 * n) n).footprint) x.mem sd.mem := by
          rw [← hsbmem', ← hscmem]; exact hMod_pu
        refine hMod_sd addr fun hu ↦ hnot ?_
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hbr : ExecWithin w
          (.branch (.lt dqJ dqL2)
            (ram[ dqS0 ← dqZero ])
            (.seq (ram[ dqKey ← dqJ - dqU2 ])
              (.seq deqEvictCode
                (.seq (ram[
                    dqKey ← dqJ - dqL2; dqS0 ← dqIdxBase - dqN;
                    dqS0 ← dqS0 + dqKey; dqVal ← *dqS0 ])
                  (.seq deqPushCode
                    (ram[ dqRHead ← dqHead; dqRTail ← dqTail ])))))) s0 s1
          (2 + (1 + T_ev + 4 + T_pu + 2)) :=
        (ExecWithin.branch_neg hc (hk1.seq (hsb.seq (hldC.seq (hsd.seq hsave))))).mono (by omega)
      have heq_p : j - l₂ + 1 = j + 1 - l₂ := by omega
      refine ⟨s1, 2 + (1 + T_ev + 4 + T_pu + 2), hbr, by change _ + 16 * (tail1 - head1) ≤ _; omega,
        hsdH, ht1_eq.symm, (by
          change MonotoneDeq _ _ _ (sd.regs dqHead) (sd.regs dqTail) _ _
          rw [hsdH, ← ht1_eq, ← heq_p]; exact hDeq_pu), hMod_s1,
        ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩, hsdVB, fun r hr hrH hrT ↦ ?_⟩
      have hs1_eq : s1.regs r = sd.regs r := by simp [s1, Data.set, hrH, hrT]
      rw [hs1_eq, hsdHi r hr, hscHi r hr]
  obtain ⟨s1, T_mid, hs1, hpot_mid, hs1H, hs1T, hDeq1, hMod1, hs1C, hs1VB, hs1Hi⟩ := hmid
  obtain ⟨y, hy, hymem, hyRes, hyRegs⟩ := exec_deqFront (x := s1) hs1VB rfl rfl hDeq1
    (hFit.of_le (by have := hDeq1.htp; unfold deq2DSize; omega))
    (fun hlt ↦ by
      obtain ⟨_, hm2, hveq⟩ := hDeq1.hmem (s1.regs dqHead) le_rfl hlt
      rw [hveq]; exact hFitCM _ (by omega))
  refine ⟨y, 10 + T_mid + 4, (hpre.seq (hs1.seq hy)).mono (by omega), ?_, hyRes, ?_, ?_,
    ⟨(hyRegs _ (by decide) (by decide)).trans hs1C.hzero,
     (hyRegs _ (by decide) (by decide)).trans hs1C.hone,
     (hyRegs _ (by decide) (by decide)).trans hs1C.htwo⟩,
    fun r hr hrH hrT ↦ ?_⟩
  · rw [hyRegs dqRTail (by decide) (by decide), hyRegs dqRHead (by decide) (by decide)]
    omega
  · rw [hymem, hyRegs dqRHead (by decide) (by decide), hyRegs dqRTail (by decide) (by decide),
      ← hs1H, ← hs1T]
    simpa [Deq2DRowState, colMaxFn] using hDeq1
  · rw [hymem]; exact hMod1
  · have h1 : r ≠ dqRes := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
    have h2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
    rw [hyRegs r h1 h2, hs1Hi r hr hrH hrT]

end Papers.arxiv_2304_05270
