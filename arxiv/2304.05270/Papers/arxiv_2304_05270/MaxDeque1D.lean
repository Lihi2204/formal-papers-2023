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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Reusable 1D Monotonic Max-Deque Engine on a Word-RAM

Provides the pure specification and amortized `O(1)` Word-RAM subroutines (`deqPushCode`,
`deqEvictCode`, `deqFrontCode`) for monotonic maximum queues used across Lemma 4 (`lem:maxdeq`),
Theorem 2 (`LCS-1C`), Theorem 3 (`LCS-O(1)C-SYNC`), and Section 3.3 (`LCS-ΣR`, `LCS-ΣL`,
`LCS-Σ`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `windowMax1D`, `rectWindowMax`: exact 1D and 2D sliding-window maxima.
* `MonotoneDeq`: structural invariant of a monotonic max-deque stored in arrays `(idx, val)`
  with pointers `(head, tail)`.
* `dqZero` .. `dqExtra1`: 30-register Word-RAM calling convention (`0..13` deque interface,
  `14..29` caller-preserved registers).
* `deqPushCode`, `deqEvictCode`, `deqFrontCode`: standard-basis Word-RAM deque operations.

## Main results

* `MonotoneDeq.empty`, `MonotoneDeq.front_eq`, `MonotoneDeq.evict`, `MonotoneDeq.push`:
  algebraic soundness of the monotonic max-deque operations.
* `exec_deqPush`, `exec_deqEvict`, `exec_deqFront`: amortized `O(1)` Word-RAM certificates
  via `ExecWithin.loop_potential_retain` with potential `16 * (tail - head)`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Pure 1D and 2D Sliding-Window Maxima -/

/-- Exact 1D sliding-window maximum `max { a s | lo ≤ s < hi }` (`0` if `hi ≤ lo`). -/
@[expose] public def windowMax1D (a : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  (Finset.Ico lo hi).sup a

/-- Exact 2D sliding-window maximum over `[i - u₁, i - l₁] × [j - u₂, j - l₂]` (`0` if empty). -/
@[expose] public def rectWindowMax (M : ℕ → ℕ → ℕ) (l₁ u₁ l₂ u₂ i j : ℕ) : ℕ :=
  (Finset.Ico (j - u₂) (j + 1 - l₂)).sup fun c ↦
    (Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r ↦ M r c

/-- Characterization of `windowMax1D` as a finite supremum over `[lo, hi)`. -/
public theorem windowMax1D_eq (a : ℕ → ℕ) (lo hi : ℕ) :
    windowMax1D a lo hi = (Finset.Ico lo hi).sup a := rfl

/-- Characterization of `rectWindowMax` as an iterated supremum over `[j - u₂, j + 1 - l₂)` and
`[i - u₁, i + 1 - l₁)`. -/
public theorem rectWindowMax_eq (M : ℕ → ℕ → ℕ) (l₁ u₁ l₂ u₂ i j : ℕ) :
    rectWindowMax M l₁ u₁ l₂ u₂ i j =
      (Finset.Ico (j - u₂) (j + 1 - l₂)).sup fun c ↦
        (Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r ↦ M r c := rfl

/-- `windowMax1D a lo hi = 0` when `hi ≤ lo`. -/
public theorem windowMax1D_of_le {a : ℕ → ℕ} {lo hi : ℕ} (h : hi ≤ lo) :
    windowMax1D a lo hi = 0 := by
  simp [windowMax1D, Finset.Ico_eq_empty_of_le h]

/-- Upper-bound characterization of `rectWindowMax`. -/
public theorem rectWindowMax_le_iff {M : ℕ → ℕ → ℕ} {l₁ u₁ l₂ u₂ i j B : ℕ}
    (_hl₁ : 1 ≤ l₁) (hlu₁ : l₁ ≤ u₁) (_hl₂ : 1 ≤ l₂) (_hlu₂ : l₂ ≤ u₂) :
    rectWindowMax M l₁ u₁ l₂ u₂ i j ≤ B ↔
      ∀ r c, r + l₁ ≤ i → i ≤ r + u₁ → c + l₂ ≤ j → j ≤ c + u₂ → M r c ≤ B := by
  simp only [rectWindowMax, Finset.sup_le_iff, Finset.mem_Ico]
  constructor
  · intro h r c hr1 hr2 hc1 hc2
    exact h c ⟨by omega, by omega⟩ r ⟨by omega, by omega⟩
  · intro h c ⟨hc1, hc2⟩ r ⟨hr1, hr2⟩
    exact h r c (by omega) (by omega) (by omega) (by omega)

/-- Lower-bound witness for `rectWindowMax`. -/
public theorem le_rectWindowMax {M : ℕ → ℕ → ℕ} {l₁ u₁ l₂ u₂ i j r c : ℕ}
    (hr1 : r + l₁ ≤ i) (hr2 : i ≤ r + u₁) (hc1 : c + l₂ ≤ j) (hc2 : j ≤ c + u₂) :
    M r c ≤ rectWindowMax M l₁ u₁ l₂ u₂ i j := by
  have h1 : M r c ≤ (Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r' ↦ M r' c :=
    Finset.le_sup (f := fun r' ↦ M r' c) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have h2 : ((Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r' ↦ M r' c) ≤
      rectWindowMax M l₁ u₁ l₂ u₂ i j :=
    Finset.le_sup (f := fun c' ↦ (Finset.Ico (i - u₁) (i + 1 - l₁)).sup fun r' ↦ M r' c')
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  exact h1.trans h2

/-- If `rectWindowMax M l₁ u₁ l₂ u₂ i j > 0`, some in-window cell achieves it. -/
public theorem exists_eq_rectWindowMax {M : ℕ → ℕ → ℕ} {l₁ u₁ l₂ u₂ i j : ℕ}
    (_hl₁ : 1 ≤ l₁) (hlu₁ : l₁ ≤ u₁) (_hl₂ : 1 ≤ l₂) (hlu₂ : l₂ ≤ u₂)
    (hpos : 0 < rectWindowMax M l₁ u₁ l₂ u₂ i j) :
    ∃ r c, r + l₁ ≤ i ∧ i ≤ r + u₁ ∧ c + l₂ ≤ j ∧ j ≤ c + u₂ ∧
      M r c = rectWindowMax M l₁ u₁ l₂ u₂ i j := by
  set J := Finset.Ico (j - u₂) (j + 1 - l₂)
  set I := Finset.Ico (i - u₁) (i + 1 - l₁)
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : rectWindowMax M l₁ u₁ l₂ u₂ i j = 0 := by simp [rectWindowMax, J, hemp]
    omega
  obtain ⟨c, hcJ, hcMax⟩ := Finset.exists_mem_eq_sup J hJne (fun c' ↦ I.sup fun r' ↦ M r' c')
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : rectWindowMax M l₁ u₁ l₂ u₂ i j = 0 := by
      change J.sup (fun c' ↦ I.sup fun r' ↦ M r' c') = 0
      rw [hcMax, hemp]; simp
    omega
  obtain ⟨r, hrI, hrMax⟩ := Finset.exists_mem_eq_sup I hIne (fun r' ↦ M r' c)
  rw [Finset.mem_Ico] at hcJ hrI
  refine ⟨r, c, by omega, by omega, by omega, by omega, ?_⟩
  change M r c = J.sup (fun c' ↦ I.sup fun r' ↦ M r' c')
  rw [hcMax, hrMax]

/-! ## Pure Monotonic Max-Deque Invariant -/

/-- Structural invariant of a monotonic max-deque over sequence `a` for window `[minIdx, pushed)`,
represented by index array `idx`, value array `val`, and active slice `[head, tail)`. -/
public structure MonotoneDeq (a : ℕ → ℕ) (minIdx pushed head tail : ℕ)
    (idx val : ℕ → ℕ) : Prop where
  /-- Active slice is well-ordered. -/
  hht : head ≤ tail
  /-- Total slots used never exceeds the number of pushed items. -/
  htp : tail ≤ pushed
  /-- Every active entry lies in `[minIdx, pushed)` and stores its true sequence value. -/
  hmem : ∀ k, head ≤ k → k < tail → minIdx ≤ idx k ∧ idx k < pushed ∧ val k = a (idx k)
  /-- Active entries have strictly increasing indices and strictly decreasing values. -/
  hmono : ∀ k₁ k₂, head ≤ k₁ → k₁ < k₂ → k₂ < tail → idx k₁ < idx k₂ ∧ val k₂ < val k₁
  /-- Every element in `[minIdx, pushed)` is dominated by some active entry at or to its right. -/
  hdom : ∀ s, minIdx ≤ s → s < pushed → ∃ k, head ≤ k ∧ k < tail ∧ s ≤ idx k ∧ a s ≤ val k

/-- An empty deque (`head = tail = 0`) satisfies `MonotoneDeq a minIdx 0 0 0 idx val`. -/
public theorem MonotoneDeq.empty (a : ℕ → ℕ) (minIdx : ℕ) (idx val : ℕ → ℕ) :
    MonotoneDeq a minIdx 0 0 0 idx val where
  hht := le_rfl
  htp := le_rfl
  hmem := fun _ h1 h2 ↦ by omega
  hmono := fun _ _ h1 h2 h3 ↦ by omega
  hdom := fun _ _ h2 ↦ by omega

/-- Agreement on the active slice `[head, tail)` preserves `MonotoneDeq`. -/
public theorem MonotoneDeq.congr {a b : ℕ → ℕ} {minIdx pushed head tail : ℕ}
    {idx val idx' val' : ℕ → ℕ} (h : MonotoneDeq a minIdx pushed head tail idx val)
    (hab : ∀ s, minIdx ≤ s → s < pushed → a s = b s)
    (hidx : ∀ k, head ≤ k → k < tail → idx' k = idx k)
    (hval : ∀ k, head ≤ k → k < tail → val' k = val k) :
    MonotoneDeq b minIdx pushed head tail idx' val' where
  hht := h.hht
  htp := h.htp
  hmem := fun k h1 h2 ↦ by
    obtain ⟨hm1, hm2, hveq⟩ := h.hmem k h1 h2
    rw [hidx k h1 h2, hval k h1 h2, hveq, hab _ hm1 hm2]
    exact ⟨hm1, hm2, rfl⟩
  hmono := fun k₁ k₂ h1 h2 h3 ↦ by
    rw [hidx k₁ h1 (by omega), hidx k₂ (by omega) h3,
        hval k₁ h1 (by omega), hval k₂ (by omega) h3]
    exact h.hmono k₁ k₂ h1 h2 h3
  hdom := fun s hs1 hs2 ↦ by
    obtain ⟨k, hk1, hk2, hle1, hle2⟩ := h.hdom s hs1 hs2
    refine ⟨k, hk1, hk2, by rw [hidx k hk1 hk2]; exact hle1,
      by rw [hval k hk1 hk2, ← hab s hs1 hs2]; exact hle2⟩

/-- The front of a `MonotoneDeq` equals `windowMax1D a minIdx pushed`. -/
public theorem MonotoneDeq.front_eq {a : ℕ → ℕ} {minIdx pushed head tail : ℕ}
    {idx val : ℕ → ℕ} (h : MonotoneDeq a minIdx pushed head tail idx val) :
    (if head < tail then val head else 0) = windowMax1D a minIdx pushed := by
  by_cases hlt : head < tail
  · rw [ite_eq_left hlt]
    apply le_antisymm
    · obtain ⟨hm1, hm2, hveq⟩ := h.hmem head le_rfl hlt
      rw [hveq]
      exact Finset.le_sup (f := a) (Finset.mem_Ico.mpr ⟨hm1, hm2⟩)
    · unfold windowMax1D
      refine Finset.sup_le fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      obtain ⟨k, hk1, hk2, _, hle⟩ := h.hdom s hs.1 hs.2
      by_cases hkh : head = k
      · rw [hkh]; exact hle
      · have hgt := (h.hmono head k le_rfl (by omega) hk2).2
        omega
  · rw [ite_eq_right hlt]
    symm
    apply Nat.eq_zero_of_le_zero
    unfold windowMax1D
    refine Finset.sup_le fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    obtain ⟨k, hk1, hk2, _, _⟩ := h.hdom s hs.1 hs.2
    omega

/-- Evicting a prefix `[head, head')` with `idx k < minIdx'` and stopping once
`minIdx' ≤ idx head'` preserves `MonotoneDeq` for the tightened lower bound `minIdx'`. -/
public theorem MonotoneDeq.evict {a : ℕ → ℕ} {minIdx minIdx' pushed head head' tail : ℕ}
    {idx val : ℕ → ℕ} (h : MonotoneDeq a minIdx pushed head tail idx val)
    (hmin : minIdx ≤ minIdx') (hh : head ≤ head') (hht' : head' ≤ tail)
    (hpopped : ∀ k, head ≤ k → k < head' → idx k < minIdx')
    (hstop : head' < tail → minIdx' ≤ idx head') :
    MonotoneDeq a minIdx' pushed head' tail idx val where
  hht := hht'
  htp := h.htp
  hmem := fun k hk1 hk2 ↦ by
    obtain ⟨_, hm2, hveq⟩ := h.hmem k (by omega) hk2
    have hge : minIdx' ≤ idx k := by
      by_cases hkeq : k = head'
      · rw [hkeq]; exact hstop (by omega)
      · have h1 := hstop (by omega)
        have h2 := (h.hmono head' k (by omega) (by omega) hk2).1
        omega
    exact ⟨hge, hm2, hveq⟩
  hmono := fun k₁ k₂ h1 h2 h3 ↦ h.hmono k₁ k₂ (by omega) h2 h3
  hdom := fun s hs1 hs2 ↦ by
    obtain ⟨k, hk1, hk2, hle1, hle2⟩ := h.hdom s (by omega) hs2
    have hge : head' ≤ k := by
      by_contra hlt
      have hbad := hpopped k hk1 (by omega)
      omega
    exact ⟨k, hge, hk2, hle1, hle2⟩

/-- Popping a suffix `[tail', tail)` with `val k ≤ a pushed` and appending `(pushed, a pushed)`
at slot `tail'` preserves `MonotoneDeq` with `pushed + 1`. -/
public theorem MonotoneDeq.push {a : ℕ → ℕ} {minIdx pushed head tail' tail : ℕ}
    {idx val : ℕ → ℕ} (h : MonotoneDeq a minIdx pushed head tail idx val)
    (hmp : minIdx ≤ pushed) (hh : head ≤ tail') (htt : tail' ≤ tail)
    (hpopped : ∀ k, tail' ≤ k → k < tail → val k ≤ a pushed)
    (hstop : head < tail' → a pushed < val (tail' - 1)) :
    MonotoneDeq a minIdx (pushed + 1) head (tail' + 1)
      (Function.update idx tail' pushed) (Function.update val tail' (a pushed)) where
  hht := by omega
  htp := by have := h.htp; omega
  hmem := fun k hk1 hk2 ↦ by
    by_cases hkeq : k = tail'
    · subst hkeq; simp [hmp]
    · have hklt : k < tail' := by omega
      obtain ⟨hm1, hm2, hveq⟩ := h.hmem k hk1 (by omega)
      simp only [Function.update_of_ne hkeq]
      exact ⟨hm1, by omega, hveq⟩
  hmono := fun k₁ k₂ h1 h2 h3 ↦ by
    by_cases hk2 : k₂ = tail'
    · rw [hk2]
      have hk1ne : k₁ ≠ tail' := by omega
      simp only [Function.update_self, Function.update_of_ne hk1ne]
      have hlt_idx : idx k₁ < pushed := (h.hmem k₁ h1 (by omega)).2.1
      have hlt_val : a pushed < val k₁ := by
        have hlast := hstop (by omega)
        by_cases heq1 : k₁ = tail' - 1
        · rw [heq1]; exact hlast
        · have hgt := (h.hmono k₁ (tail' - 1) h1 (by omega) (by omega)).2
          omega
      exact ⟨hlt_idx, hlt_val⟩
    · have hk1ne : k₁ ≠ tail' := by omega
      simp only [Function.update_of_ne hk1ne, Function.update_of_ne hk2]
      exact h.hmono k₁ k₂ h1 h2 (by omega)
  hdom := fun s hs1 hs2 ↦ by
    by_cases hseq : s = pushed
    · subst hseq
      exact ⟨tail', hh, by omega, by simp, by simp⟩
    · obtain ⟨k, hk1, hk2, hle1, hle2⟩ := h.hdom s hs1 (by omega)
      by_cases hklt : k < tail'
      · have hkne : k ≠ tail' := by omega
        exact ⟨k, hk1, by omega, by simp [hkne, hle1], by simp [hkne, hle2]⟩
      · have hpop := hpopped k (by omega) hk2
        have hidx_lt : idx k < pushed := (h.hmem k hk1 hk2).2.1
        exact ⟨tail', hh, by omega, by simp; omega, by simp; omega⟩

/-! ## Word-RAM 30-Register 1D Monotonic Max-Deque Subroutines -/

/-- Register holding constant `0`. -/
public abbrev dqZero : Fin 30 := 0
/-- Register holding constant `1`. -/
public abbrev dqOne : Fin 30 := 1
/-- Register holding constant `2`. -/
public abbrev dqTwo : Fin 30 := 2
/-- Deque interface: base address of `idx[0..cap-1]`. -/
public abbrev dqIdxBase : Fin 30 := 3
/-- Deque interface: base address of `val[0..cap-1]`. -/
public abbrev dqValBase : Fin 30 := 4
/-- Deque interface: current `head` pointer. -/
public abbrev dqHead : Fin 30 := 5
/-- Deque interface: current `tail` pointer. -/
public abbrev dqTail : Fin 30 := 6
/-- Deque interface: pushed key `s` (for `push`) or eviction bound `minIdx` (for `evict`). -/
public abbrev dqKey : Fin 30 := 7
/-- Deque interface: pushed value `v` (for `push`). -/
public abbrev dqVal : Fin 30 := 8
/-- Deque interface: query output register (for `front` and predicate `Ψ`). -/
public abbrev dqRes : Fin 30 := 9
/-- Deque scratch: loop condition flag (`0` or `1`). -/
public abbrev dqFlag : Fin 30 := 10
/-- Deque scratch register 0. -/
public abbrev dqS0 : Fin 30 := 11
/-- Deque scratch register 1. -/
public abbrev dqS1 : Fin 30 := 12
/-- Deque scratch register 2. -/
public abbrev dqS2 : Fin 30 := 13
/-- Caller register (`14`): row count `m` (preserved by all 1D deque ops). -/
public abbrev dqM : Fin 30 := 14
/-- Caller register (`15`): column count `n` (preserved by all 1D deque ops). -/
public abbrev dqN : Fin 30 := 15
/-- Caller register (`16`): lower row offset `l₁` (preserved by all 1D deque ops). -/
public abbrev dqL1 : Fin 30 := 16
/-- Caller register (`17`): upper row offset `u₁` (preserved by all 1D deque ops). -/
public abbrev dqU1 : Fin 30 := 17
/-- Caller register (`18`): lower col offset `l₂` (preserved by all 1D deque ops). -/
public abbrev dqL2 : Fin 30 := 18
/-- Caller register (`19`): upper col offset `u₂` (preserved by all 1D deque ops). -/
public abbrev dqU2 : Fin 30 := 19
/-- Caller register (`20`): current row `i` (preserved by all 1D deque ops). -/
public abbrev dqI : Fin 30 := 20
/-- Caller register (`21`): current col `j` (preserved by all 1D deque ops). -/
public abbrev dqJ : Fin 30 := 21
/-- Caller register (`22`): running maximum answer (preserved by all 1D deque ops). -/
public abbrev dqAns : Fin 30 := 22
/-- Caller register (`23`): base address of `v` (preserved by all 1D deque ops). -/
public abbrev dqVBase : Fin 30 := 23
/-- Caller register (`24`): base address of `w` (preserved by all 1D deque ops). -/
public abbrev dqWBase : Fin 30 := 24
/-- Caller register (`25`): base address of 2D max-deque block (preserved by all 1D deque ops). -/
public abbrev dqBase : Fin 30 := 25
/-- Caller register (`26`): row deque `head` (preserved by all 1D deque ops). -/
public abbrev dqRHead : Fin 30 := 26
/-- Caller register (`27`): row deque `tail` (preserved by all 1D deque ops). -/
public abbrev dqRTail : Fin 30 := 27
/-- Caller register (`28`): auxiliary caller slot 0 (preserved by all 1D deque ops). -/
public abbrev dqExtra0 : Fin 30 := 28
/-- Caller register (`29`): auxiliary caller slot 1 (preserved by all 1D deque ops). -/
public abbrev dqExtra1 : Fin 30 := 29

/-- Environment holding the 3 fixed constants (`0`, `1`, `2`) in `dqZero`, `dqOne`, `dqTwo`. -/
public structure DeqConstEnv (st : Data 30) : Prop where
  /-- `dqZero = 0`. -/
  hzero : st.regs dqZero = 0
  /-- `dqOne = 1`. -/
  hone : st.regs dqOne = 1
  /-- `dqTwo = 2`. -/
  htwo : st.regs dqTwo = 2

private def deqPopBackCheck : Code .standard 30 :=
  .branch (.lt dqHead dqTail)
    (.seq (ram[ dqS0 ← dqTail - dqOne; dqS0 ← dqValBase + dqS0; dqS1 ← *dqS0 ])
      (.branch (.lt dqVal dqS1) (ram[ dqFlag ← #0 ]) (ram[ dqFlag ← #1 ])))
    (ram[ dqFlag ← #0 ])

/-- Standard-basis Word-RAM code pushing `(dqKey, dqVal)` into the monotonic max-deque at
`(dqIdxBase, dqValBase, dqHead, dqTail)`. -/
public def deqPushCode : Code .standard 30 :=
  .seq deqPopBackCheck
    (.seq (.loop (.lt dqZero dqFlag)
      (.seq (ram[ dqTail ← dqTail - dqOne ]) deqPopBackCheck))
      (ram[
        dqS0 ← dqIdxBase + dqTail; *dqS0 ← dqKey;
        dqS0 ← dqValBase + dqTail; *dqS0 ← dqVal;
        dqTail ← dqTail + dqOne ]))

private def deqEvictCheck : Code .standard 30 :=
  .branch (.lt dqHead dqTail)
    (.seq (ram[ dqS0 ← dqIdxBase + dqHead; dqS1 ← *dqS0 ])
      (.branch (.lt dqS1 dqKey) (ram[ dqFlag ← #1 ]) (ram[ dqFlag ← #0 ])))
    (ram[ dqFlag ← #0 ])

/-- Standard-basis Word-RAM code evicting all entries with `idx < dqKey` from the front of the
monotonic max-deque at `(dqIdxBase, dqValBase, dqHead, dqTail)`. -/
public def deqEvictCode : Code .standard 30 :=
  .seq deqEvictCheck
    (.loop (.lt dqZero dqFlag)
      (.seq (ram[ dqHead ← dqHead + dqOne ]) deqEvictCheck))

/-- Standard-basis Word-RAM code reading the front maximum of
`(dqIdxBase, dqValBase, dqHead, dqTail)` into `dqRes` (`0` if empty). -/
public def deqFrontCode : Code .standard 30 :=
  .branch (.lt dqHead dqTail)
    (ram[ dqS0 ← dqValBase + dqHead; dqRes ← *dqS0 ])
    (ram[ dqRes ← #0 ])

private theorem exec_deqPopBackCheck {valBase head tail val w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x) (hVB : x.regs dqValBase = valBase)
    (hH : x.regs dqHead = head) (hT : x.regs dqTail = tail) (hV : x.regs dqVal = val)
    (hFit : Fits w (valBase + tail + 4))
    (hFitVal : head < tail → Fits w (x.mem (valBase + (tail - 1)))) :
    ∃ y, ExecWithin w deqPopBackCheck x y 9 ∧
      y.mem = x.mem ∧
      y.regs dqFlag = (if head < tail ∧ x.mem (valBase + (tail - 1)) ≤ val then 1 else 0) ∧
      (∀ r : Fin 30, r ≠ dqFlag → r ≠ dqS0 → r ≠ dqS1 → y.regs r = x.regs r) := by
  by_cases hlt : head < tail
  · have hc1 : (Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hfv : Fits w (x.mem (valBase + (tail - 1))) := hFitVal hlt
    have hld : ExecWithin w
        (ram[ dqS0 ← dqTail - dqOne; dqS0 ← dqValBase + dqS0; dqS1 ← *dqS0 ]) x
        (((x.set dqS0 (tail - 1)).set dqS0 (valBase + (tail - 1))).set dqS1
          (x.mem (valBase + (tail - 1)))) 3 := by
      wram_exec [hT, hC.hone, hVB]
    let s1 := ((x.set dqS0 (tail - 1)).set dqS0 (valBase + (tail - 1))).set dqS1
      (x.mem (valBase + (tail - 1)))
    by_cases hvlt : val < x.mem (valBase + (tail - 1))
    · have hc2 : (Cond.lt dqVal dqS1).Holds s1 := by
        rw [Cond.holds_lt]; change x.regs dqVal < x.mem (valBase + (tail - 1)); rw [hV]; exact hvlt
      have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #0 ]) s1 (s1.set dqFlag 0) 1 := by
        wram_exec
      refine ⟨s1.set dqFlag 0,
        (ExecWithin.branch_pos hc1 (hld.seq (ExecWithin.branch_pos hc2 hst))).mono (by omega),
        rfl, by change 0 = _; simp [hlt, show ¬(x.mem (valBase + (tail - 1)) ≤ val) by omega],
        fun r hrF hr0 hr1 ↦ by simp [s1, hrF, hr0, hr1]⟩
    · have hc2 : ¬(Cond.lt dqVal dqS1).Holds s1 := by
        rw [Cond.holds_lt]; change ¬(x.regs dqVal < x.mem (valBase +
          (tail - 1))); rw [hV]; exact hvlt
      have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #1 ]) s1 (s1.set dqFlag 1) 1 := by
        wram_exec
      refine ⟨s1.set dqFlag 1,
        (ExecWithin.branch_pos hc1 (hld.seq (ExecWithin.branch_neg hc2 hst))).mono (by omega),
        rfl, by change 1 = _; simp [hlt, show x.mem (valBase + (tail - 1)) ≤ val by omega],
        fun r hrF hr0 hr1 ↦ by simp [s1, hrF, hr0, hr1]⟩
  · have hc1 : ¬(Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #0 ]) x (x.set dqFlag 0) 1 := by
      wram_exec
    refine ⟨x.set dqFlag 0, (ExecWithin.branch_neg hc1 hst).mono (by omega), rfl,
      by change 0 = _; simp [hlt], fun r hrF _ _ ↦ by simp [hrF]⟩

/-- Amortized `O(1)` Word-RAM execution certificate for `deqPushCode` using potential
`16 * (tail - head)`: pushes `(pushed, a pushed)` onto a `MonotoneDeq`, modifies only the
deque's `(idx, val)` blocks, preserves all registers `≥ 14` plus constants, and satisfies
`T + 16 * (tail' - head) ≤ 16 * (tail - head) + 36`. -/
public theorem exec_deqPush {a : ℕ → ℕ}
    {idxBase valBase cap minIdx pushed head tail w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x)
    (hIB : x.regs dqIdxBase = idxBase) (hVB : x.regs dqValBase = valBase)
    (hH : x.regs dqHead = head) (hT : x.regs dqTail = tail)
    (hKey : x.regs dqKey = pushed) (hVal : x.regs dqVal = a pushed)
    (hmp : minIdx ≤ pushed) (hcap : pushed < cap)
    (hdisj : idxBase + cap ≤ valBase ∨ valBase + cap ≤ idxBase)
    (hDeq : MonotoneDeq a minIdx pushed head tail
      (fun k ↦ x.mem (idxBase + k)) (fun k ↦ x.mem (valBase + k)))
    (hFit : Fits w (max (idxBase + cap) (valBase + cap) + 4))
    (hFitA : ∀ s ≤ pushed, Fits w (a s)) :
    ∃ y T, ExecWithin w deqPushCode x y T ∧
      T + 16 * (y.regs dqTail - head) ≤ 16 * (tail - head) + 36 ∧
      MonotoneDeq a minIdx (pushed + 1) head (y.regs dqTail)
        (fun k ↦ y.mem (idxBase + k)) (fun k ↦ y.mem (valBase + k)) ∧
      Modifies ((Block.mk idxBase cap).footprint ∪ (Block.mk valBase cap).footprint) x.mem y.mem ∧
      DeqConstEnv y ∧ y.regs dqIdxBase = idxBase ∧ y.regs dqValBase = valBase ∧
      y.regs dqHead = head ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = x.regs r) := by
  have hht := hDeq.hht
  have htp := hDeq.htp
  have hFitVal : ∀ k, head ≤ k → k < tail → Fits w (x.mem (valBase + k)) := fun k hk1 hk2 ↦ by
    obtain ⟨_, hm2, hveq⟩ := hDeq.hmem k hk1 hk2
    rw [hveq]; exact hFitA _ (by omega)
  have hFitVB : Fits w (valBase + tail + 4) := hFit.of_le (by omega)
  obtain ⟨s0, hs0, hs0mem, hs0Flag, hs0Regs⟩ := exec_deqPopBackCheck hC hVB hH hT hVal hFitVB
    (fun hlt ↦ hFitVal (tail - 1) (by omega) (by omega))
  let I_loop (s : Data 30) : Prop :=
    s.mem = x.mem ∧ DeqConstEnv s ∧
    s.regs dqIdxBase = idxBase ∧ s.regs dqValBase = valBase ∧
    s.regs dqHead = head ∧ s.regs dqKey = pushed ∧ s.regs dqVal = a pushed ∧
    head ≤ s.regs dqTail ∧ s.regs dqTail ≤ tail ∧
    (∀ k, s.regs dqTail ≤ k → k < tail → x.mem (valBase + k) ≤ a pushed) ∧
    s.regs dqFlag = (if head < s.regs dqTail ∧
      x.mem (valBase + (s.regs dqTail - 1)) ≤ a pushed then 1 else 0) ∧
    (∀ r : Fin 30, 14 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := 16 * (s.regs dqTail - head)
  have hI0 : I_loop s0 := by
    refine ⟨hs0mem,
      ⟨(hs0Regs _ (by decide) (by decide) (by decide)).trans hC.hzero,
       (hs0Regs _ (by decide) (by decide) (by decide)).trans hC.hone,
       (hs0Regs _ (by decide) (by decide) (by decide)).trans hC.htwo⟩,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hIB,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hVB,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hH,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hKey,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hVal,
      by rw [hs0Regs _ (by decide) (by decide) (by decide), hT]; exact hht,
      by rw [hs0Regs _ (by decide) (by decide) (by decide), hT],
      fun k hk1 hk2 ↦ by rw [hs0Regs _ (by decide) (by decide) (by decide), hT] at hk1; omega,
      by rw [hs0Regs dqTail (by decide) (by decide) (by decide), hT]; exact hs0Flag,
      fun r hr ↦ hs0Regs r (Fin.ne_of_val_ne (by change r.1 ≠ 10; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))⟩
  obtain ⟨s1, T_loop, hs1, hIs1, hstop, hTloop⟩ := ExecWithin.loop_potential_retain
    (cond := .lt dqZero dqFlag)
    (body := .seq (ram[ dqTail ← dqTail - dqOne ]) deqPopBackCheck)
    I_loop Φ
    (fun s hs hc ↦ by
      rcases hs with ⟨hsmem, hsC, hsIB, hsVB, hsH, hsKey, hsVal, hsHleT, hsTle, hsPop, hsFl, hsHi⟩
      have hflag1 : s.regs dqFlag = 1 := by
        rw [Cond.holds_lt, hsC.hzero] at hc
        rw [hsFl] at hc ⊢; split_ifs at hc ⊢ <;> omega
      have hcond : head < s.regs dqTail ∧ x.mem (valBase + (s.regs dqTail - 1)) ≤ a pushed := by
        rw [hsFl] at hflag1; split_ifs at hflag1 with h; exact h
      have hdec : ExecWithin w (ram[ dqTail ← dqTail - dqOne ]) s
          (s.set dqTail (s.regs dqTail - 1)) 1 := by
        have hFT : Fits w (s.regs dqTail) := hFit.of_le (by omega)
        wram_exec [hsC.hone]
      let sa := s.set dqTail (s.regs dqTail - 1)
      have hsaC : DeqConstEnv sa := ⟨hsC.hzero, hsC.hone, hsC.htwo⟩
      have hsaT : sa.regs dqTail = s.regs dqTail - 1 := rfl
      obtain ⟨sb, hsb, hsbmem, hsbFl, hsbRegs⟩ :=
        exec_deqPopBackCheck (valBase := valBase) (head := head) (tail := s.regs dqTail - 1)
          (val := a pushed) hsaC hsVB hsH hsaT hsVal
          (hFit.of_le (by omega))
          (fun hlt ↦ by rw [show sa.mem = x.mem from hsmem]; exact hFitVal _ (by omega) (by omega))
      refine ⟨sb, 10, hdec.seq hsb, ?_, ?_⟩
      · refine ⟨hsbmem.trans hsmem,
          ⟨(hsbRegs _ (by decide) (by decide) (by decide)).trans hsaC.hzero,
           (hsbRegs _ (by decide) (by decide) (by decide)).trans hsaC.hone,
           (hsbRegs _ (by decide) (by decide) (by decide)).trans hsaC.htwo⟩,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsIB,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsVB,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsH,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsKey,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsVal,
          by rw [hsbRegs dqTail (by decide) (by decide) (by decide)]; change head ≤
            s.regs dqTail - 1; omega,
          by rw [hsbRegs dqTail (by decide) (by decide) (by decide)]; change s.regs dqTail - 1 ≤
            tail; omega,
          fun k hk1 hk2 ↦ by
            rw [hsbRegs dqTail (by decide) (by decide) (by decide)] at hk1
            change s.regs dqTail - 1 ≤ k at hk1
            by_cases hkeq : k = s.regs dqTail - 1
            · rw [hkeq]; exact hcond.2
            · exact hsPop k (by omega) hk2,
          by rw [hsbRegs dqTail (by decide) (by decide) (by decide), hsaT, hsbFl,
              show sa.mem = x.mem from hsmem],
          fun r hr ↦ (hsbRegs r (Fin.ne_of_val_ne (by change r.1 ≠ 10; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))).trans (by
              have hrT : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
              change (s.set dqTail _).regs r = x.regs r
              simp only [Data.set, Function.update_of_ne hrT]
              exact hsHi r hr)⟩
      · dsimp only [Φ]
        rw [hsbRegs dqTail (by decide) (by decide) (by decide)]
        change 10 + 2 + 16 * (s.regs dqTail - 1 - head) ≤ 16 * (s.regs dqTail - head)
        omega)
    hI0
  rcases hIs1 with ⟨hs1mem, hs1C, hs1IB, hs1VB, hs1H, hs1Key, hs1Val, hs1Hle, hs1Tle, hs1Pop, hs1Fl,
    hs1Hi⟩
  set tail' := s1.regs dqTail with ht'_eq
  have hstopCond : head < tail' → a pushed < x.mem (valBase + (tail' - 1)) := by
    intro hlt
    have hf0 : s1.regs dqFlag = 0 := by
      simp only [Cond.holds_lt, hs1C.hzero] at hstop; omega
    rw [hs1Fl] at hf0
    split_ifs at hf0 with hc
    by_contra hle; exact hc ⟨hlt, by omega⟩
  have hFitA_p : Fits w (a pushed) := hFitA pushed le_rfl
  have hwrite : ExecWithin w (ram[
      dqS0 ← dqIdxBase + dqTail; *dqS0 ← dqKey;
      dqS0 ← dqValBase + dqTail; *dqS0 ← dqVal;
      dqTail ← dqTail + dqOne ]) s1
      (((((s1.set dqS0 (idxBase + tail')).write (idxBase + tail') pushed).set
        dqS0 (valBase + tail')).write (valBase + tail') (a pushed)).set dqTail (tail' + 1)) 5 := by
    wram_exec [hs1IB, ← ht'_eq, hs1Key, hs1VB, hs1Val, hs1C.hone]
  let y := ((((s1.set dqS0 (idxBase + tail')).write (idxBase + tail') pushed).set
    dqS0 (valBase + tail')).write (valBase + tail') (a pushed)).set dqTail (tail' + 1)
  have hall : ExecWithin w deqPushCode x y (9 + T_loop + 5) :=
    (hs0.seq (hs1.seq hwrite)).mono (by omega)
  have hDeqPush := hDeq.push hmp hs1Hle hs1Tle hs1Pop hstopCond
  have hDeqY : MonotoneDeq a minIdx (pushed + 1) head (tail' + 1)
      (fun k ↦ y.mem (idxBase + k)) (fun k ↦ y.mem (valBase + k)) := by
    refine hDeqPush.congr (fun _ _ _ ↦ rfl) (fun k _ hk2 ↦ ?_) (fun k _ hk2 ↦ ?_)
    · change Function.update (Function.update s1.mem (idxBase + tail') pushed)
        (valBase + tail') (a pushed) (idxBase + k) = _
      have hne : idxBase + k ≠ valBase + tail' := by omega
      rw [Function.update_of_ne hne, hs1mem]
      by_cases hkeq : k = tail'
      · subst hkeq; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hkeq]
    · change Function.update (Function.update s1.mem (idxBase + tail') pushed)
        (valBase + tail') (a pushed) (valBase + k) = _
      by_cases hkeq : k = tail'
      · subst hkeq; simp
      · have hne1 : valBase + k ≠ valBase + tail' := by omega
        have hne2 : valBase + k ≠ idxBase + tail' := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hs1mem,
          Function.update_of_ne hkeq]
  have hMod : Modifies ((Block.mk idxBase cap).footprint ∪ (Block.mk valBase cap).footprint)
      x.mem y.mem := by
    intro addr hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    change Function.update (Function.update s1.mem (idxBase + tail') pushed)
      (valBase + tail') (a pushed) addr = x.mem addr
    have hne1 : addr ≠ valBase + tail' := fun h ↦
      hnot2 (by rw [h]; simp [Block.footprint]; omega)
    have hne2 : addr ≠ idxBase + tail' := fun h ↦
      hnot1 (by rw [h]; simp [Block.footprint]; omega)
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hs1mem]
  have hs0T : s0.regs dqTail = tail := (hs0Regs _ (by decide) (by decide) (by decide)).trans hT
  have hpot : (9 + T_loop + 5) + 16 * (tail' + 1 - head) ≤ 16 * (tail - head) + 36 := by
    dsimp only [Φ] at hTloop
    rw [hs0T, ← ht'_eq] at hTloop
    omega
  refine ⟨y, 9 + T_loop + 5, hall, hpot, hDeqY, hMod,
    ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs1IB, hs1VB, hs1H, fun r hr ↦ ?_⟩
  have hrne1 : r ≠ dqTail := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
  have hrne2 : r ≠ dqS0 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have hyeq : y.regs r = s1.regs r := by simp [y, hrne1, hrne2]
  rw [hyeq]
  exact hs1Hi r hr

private theorem exec_deqEvictCheck {idxBase head tail minIdx' w : ℕ} {x : Data 30}
    (hIB : x.regs dqIdxBase = idxBase) (hH : x.regs dqHead = head)
    (hT : x.regs dqTail = tail) (hK : x.regs dqKey = minIdx')
    (hFit : Fits w (idxBase + tail + 4))
    (hFitIdx : head < tail → Fits w (x.mem (idxBase + head))) :
    ∃ y, ExecWithin w deqEvictCheck x y 8 ∧
      y.mem = x.mem ∧
      y.regs dqFlag = (if head < tail ∧ x.mem (idxBase + head) < minIdx' then 1 else 0) ∧
      (∀ r : Fin 30, r ≠ dqFlag → r ≠ dqS0 → r ≠ dqS1 → y.regs r = x.regs r) := by
  by_cases hlt : head < tail
  · have hc1 : (Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hfi : Fits w (x.mem (idxBase + head)) := hFitIdx hlt
    have hld : ExecWithin w (ram[ dqS0 ← dqIdxBase + dqHead; dqS1 ← *dqS0 ]) x
        ((x.set dqS0 (idxBase + head)).set dqS1 (x.mem (idxBase + head))) 2 := by
      wram_exec [hIB, hH]
    let s1 := (x.set dqS0 (idxBase + head)).set dqS1 (x.mem (idxBase + head))
    by_cases hilt : x.mem (idxBase + head) < minIdx'
    · have hc2 : (Cond.lt dqS1 dqKey).Holds s1 := by
        rw [Cond.holds_lt]; change x.mem (idxBase + head) < x.regs dqKey; rw [hK]; exact hilt
      have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #1 ]) s1 (s1.set dqFlag 1) 1 := by
        wram_exec
      refine ⟨s1.set dqFlag 1,
        (ExecWithin.branch_pos hc1 (hld.seq (ExecWithin.branch_pos hc2 hst))).mono (by omega),
        rfl, by change 1 = _; simp [hlt, hilt],
        fun r hrF hr0 hr1 ↦ by simp [s1, hrF, hr0, hr1]⟩
    · have hc2 : ¬(Cond.lt dqS1 dqKey).Holds s1 := by
        rw [Cond.holds_lt]; change ¬(x.mem (idxBase + head) < x.regs dqKey); rw [hK]; exact hilt
      have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #0 ]) s1 (s1.set dqFlag 0) 1 := by
        wram_exec
      refine ⟨s1.set dqFlag 0,
        (ExecWithin.branch_pos hc1 (hld.seq (ExecWithin.branch_neg hc2 hst))).mono (by omega),
        rfl, by change 0 = _; simp [hlt, hilt],
        fun r hrF hr0 hr1 ↦ by simp [s1, hrF, hr0, hr1]⟩
  · have hc1 : ¬(Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hst : ExecWithin (B := .standard) w (ram[ dqFlag ← #0 ]) x (x.set dqFlag 0) 1 := by
      wram_exec
    refine ⟨x.set dqFlag 0, (ExecWithin.branch_neg hc1 hst).mono (by omega), rfl,
      by change 0 = _; simp [hlt], fun r hrF _ _ ↦ by simp [hrF]⟩

/-- Amortized `O(1)` Word-RAM execution certificate for `deqEvictCode` using potential
`16 * (tail - head)`: leaves memory completely unchanged, advances `dqHead`, preserves all
registers `≥ 14` plus constants, and satisfies `T + 16 * (tail - head') ≤
  16 * (tail - head) + 12`. -/
public theorem exec_deqEvict {a : ℕ → ℕ}
    {idxBase valBase minIdx minIdx' pushed head tail w : ℕ} {x : Data 30}
    (hC : DeqConstEnv x)
    (hIB : x.regs dqIdxBase = idxBase) (hVB : x.regs dqValBase = valBase)
    (hH : x.regs dqHead = head) (hT : x.regs dqTail = tail)
    (hKey : x.regs dqKey = minIdx')
    (hmin : minIdx ≤ minIdx')
    (hDeq : MonotoneDeq a minIdx pushed head tail
      (fun k ↦ x.mem (idxBase + k)) (fun k ↦ x.mem (valBase + k)))
    (hFit : Fits w (max (idxBase + tail) pushed + 4)) :
    ∃ y T, ExecWithin w deqEvictCode x y T ∧
      T + 16 * (tail - y.regs dqHead) ≤ 16 * (tail - head) + 12 ∧
      y.mem = x.mem ∧
      MonotoneDeq a minIdx' pushed (y.regs dqHead) tail
        (fun k ↦ y.mem (idxBase + k)) (fun k ↦ y.mem (valBase + k)) ∧
      DeqConstEnv y ∧ y.regs dqIdxBase = idxBase ∧ y.regs dqValBase = valBase ∧
      y.regs dqTail = tail ∧ (∀ r : Fin 30, 14 ≤ r.1 → y.regs r = x.regs r) := by
  have hht := hDeq.hht
  have hFitIdx : ∀ k, head ≤ k → k < tail → Fits w (x.mem (idxBase + k)) := fun k hk1 hk2 ↦ by
    have hm2 := (hDeq.hmem k hk1 hk2).2.1
    exact hFit.of_le (by omega)
  obtain ⟨s0, hs0, hs0mem, hs0Fl, hs0Regs⟩ := exec_deqEvictCheck hIB hH hT hKey
    (hFit.of_le (by omega)) (fun hlt ↦ hFitIdx head le_rfl hlt)
  let I_loop (s : Data 30) : Prop :=
    s.mem = x.mem ∧ DeqConstEnv s ∧
    s.regs dqIdxBase = idxBase ∧ s.regs dqValBase = valBase ∧
    s.regs dqTail = tail ∧ s.regs dqKey = minIdx' ∧
    head ≤ s.regs dqHead ∧ s.regs dqHead ≤ tail ∧
    (∀ k, head ≤ k → k < s.regs dqHead → x.mem (idxBase + k) < minIdx') ∧
    s.regs dqFlag = (if s.regs dqHead < tail ∧ x.mem (idxBase + s.regs dqHead) < minIdx' then
      1 else 0) ∧
    (∀ r : Fin 30, 14 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := 16 * (tail - s.regs dqHead)
  have hI0 : I_loop s0 := by
    refine ⟨hs0mem,
      ⟨(hs0Regs _ (by decide) (by decide) (by decide)).trans hC.hzero,
       (hs0Regs _ (by decide) (by decide) (by decide)).trans hC.hone,
       (hs0Regs _ (by decide) (by decide) (by decide)).trans hC.htwo⟩,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hIB,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hVB,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hT,
      (hs0Regs _ (by decide) (by decide) (by decide)).trans hKey,
      by rw [hs0Regs _ (by decide) (by decide) (by decide), hH],
      by rw [hs0Regs _ (by decide) (by decide) (by decide), hH]; exact hht,
      fun k hk1 hk2 ↦ by rw [hs0Regs _ (by decide) (by decide) (by decide), hH] at hk2; omega,
      by rw [hs0Regs dqHead (by decide) (by decide) (by decide), hH]; exact hs0Fl,
      fun r hr ↦ hs0Regs r (Fin.ne_of_val_ne (by change r.1 ≠ 10; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))⟩
  obtain ⟨y, T_loop, hy, hIy, hstop, hTloop⟩ := ExecWithin.loop_potential_retain
    (cond := .lt dqZero dqFlag)
    (body := .seq (ram[ dqHead ← dqHead + dqOne ]) deqEvictCheck)
    I_loop Φ
    (fun s hs hc ↦ by
      rcases hs with ⟨hsmem, hsC, hsIB, hsVB, hsT, hsKey, hsHge, hsHle, hsPop, hsFl, hsHi⟩
      have hflag1 : s.regs dqFlag = 1 := by
        rw [Cond.holds_lt, hsC.hzero] at hc
        rw [hsFl] at hc ⊢; split_ifs at hc ⊢ <;> omega
      have hcond : s.regs dqHead < tail ∧ x.mem (idxBase + s.regs dqHead) < minIdx' := by
        rw [hsFl] at hflag1; split_ifs at hflag1 with h; exact h
      have hinc : ExecWithin w (ram[ dqHead ← dqHead + dqOne ]) s
          (s.set dqHead (s.regs dqHead + 1)) 1 := by
        have hFH : Fits w (s.regs dqHead + 1) := hFit.of_le (by omega)
        wram_exec [hsC.hone]
      let sa := s.set dqHead (s.regs dqHead + 1)
      have hsaH : sa.regs dqHead = s.regs dqHead + 1 := rfl
      obtain ⟨sb, hsb, hsbmem, hsbFl, hsbRegs⟩ :=
        exec_deqEvictCheck (x := sa) (idxBase := idxBase) (head := s.regs dqHead + 1) (tail := tail)
          (minIdx' := minIdx') (show sa.regs dqIdxBase = idxBase from hsIB) hsaH
          (show sa.regs dqTail = tail from hsT) (show sa.regs dqKey = minIdx' from hsKey)
          (hFit.of_le (by omega))
          (fun hlt ↦ by rw [show sa.mem = x.mem from hsmem]; exact hFitIdx _ (by omega) hlt)
      refine ⟨sb, 9, hinc.seq hsb, ?_, ?_⟩
      · refine ⟨hsbmem.trans hsmem,
          ⟨(hsbRegs _ (by decide) (by decide) (by decide)).trans hsC.hzero,
           (hsbRegs _ (by decide) (by decide) (by decide)).trans hsC.hone,
           (hsbRegs _ (by decide) (by decide) (by decide)).trans hsC.htwo⟩,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsIB,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsVB,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsT,
          (hsbRegs _ (by decide) (by decide) (by decide)).trans hsKey,
          by rw [hsbRegs dqHead (by decide) (by decide) (by decide)]; change head ≤
            s.regs dqHead + 1; omega,
          by rw [hsbRegs dqHead (by decide) (by decide) (by decide)]; change s.regs dqHead + 1 ≤
            tail; omega,
          fun k hk1 hk2 ↦ by
            rw [hsbRegs dqHead (by decide) (by decide) (by decide)] at hk2
            change k < s.regs dqHead + 1 at hk2
            by_cases hkeq : k = s.regs dqHead
            · rw [hkeq]; exact hcond.2
            · exact hsPop k hk1 (by omega),
          by rw [hsbRegs dqHead (by decide) (by decide) (by decide), hsaH, hsbFl,
              show sa.mem = x.mem from hsmem],
          fun r hr ↦ (hsbRegs r (Fin.ne_of_val_ne (by change r.1 ≠ 10; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))).trans (by
              have hrH : r ≠ dqHead := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
              change (s.set dqHead _).regs r = x.regs r
              simp only [Data.set, Function.update_of_ne hrH]
              exact hsHi r hr)⟩
      · dsimp only [Φ]
        rw [hsbRegs dqHead (by decide) (by decide) (by decide)]
        change 9 + 2 + 16 * (tail - (s.regs dqHead + 1)) ≤ 16 * (tail - s.regs dqHead)
        omega)
    hI0
  rcases hIy with ⟨hymem, hyC, hyIB, hyVB, hyT, _, hyHge, hyHle, hyPop, hyFl, hyHi⟩
  have hstopCond : y.regs dqHead < tail → minIdx' ≤ x.mem (idxBase + y.regs dqHead) := by
    intro hlt
    have hf0 : y.regs dqFlag = 0 := by
      simp only [Cond.holds_lt, hyC.hzero] at hstop; omega
    rw [hyFl] at hf0
    split_ifs at hf0 with hc
    by_contra hlt2; exact hc ⟨hlt, by omega⟩
  have hs0H : s0.regs dqHead = head := (hs0Regs _ (by decide) (by decide) (by decide)).trans hH
  have hpot : (8 + T_loop) + 16 * (tail - y.regs dqHead) ≤ 16 * (tail - head) + 12 := by
    dsimp only [Φ] at hTloop
    rw [hs0H] at hTloop
    omega
  refine ⟨y, 8 + T_loop, hs0.seq hy, hpot, hymem, ?_, hyC, hyIB, hyVB, hyT, hyHi⟩
  rw [hymem]
  exact hDeq.evict hmin hyHge hyHle hyPop hstopCond

/-- `O(1)` worst-case Word-RAM execution certificate for `deqFrontCode`: reads the front maximum
`windowMax1D a minIdx pushed` into `dqRes` in `≤ 4` instructions without modifying memory. -/
public theorem exec_deqFront {a : ℕ → ℕ}
    {idxBase valBase minIdx pushed head tail w : ℕ} {x : Data 30}
    (hVB : x.regs dqValBase = valBase)
    (hH : x.regs dqHead = head) (hT : x.regs dqTail = tail)
    (hDeq : MonotoneDeq a minIdx pushed head tail
      (fun k ↦ x.mem (idxBase + k)) (fun k ↦ x.mem (valBase + k)))
    (hFit : Fits w (valBase + tail + 4))
    (hFitFront : head < tail → Fits w (x.mem (valBase + head))) :
    ∃ y, ExecWithin w deqFrontCode x y 4 ∧
      y.mem = x.mem ∧
      y.regs dqRes = windowMax1D a minIdx pushed ∧
      (∀ r : Fin 30, r ≠ dqRes → r ≠ dqS0 → y.regs r = x.regs r) := by
  have hfeq := hDeq.front_eq
  by_cases hlt : head < tail
  · have hc : (Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hff := hFitFront hlt
    have hst : ExecWithin w (ram[ dqS0 ← dqValBase + dqHead; dqRes ← *dqS0 ]) x
        ((x.set dqS0 (valBase + head)).set dqRes (x.mem (valBase + head))) 2 := by
      wram_exec [hVB, hH]
    refine ⟨(x.set dqS0 (valBase + head)).set dqRes (x.mem (valBase + head)),
      (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
      by change x.mem (valBase + head) = _; rw [← hfeq, ite_eq_left hlt],
      fun r hrR hr0 ↦ by simp [hrR, hr0]⟩
  · have hc : ¬(Cond.lt dqHead dqTail).Holds x := by rw [Cond.holds_lt, hH, hT]; exact hlt
    have hst : ExecWithin (B := .standard) w (ram[ dqRes ← #0 ]) x (x.set dqRes 0) 1 := by
      wram_exec
    refine ⟨x.set dqRes 0, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
      by change 0 = _; rw [← hfeq, ite_eq_right hlt],
      fun r hrR _ ↦ by simp [hrR]⟩

end Papers.arxiv_2304_05270
