module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Ranking and Unranking
   k-subsequence universal words", arXiv:2304.04583 (v1), https://arxiv.org/abs/2304.04583.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04583.LinearAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Suffix-Counting Dynamic Programming Table Subroutine

Bounded-word RAM implementation and Hoare-style verification of the reusable DP table builder
`countSuffixesTableStmt` (`\label{lem:countsuffixes}`) for Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`).

## Main declarations

- `Papers.«arxiv-2304.04583».tableAddr`, `Papers.«arxiv-2304.04583».tableAddr_lt_end`:
  flattened row-major index `base + (c * (M + 1) + m) * (σ + 1) + q` for `countSuffixesDP σ q m c`
  and its strict end bound.
- `Papers.«arxiv-2304.04583».countingWordBound`,
  `Papers.«arxiv-2304.04583».clog_countingWordBound_le`:
  word-size bound accommodating `O((n + 1)(k + 1)(σ + 1))` table addresses and counts up to
  $\sigma^n$, with $O(n \log \sigma)$ bit-width when `k * σ ≤ n`.
- `Papers.«arxiv-2304.04583».countSuffixesTableStmt`,
  `Papers.«arxiv-2304.04583».executes_countSuffixesTable`:
  reusable bounded-word RAM subroutine populating the `[0..K] × [0..M] × [0..σ]` DP table in
  $20(M + 1)(K + 1)(\sigma + 1)$ steps while preserving input memory below `base` and registers
  outside `4..20`.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 3.2 (`\label{sec:counting}`, `\label{lem:countsuffixes}`, lines 337–349):
    `countSuffixesTableStmt`, `executes_countSuffixesTable`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. Row-Major Table Indexing and Word-Bound Lemmas -/

/-- Row-major table address `base + (c * (M + 1) + m) * (σ + 1) + q` for DP state `(c, m, q)`. -/
@[expose] def tableAddr (σ M base c m q : ℕ) : ℕ :=
  base + (c * (M + 1) + m) * (σ + 1) + q

/-- Definitional unfolding of `tableAddr`. -/
theorem tableAddr_def (σ M base c m q : ℕ) :
    tableAddr σ M base c m q = base + (c * (M + 1) + m) * (σ + 1) + q :=
  rfl

/-- Row-major table address `tableAddr σ M base c m q` stays strictly below the table end
`base + (K + 1) * (M + 1) * (σ + 1)` whenever `c ≤ K`, `m ≤ M`, and `q ≤ σ`. -/
theorem tableAddr_lt_end {σ M base c m q K : ℕ}
    (hc : c ≤ K) (hm : m ≤ M) (hq : q ≤ σ) :
    tableAddr σ M base c m q < base + (K + 1) * (M + 1) * (σ + 1) := by
  simp only [tableAddr]
  have h1 : c * (M + 1) + m ≤ K * (M + 1) + M :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hc) hm
  have h2 : (c * (M + 1) + m) * (σ + 1) ≤ (K * (M + 1) + M) * (σ + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (K * (M + 1) + M + 1) * (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
    rw [Nat.succ_mul K (M + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h4 : (K * (M + 1) + M) * (σ + 1) + (σ + 1) = (K * (M + 1) + M + 1) * (σ + 1) := by
    ring
  omega

private lemma tableAddr_injective {σ M base c₁ m₁ q₁ c₂ m₂ q₂ : ℕ}
    (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M) (hq₁ : q₁ ≤ σ) (hq₂ : q₂ ≤ σ)
    (heq : tableAddr σ M base c₁ m₁ q₁ = tableAddr σ M base c₂ m₂ q₂) :
    c₁ = c₂ ∧ m₁ = m₂ ∧ q₁ = q₂ := by
  simp only [tableAddr] at heq
  have hrow : c₁ * (M + 1) + m₁ = c₂ * (M + 1) + m₂ ∧ q₁ = q₂ := by
    have hsum : (c₁ * (M + 1) + m₁) * (σ + 1) + q₁ = (c₂ * (M + 1) + m₂) * (σ + 1) + q₂ := by
      omega
    rcases lt_trichotomy (c₁ * (M + 1) + m₁) (c₂ * (M + 1) + m₂) with hlt | heq' | hgt
    · have := Nat.mul_le_mul_right (σ + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · rw [heq'] at hsum
      exact ⟨heq', by omega⟩
    · have := Nat.mul_le_mul_right (σ + 1) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at this
      omega
  refine ⟨?_, ?_, hrow.2⟩
  · rcases lt_trichotomy c₁ c₂ with hlt | heqc | hgt
    · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · exact heqc
    · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at this
      omega
  · rcases lt_trichotomy c₁ c₂ with hlt | heqc | hgt
    · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · subst heqc; omega
    · have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at this
      omega

/-- Word bound for `countingProgram`: accommodates table addresses of size
`O((n + 1)(k + 1)(σ + 1))` together with counts up to `σ ^ n`. -/
@[expose] def countingWordBound (n k σ : ℕ) : ℕ :=
  max (4 + (k + 1) * (n + 1) * (σ + 1) + σ + 128) (wordSizeBound n σ)

/-- Definitional unfolding of `countingWordBound`. -/
theorem countingWordBound_def (n k σ : ℕ) :
    countingWordBound n k σ =
      max (4 + (k + 1) * (n + 1) * (σ + 1) + σ + 128) (wordSizeBound n σ) :=
  rfl

private lemma self_add_one_le_two_pow_dp : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := self_add_one_le_two_pow_dp n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- When `1 ≤ n`, `1 ≤ σ`, and `k * σ ≤ n`, `countingWordBound n k σ` has $O(n \log \sigma)$
bit-width. -/
theorem clog_countingWordBound_le {n k σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hk : k * σ ≤ n) :
    Nat.clog 2 (countingWordBound n k σ) ≤ 3 * n * Nat.clog 2 (σ + 1) + 8 := by
  rw [countingWordBound_def, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  set b := Nat.clog 2 (σ + 1)
  have hb_pos : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hσ_le : σ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (σ + 1)
  have hkn : k ≤ n := le_trans (Nat.le_mul_of_pos_right k hσ) hk
  have hn_le : n + 1 ≤ 2 ^ n := self_add_one_le_two_pow_dp n
  have hk_le : k + 1 ≤ 2 ^ n := le_trans (by omega) hn_le
  have hpow_nb : 2 ^ n ≤ 2 ^ (n * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n hb_pos)
  have hprod : (k + 1) * (n + 1) * (σ + 1) ≤ 2 ^ (n * b) * 2 ^ (n * b) * 2 ^ (n * b) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hk_le.trans hpow_nb) (hn_le.trans hpow_nb))
      (hσ_le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left b hn)))
  have h3pow : 2 ^ (n * b) * 2 ^ (n * b) * 2 ^ (n * b) = 2 ^ (3 * n * b) := by
    rw [← pow_add, ← pow_add, show n * b + n * b + n * b = 3 * n * b by ring]
  have hσ_2b : σ + 1 ≤ 2 ^ (3 * n * b) :=
    hσ_le.trans (Nat.pow_le_pow_right (by decide) (by
      have : 1 ≤ 3 * n := by omega
      exact Nat.le_mul_of_pos_left b this))
  have h1_pos : 1 ≤ 2 ^ (3 * n * b) := Nat.one_le_two_pow
  have hnb_le : n * b ≤ 3 * n * b := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left (n * b) (by decide)
  have hw_le : wordSizeBound n σ ≤ 2 ^ (3 * n * b + 8) := by
    have hlog := clog_wordSizeBound_le hn hσ
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hlog
    have hnb_eq : n * Nat.clog 2 (σ + 1) = n * b := rfl
    exact hlog.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow8 : 2 ^ (3 * n * b + 8) = 256 * 2 ^ (3 * n * b) := by
    rw [pow_add, Nat.mul_comm]; rfl
  have hleft : 4 + (k + 1) * (n + 1) * (σ + 1) + σ + 128 ≤ 2 ^ (3 * n * b + 8) := by
    rw [hpow8]; rw [h3pow] at hprod; omega
  exact max_le hleft hw_le

private lemma tableAddr_sub_one {σ M base c m d : ℕ} (hd1 : 1 ≤ d) (hdσ : d ≤ σ) :
    tableAddr σ M base c m (σ - (d - 1)) - 1 = tableAddr σ M base c m (σ - d) := by
  simp only [tableAddr]; omega

private lemma tableAddr_sub_row {σ M base c m q : ℕ} (hm1 : 1 ≤ m) :
    tableAddr σ M base c m q - (σ + 1) = tableAddr σ M base c (m - 1) q := by
  simp only [tableAddr]
  have hmul : (c * (M + 1) + (m - 1)) * (σ + 1) + (σ + 1) = (c * (M + 1) + m) * (σ + 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show c * (M + 1) + (m - 1) + 1 = c * (M + 1) + m by
      omega]
  omega

private lemma tableAddr_ge_row {σ M base c m q : ℕ} (hm1 : 1 ≤ m) :
    base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ tableAddr σ M base c m q := by
  simp only [tableAddr]
  have h1 : (c * (M + 1) + 1) * (σ + 1) ≤ (c * (M + 1) + m) * (σ + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (c * (M + 1) + 1) * (σ + 1) = c * ((M + 1) * (σ + 1)) + (σ + 1) := by ring
  omega

private lemma countSuffixesTable_steps_bd (M K : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    4 + (4 + (((M + 1) * (5 * σ + 13) + 2) +
      (3 + (K * (M * (11 * σ + 11) + 6 * σ + 16) + 2)))) ≤
      20 * (M + 1) * (K + 1) * (σ + 1) := by
  have h1 : 5 * σ + 13 ≤ 9 * (σ + 1) := by omega
  have h2 : M * (11 * σ + 11) + 6 * σ + 16 ≤ (M + 1) * (11 * (σ + 1)) := by
    calc M * (11 * σ + 11) + 6 * σ + 16
        ≤ M * (11 * (σ + 1)) + 11 * (σ + 1) := by
          rw [show 11 * σ + 11 = 11 * (σ + 1) by omega]; omega
      _ = (M + 1) * (11 * (σ + 1)) := by ring
  have h3 : (M + 1) * (5 * σ + 13) ≤ 9 * (M + 1) * (σ + 1) := by
    calc (M + 1) * (5 * σ + 13)
        ≤ (M + 1) * (9 * (σ + 1)) := Nat.mul_le_mul_left _ h1
      _ = 9 * (M + 1) * (σ + 1) := by ring
  have h4 : K * (M * (11 * σ + 11) + 6 * σ + 16) ≤ 20 * (M + 1) * K * (σ + 1) := by
    calc K * (M * (11 * σ + 11) + 6 * σ + 16)
        ≤ K * ((M + 1) * (11 * (σ + 1))) := Nat.mul_le_mul_left _ h2
      _ = 11 * (M + 1) * K * (σ + 1) := by ring
      _ ≤ 20 * (M + 1) * K * (σ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have h2_le : 2 ≤ (M + 1) * (σ + 1) := by
    calc 2 = 1 * 2 := by decide
      _ ≤ (M + 1) * (σ + 1) := Nat.mul_le_mul (Nat.succ_pos M) (by omega)
  have h5 : 15 ≤ 11 * (M + 1) * (σ + 1) := by
    calc 15 ≤ 11 * 2 := by decide
      _ ≤ 11 * ((M + 1) * (σ + 1)) := Nat.mul_le_mul_left 11 h2_le
      _ = 11 * (M + 1) * (σ + 1) := by ring
  have hsum : 15 + 9 * (M + 1) * (σ + 1) + 20 * (M + 1) * K * (σ + 1) ≤
      20 * (M + 1) * (K + 1) * (σ + 1) := by
    have hr : 20 * (M + 1) * (K + 1) * (σ + 1) =
        11 * (M + 1) * (σ + 1) + 9 * (M + 1) * (σ + 1) + 20 * (M + 1) * K * (σ + 1) := by ring
    omega
  omega

/-! ### 2. Reusable Word-RAM DP Table Builder (`\label{lem:countsuffixes}`) -/

/-- Phase 1 statement of the DP table builder: fills `c = 0` plane
(`mem[tableAddr σ M base 0 m q] = σ ^ m`) for `0 ≤ m ≤ M`, `0 ≤ q ≤ σ`. Assumes
`r0 = M, r2 = σ, r4 = 1, r5 = M + 1, r6 = σ + 1, r9 = 1, r10 = 0, r12 = base`. -/
private def fillZeroPlaneBodyStmt : Stmt :=
  .seq (.block [.loadConst 11 0])
    (.seq
      (.whileLt 11 6 (.block [.storeInd 12 9, .add 12 12 4, .add 11 11 4]))
      (.seq (.block [.add 10 10 4])
        (.ifLt 10 5 (.block [.mul 9 9 2]) (.block []))))

private def fillZeroPlaneStmt : Stmt :=
  .whileLt 10 5 fillZeroPlaneBodyStmt

/-- Subphase 2a statement: fills the `m = 0` row of plane `c = r13` (`1 ≤ c ≤ K`), assuming
`r2 = σ, r4 = 1, r6 = σ + 1, r14 = base + c * stride, r19 = base + (c - 1) * stride`. -/
private def fillZeroFreeRowStmt : Stmt :=
  .seq (.block [.loadInd 9 19, .add 12 14 2, .storeInd 12 9, .loadConst 11 1])
    (.whileLt 11 6 (.block [.sub 12 12 4, .mul 9 9 11, .storeInd 12 9, .add 11 11 4]))

/-- Subphase 2b inner `d`-loop body computing `table[c, m, σ - d]` for `1 ≤ d ≤ σ`. -/
private def fillPosFreeInnerStmt : Stmt :=
  .seq (.block [.sub 12 12 4, .sub 17 12 6, .loadInd 17 17, .sub 20 2 11])
    (.block [.mul 17 20 17, .mul 18 11 9, .add 9 18 17, .storeInd 12 9, .add 11 11 4])

/-- Subphase 2b statement: fills `1 ≤ m ≤ M` rows of plane `c = r13`. -/
private def fillPosFreeRowsStmt : Stmt :=
  .seq (.block [.loadConst 10 1, .add 15 14 6, .add 16 19 6])
    (.whileLt 10 5
      (.seq (.block [.loadInd 9 16, .add 12 15 2, .storeInd 12 9, .loadConst 11 1])
        (.seq (.whileLt 11 6 fillPosFreeInnerStmt)
          (.block [.add 10 10 4, .add 15 15 6, .add 16 16 6]))))

/-- Full DP table builder `countSuffixesTableStmt`: reads `(M, K, σ, base)` from `r0..r3`,
writes `countSuffixesDP σ q m c` into `mem[tableAddr σ M base c m q]` for all
`c ≤ K`, `m ≤ M`, `q ≤ σ`, preserves `r0..r3` and `r21..`, and preserves `mem` outside
`[base, base + (K + 1) * (M + 1) * (σ + 1))`. -/
def countSuffixesTableStmt : Stmt :=
  .seq
    (.seq
      (.block [.loadConst 4 1, .add 5 0 4, .add 6 2 4, .mul 7 5 6])
      (.block [.add 8 1 4, .loadConst 9 1, .loadConst 10 0, .move 12 3]))
    (.seq fillZeroPlaneStmt
      (.seq (.block [.loadConst 13 1, .move 14 12, .move 19 3])
        (.whileLt 13 8
          (.seq fillZeroFreeRowStmt
            (.seq fillPosFreeRowsStmt
              (.block [.add 13 13 4, .move 19 14, .add 14 14 7]))))))

/-- Compiled instruction count of `countSuffixesTableStmt`. -/
@[simp] theorem countSuffixesTableStmt_size : countSuffixesTableStmt.size = 67 := by
  simp only [countSuffixesTableStmt, fillZeroPlaneStmt, fillZeroPlaneBodyStmt,
    fillZeroFreeRowStmt, fillPosFreeRowsStmt, fillPosFreeInnerStmt, Stmt.size_seq,
    Stmt.size_block, Stmt.size_whileLt, Stmt.size_ifLt, List.length_cons, List.length_nil]

private lemma executes_fillZeroPlane_step {W : ℕ} {P : WordRAM.Program}
    (hR : 21 ≤ P.numRegs) {M σ base m : ℕ} (hσ : 1 ≤ σ) (hm_le : m ≤ M)
    (hEndW : base + (M + 1) * (σ + 1) + 4 ≤ W) (hPowW : σ ^ M < W)
    (s : WordRAM.State)
    (hr2' : s.regs 2 = σ) (hr4' : s.regs 4 = 1) (hr5' : s.regs 5 = M + 1)
    (hr6' : s.regs 6 = σ + 1) (hpow_m : s.regs 9 = σ ^ m) (hr10' : s.regs 10 = m)
    (hr12' : s.regs 12 = base + m * (σ + 1)) :
    ∃ s', Executes W P fillZeroPlaneBodyStmt (5 * σ + 11) { s with pc := s.pc + 2 } s' ∧
      (∀ r, (r ≤ 8 ∨ 21 ≤ r) → s'.regs r = s.regs r) ∧
      s'.regs 2 = σ ∧ s'.regs 4 = 1 ∧ s'.regs 5 = M + 1 ∧ s'.regs 6 = σ + 1 ∧
      s'.regs 10 = m + 1 ∧ s'.regs 12 = base + (m + 1) * (σ + 1) ∧
      (m + 1 ≤ M → s'.regs 9 = σ ^ (m + 1)) ∧
      (∀ q ≤ σ, s'.mem (tableAddr σ M base 0 m q) = σ ^ m) ∧
      (∀ addr, addr < base + m * (σ + 1) ∨ base + (m + 1) * (σ + 1) ≤ addr →
        s'.mem addr = s.mem addr) := by
  have hpow_ltW : s.regs 9 < W := by
    rw [hpow_m]; exact lt_of_le_of_lt (Nat.pow_le_pow_right hσ hm_le) hPowW
  let s1 := execState [.loadConst 11 0] { s with pc := s.pc + 2 }
  have hs1 : Executes W P (.block [.loadConst 11 0]) 1 { s with pc := s.pc + 2 } s1 :=
    executes_block_of_guard _ _ (by
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 11 → s1.regs r = s.regs r := fun r hr ↦ by simp [s1, hr]
  have hs1_11 : s1.regs 11 = 0 := by simp [s1]
  have hs1_mem : s1.mem = s.mem := rfl
  let InvQ (u : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ q ≤ σ + 1, (σ + 1) - q = u ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 5 = M + 1 ∧ regs 6 = σ + 1 ∧
      regs 9 = σ ^ m ∧ regs 10 = m ∧ regs 11 = q ∧
      regs 12 = base + m * (σ + 1) + q ∧
      (∀ r, (r ≤ 8 ∨ 21 ≤ r) → regs r = s.regs r) ∧
      (∀ q' < q, mem (tableAddr σ M base 0 m q') = σ ^ m) ∧
      (∀ addr, addr < base + m * (σ + 1) ∨ base + (m + 1) * (σ + 1) ≤ addr →
        mem addr = s.mem addr)
  have hstepQ : ∀ u (t : WordRAM.State), InvQ (u + 1) t.regs t.mem →
      t.regs 11 < t.regs 6 ∧
      ∃ t', Executes W P (.block [.storeInd 12 9, .add 12 12 4, .add 11 11 4]) 3
        { t with pc := t.pc + 2 } t' ∧ InvQ u t'.regs t'.mem := by
    rintro u t ⟨q, hq, hu, tr2, tr4, tr5, tr6, tr9, tr10, tr11, tr12, tpres, tcur, tfrm⟩
    have hq_le : q ≤ σ := by omega
    have haddr_lt_end : tableAddr σ M base 0 m q < base + (M + 1) * (σ + 1) := by
      simpa [tableAddr] using tableAddr_lt_end (K := 0) le_rfl hm_le hq_le
    have haddr_row_hi : tableAddr σ M base 0 m q < base + (m + 1) * (σ + 1) := by
      rw [Nat.succ_mul]; simp only [tableAddr, Nat.zero_mul, Nat.zero_add]; omega
    have haddr_row_lo : base + m * (σ + 1) ≤ tableAddr σ M base 0 m q := by
      simp only [tableAddr, Nat.zero_mul, Nat.zero_add]; omega
    have h12_sum_lt : base + m * (σ + 1) + q + 1 < W := by
      have : base + m * (σ + 1) + q = tableAddr σ M base 0 m q := by simp [tableAddr]
      omega
    have hq1_ltW : q + 1 < W := by
      have : q + 1 ≤ (M + 1) * (σ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos M) |>.trans'
        (by omega)
      omega
    let t' := execState [.storeInd 12 9, .add 12 12 4, .add 11 11 4] { t with pc := t.pc + 2 }
    have hb : Executes W P (.block [.storeInd 12 9, .add 12 12 4, .add 11 11 4]) 3
        { t with pc := t.pc + 2 } t' :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, tr12, tr4, tr9, tr11, and_true]
        repeat' constructor <;> omega)
    have ht'_mem : t'.mem = Function.update t.mem (tableAddr σ M base 0 m q) (σ ^ m) := by
      simp [t', tr12, tr9, tableAddr]
    have ht'_2 : t'.regs 2 = σ := by simp [t', tr2]
    have ht'_4 : t'.regs 4 = 1 := by simp [t', tr4]
    have ht'_5 : t'.regs 5 = M + 1 := by simp [t', tr5]
    have ht'_6 : t'.regs 6 = σ + 1 := by simp [t', tr6]
    have ht'_9 : t'.regs 9 = σ ^ m := by simp [t', tr9]
    have ht'_10 : t'.regs 10 = m := by simp [t', tr10]
    have ht'_11 : t'.regs 11 = q + 1 := by simp [t', tr11, tr4]
    have ht'_12 : t'.regs 12 = base + m * (σ + 1) + (q + 1) := by
      simp [t', tr12, tr4]; omega
    have ht'_pres : ∀ r, (r ≤ 8 ∨ 21 ≤ r) → t'.regs r = s.regs r := fun r hr ↦ by
      simp only [t', execState_cons, execState_nil, stepState_def]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact tpres r hr
    clear_value t'
    refine ⟨by omega, t', hb, q + 1, by omega, by omega, ht'_2, ht'_4, ht'_5, ht'_6, ht'_9,
      ht'_10, ht'_11, ht'_12, ht'_pres, fun q' hq' ↦ ?_, fun addr haddr ↦ ?_⟩
    · rw [ht'_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | rfl
      · rw [Function.update_of_ne (by simp only [tableAddr]; omega)]
        exact tcur q' hlt
      · rw [Function.update_self]
    · rw [ht'_mem, Function.update_of_ne (by omega)]
      exact tfrm addr haddr
  have hinvQ0 : InvQ (σ + 1) s1.regs s1.mem :=
    ⟨0, Nat.zero_le _, by omega, by rw [hs1_r 2 (by decide), hr2'],
      by rw [hs1_r 4 (by decide), hr4'], by rw [hs1_r 5 (by decide), hr5'],
      by rw [hs1_r 6 (by decide), hr6'], by rw [hs1_r 9 (by decide), hpow_m],
      by rw [hs1_r 10 (by decide), hr10'], hs1_11,
      by simp [hs1_r 12 (by decide), hr12'],
      fun r hr ↦ hs1_r r (by omega), fun _ hlt ↦ by omega, fun _ _ ↦ by rw [hs1_mem]⟩
  clear_value s1
  obtain ⟨s2, hinvQ2, hrunQ⟩ := executes_whileLt (by omega) (by omega) InvQ
    (fun regs mem ⟨q, _, _, _, _, _, hr6'', _, _, hr11'', _⟩ ↦ by omega)
    hstepQ (σ + 1) s1 hinvQ0
  rcases hinvQ2 with ⟨q2, _, hu2, s2r2, s2r4, s2r5, s2r6, s2r9, s2r10, _, s2r12,
    s2pres, s2cur, s2frm⟩
  have hq2_eq : q2 = σ + 1 := by omega
  subst hq2_eq
  have hm1_ltW : m + 1 < W := by
    have h1 : m + 1 ≤ (M + 1) * (σ + 1) :=
      (by omega : m + 1 ≤ M + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  let s3 := execState [.add 10 10 4] s2
  have hs3 : Executes W P (.block [.add 10 10 4]) 1 s2 s3 :=
    executes_block_of_guard _ _ (by
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, s2r10, s2r4, and_true]
      repeat' constructor <;> omega)
  have hs3_r : ∀ r, r ≠ 10 → s3.regs r = s2.regs r := fun r hr ↦ by simp [s3, hr]
  have hs3_10 : s3.regs 10 = m + 1 := by simp [s3, s2r10, s2r4]
  have hs3_mem : s3.mem = s2.mem := rfl
  clear_value s3
  by_cases hm_next : m + 1 < M + 1
  · have hmul_lt : σ ^ m * σ < W := by
      rw [← pow_succ]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hσ (by omega : m + 1 ≤ M)) hPowW
    let s4 := execState [.mul 9 9 2] { s3 with pc := s3.pc + 2 }
    have hs4_exec : Executes W P (.block [.mul 9 9 2]) 1 { s3 with pc := s3.pc + 2 } s4 :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def,
          hs3_r 9 (by decide), hs3_r 2 (by decide), s2r9, s2r2, and_true]
        repeat' constructor <;> omega)
    have hif := (executes_ifLt_true (P := P) (r1 := 10) (r2 := 5)
      (sThen := .block [.mul 9 9 2]) (sElse := .block []) (by omega) (by omega)
      (by rw [hs3_10, hs3_r 5 (by decide), s2r5]; exact hm_next) hs4_exec).mono_steps
      (by decide : 1 + 1 ≤ 2)
    have hs4_r : ∀ r, r ≠ 9 → s4.regs r = s3.regs r := fun r hr ↦ by simp [s4, hr]
    have hs4_9 : s4.regs 9 = σ ^ (m + 1) := by
      simp [s4, hs3_r 9 (by decide), hs3_r 2 (by decide), s2r9, s2r2, pow_succ]
    have hs4_mem : s4.mem = s3.mem := rfl
    clear_value s4
    refine ⟨s4, Executes.mono_steps (executes_seq hs1 (executes_seq hrunQ (executes_seq hs3 hif)))
      (by omega),
      fun r hr ↦ (hs4_r r (by omega)).trans ((hs3_r r (by omega)).trans (s2pres r hr)),
      (hs4_r 2 (by decide)).trans ((hs3_r 2 (by decide)).trans s2r2),
      (hs4_r 4 (by decide)).trans ((hs3_r 4 (by decide)).trans s2r4),
      (hs4_r 5 (by decide)).trans ((hs3_r 5 (by decide)).trans s2r5),
      (hs4_r 6 (by decide)).trans ((hs3_r 6 (by decide)).trans s2r6),
      (hs4_r 10 (by decide)).trans hs3_10,
      by rw [(hs4_r 12 (by decide)).trans ((hs3_r 12 (by decide)).trans s2r12), Nat.succ_mul,
        Nat.add_assoc],
      fun _ ↦ hs4_9,
      fun q hq ↦ by simpa [hs4_mem, hs3_mem] using s2cur q (by omega),
      by simpa [hs4_mem, hs3_mem] using s2frm⟩
  · have hm_eq : m = M := by omega
    have hif := executes_ifLt_false (P := P) (r1 := 10) (r2 := 5)
      (sThen := .block [.mul 9 9 2]) (sElse := .block []) (by omega) (by omega)
      (by rw [hs3_10, hs3_r 5 (by decide), s2r5]; omega)
      (executes_block_nil W P { s3 with pc := s3.pc + 1 })
    refine ⟨_, Executes.mono_steps (executes_seq hs1 (executes_seq hrunQ (executes_seq hs3 hif)))
      (by omega),
      fun r hr ↦ (hs3_r r (by omega)).trans (s2pres r hr),
      (hs3_r 2 (by decide)).trans s2r2,
      (hs3_r 4 (by decide)).trans s2r4,
      (hs3_r 5 (by decide)).trans s2r5,
      (hs3_r 6 (by decide)).trans s2r6,
      hs3_10,
      by rw [(hs3_r 12 (by decide)).trans s2r12, Nat.succ_mul, Nat.add_assoc],
      fun hm_le' ↦ by omega,
      fun q hq ↦ by simpa [hs3_mem] using s2cur q (by omega),
      by simpa [hs3_mem] using s2frm⟩

private lemma executes_fillZeroPlane {W : ℕ} {P : WordRAM.Program} (hR : 21 ≤ P.numRegs)
    {M σ base : ℕ} (hσ : 1 ≤ σ) (hEndW : base + (M + 1) * (σ + 1) + 4 ≤ W)
    (hPowW : σ ^ M < W) (st : WordRAM.State)
    (hr2 : st.regs 2 = σ) (hr4 : st.regs 4 = 1) (hr5 : st.regs 5 = M + 1)
    (hr6 : st.regs 6 = σ + 1) (hr9 : st.regs 9 = 1) (hr10 : st.regs 10 = 0)
    (hr12 : st.regs 12 = base) :
    ∃ st', Executes W P fillZeroPlaneStmt ((M + 1) * (5 * σ + 13) + 2) st st' ∧
      (∀ r, (r ≤ 8 ∨ 21 ≤ r) → st'.regs r = st.regs r) ∧
      st'.regs 12 = base + (M + 1) * (σ + 1) ∧
      (∀ m ≤ M, ∀ q ≤ σ, st'.mem (tableAddr σ M base 0 m q) = countSuffixesDP σ q m 0) ∧
      (∀ addr, addr < base ∨ base + (M + 1) * (σ + 1) ≤ addr → st'.mem addr = st.mem addr) := by
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ m ≤ M + 1, (M + 1) - m = v ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 5 = M + 1 ∧ regs 6 = σ + 1 ∧
      regs 10 = m ∧ regs 12 = base + m * (σ + 1) ∧
      (m ≤ M → regs 9 = σ ^ m) ∧
      (∀ r, (r ≤ 8 ∨ 21 ≤ r) → regs r = st.regs r) ∧
      (∀ m' < m, ∀ q ≤ σ, mem (tableAddr σ M base 0 m' q) = σ ^ m') ∧
      (∀ addr, addr < base ∨ base + (M + 1) * (σ + 1) ≤ addr → mem addr = st.mem addr)
  have hstep : ∀ v (s : WordRAM.State), Inv (v + 1) s.regs s.mem →
      s.regs 10 < s.regs 5 ∧
      ∃ s', Executes W P fillZeroPlaneBodyStmt (5 * σ + 11) { s with pc := s.pc + 2 } s' ∧
        Inv v s'.regs s'.mem := by
    rintro v s ⟨m, hm, hv, hr2', hr4', hr5', hr6', hr10', hr12', hpow', hpres', hfill', hframe'⟩
    have hm_le : m ≤ M := by omega
    obtain ⟨s', hrun, spres, sr2, sr4, sr5, sr6, sr10, sr12, spow, scurr, sfrm⟩ :=
      executes_fillZeroPlane_step hR hσ hm_le hEndW hPowW s
        hr2' hr4' hr5' hr6' (hpow' hm_le) hr10' hr12'
    refine ⟨by omega, s', hrun, m + 1, by omega, by omega, sr2, sr4, sr5, sr6, sr10, sr12, spow,
      fun r hr ↦ (spres r hr).trans (hpres' r hr), fun m' hm' q hq ↦ ?_, fun addr haddr ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
      · have haddr_lt_row : tableAddr σ M base 0 m' q < base + m * (σ + 1) := by
          simp only [tableAddr, Nat.zero_mul, Nat.zero_add]
          have hle : (m' + 1) * (σ + 1) ≤ m * (σ + 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.succ_mul] at hle
          omega
        rw [sfrm _ (Or.inl haddr_lt_row)]
        exact hfill' m' hlt q hq
      · exact scurr q hq
    · have hm_row : base + (m + 1) * (σ + 1) ≤ base + (M + 1) * (σ + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) base
      have h0_row : base ≤ base + m * (σ + 1) := Nat.le_add_right _ _
      rw [sfrm addr (by omega)]
      exact hframe' addr haddr
  have hinv0 : Inv (M + 1) st.regs st.mem :=
    ⟨0, Nat.zero_le _, by omega, hr2, hr4, hr5, hr6, hr10, by simpa using hr12,
      fun _ ↦ by simpa using hr9, fun _ _ ↦ rfl, fun m' hm' ↦ by omega, fun _ _ ↦ rfl⟩
  obtain ⟨st', hinvF, hrun⟩ := executes_whileLt (by omega) (by omega) Inv
    (fun regs mem ⟨m, hm, hv, _, _, hr5', _, hr10', _⟩ ↦ by omega) hstep (M + 1) st hinv0
  rcases hinvF with ⟨mF, hmF, hvF, _, _, _, _, _, hr12F, _, hpresF, hfillF, hfrmF⟩
  have hmF_eq : mF = M + 1 := by omega
  subst hmF_eq
  have hsteps_eq : (M + 1) * (5 * σ + 11 + 2) + 2 = (M + 1) * (5 * σ + 13) + 2 := by ring
  exact ⟨st', hrun.mono_steps hsteps_eq.le, hpresF, hr12F,
    fun m hm q hq ↦ by simpa [countSuffixesDP_zero_right] using hfillF m (by omega) q hq, hfrmF⟩

private lemma factorial_mul_countSuffixesDP_zero_eq {σ c d : ℕ} (hd : d ≤ σ) :
    d.factorial * countSuffixesDP σ 0 0 c = countSuffixesDP σ (σ - d) 0 (c + 1) := by
  rw [countSuffixesDP_zero_middle, show σ - (σ - d) = d by omega]
  cases c with
  | zero => simp
  | succ c' => rw [countSuffixesDP_zero_middle, Nat.sub_zero, pow_succ']

private lemma executes_fillZeroFreeRow {W : ℕ} {P : WordRAM.Program}
    (hR : 21 ≤ P.numRegs) {M K σ base c : ℕ} (hσ : 1 ≤ σ) (hc1 : 1 ≤ c) (hcK : c ≤ K)
    (hEndW : base + (K + 1) * (M + 1) * (σ + 1) + 4 ≤ W) (hPowW : σ ^ (M + K * σ) < W)
    (st : WordRAM.State)
    (hr2 : st.regs 2 = σ) (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1)
    (hr13 : st.regs 13 = c) (hr14 : st.regs 14 = base + c * ((M + 1) * (σ + 1)))
    (hr19 : st.regs 19 = base + (c - 1) * ((M + 1) * (σ + 1)))
    (hprev : st.mem (tableAddr σ M base (c - 1) 0 0) = countSuffixesDP σ 0 0 (c - 1)) :
    ∃ st', Executes W P fillZeroFreeRowStmt (6 * σ + 6) st st' ∧
      (∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → st'.regs r = st.regs r) ∧
      (∀ q ≤ σ, st'.mem (tableAddr σ M base c 0 q) = countSuffixesDP σ q 0 c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) ∨
        base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ addr → st'.mem addr = st.mem addr) := by
  have hc_sub : c - 1 + 1 = c := by omega
  have hval0_ltW : countSuffixesDP σ 0 0 (c - 1) < W :=
    lt_of_le_of_lt ((countSuffixesDP_le_pow hσ (c - 1) 0 0 (Nat.zero_le _)).trans
      (Nat.pow_le_pow_right hσ (by
        rw [Nat.zero_add]
        exact le_trans (Nat.mul_le_mul_right σ (by omega)) (Nat.le_add_left _ M)))) hPowW
  have haddr_σ_lt : tableAddr σ M base c 0 σ < base + (K + 1) * (M + 1) * (σ + 1) :=
    tableAddr_lt_end hcK (Nat.zero_le M) le_rfl
  have hr19_eq : st.regs 19 = tableAddr σ M base (c - 1) 0 0 := by
    simp [tableAddr, hr19, Nat.mul_assoc]
  have hr19_ltW : st.regs 19 < W := by
    have := tableAddr_lt_end (σ := σ) (M := M) (base := base) (c := c - 1) (m := 0) (q := 0)
      (K := K) (by omega) (Nat.zero_le M) (Nat.zero_le σ)
    rw [hr19_eq]; omega
  let preIs : List WordRAM.Instr :=
    [.loadInd 9 19, .add 12 14 2, .storeInd 12 9, .loadConst 11 1]
  let st1 := execState preIs st
  have hpre : Executes W P (.block preIs) 4 st st1 :=
    executes_block_of_guard preIs st (by
      have hsub1 : base + c * ((M + 1) * (σ + 1)) + σ = tableAddr σ M base c 0 σ := by
        simp [tableAddr, Nat.mul_assoc]
      dsimp only [preIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hr19_eq, hprev, hr14, hr2, hsub1, and_true]
      repeat' constructor <;> omega)
  have hs1_9 : st1.regs 9 = countSuffixesDP σ 0 0 (c - 1) := by
    simp [st1, preIs, hr19_eq, hprev]
  have hs1_11 : st1.regs 11 = 1 := by simp [st1, preIs]
  have hs1_12 : st1.regs 12 = tableAddr σ M base c 0 σ := by
    simp [st1, preIs, hr14, hr2, tableAddr, Nat.mul_assoc]
  have hs1_r : ∀ r, r ≠ 9 ∧ r ≠ 11 ∧ r ≠ 12 → st1.regs r = st.regs r := fun r hr ↦ by
    simp [st1, preIs, hr.1, hr.2.1, hr.2.2]
  have hs1_mem : st1.mem = Function.update st.mem (tableAddr σ M base c 0 σ)
      (countSuffixesDP σ 0 0 (c - 1)) := by
    simp only [st1, preIs, execState_cons, execState_nil, stepState_def, Function.update_self,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, hr14, hr2]
    rw [hr19_eq, hprev]
    simp [tableAddr, Nat.mul_assoc]
  clear_value st1
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ d, 1 ≤ d ∧ d ≤ σ + 1 ∧ (σ + 1) - d = v ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 6 = σ + 1 ∧ regs 11 = d ∧
      regs 9 = (d - 1).factorial * countSuffixesDP σ 0 0 (c - 1) ∧
      regs 12 = tableAddr σ M base c 0 (σ - (d - 1)) ∧
      (∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → regs r = st.regs r) ∧
      (∀ d' < d, mem (tableAddr σ M base c 0 (σ - d')) = countSuffixesDP σ (σ - d') 0 c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) ∨
        base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ addr → mem addr = st.mem addr)
  have hstep : ∀ v (t : WordRAM.State), Inv (v + 1) t.regs t.mem →
      t.regs 11 < t.regs 6 ∧
      ∃ t', Executes W P
        (.block [.sub 12 12 4, .mul 9 9 11, .storeInd 12 9, .add 11 11 4]) 4
          { t with pc := t.pc + 2 } t' ∧ Inv v t'.regs t'.mem := by
    rintro v t ⟨d, hd1, hdσ, hv, tr2, tr4, tr6, tr11, tr9, tr12, tpres, tfill, tfrm⟩
    have hd_le : d ≤ σ := by omega
    have hmul_eq : (d - 1).factorial * countSuffixesDP σ 0 0 (c - 1) * d =
        d.factorial * countSuffixesDP σ 0 0 (c - 1) := by
      have hfac : d * (d - 1).factorial = d.factorial := Nat.mul_factorial_pred (by omega)
      calc (d - 1).factorial * countSuffixesDP σ 0 0 (c - 1) * d
          = (d * (d - 1).factorial) * countSuffixesDP σ 0 0 (c - 1) := by ring
        _ = d.factorial * countSuffixesDP σ 0 0 (c - 1) := by rw [hfac]
    have hcs_eq : d.factorial * countSuffixesDP σ 0 0 (c - 1) = countSuffixesDP σ (σ - d) 0 c := by
      simpa [hc_sub] using factorial_mul_countSuffixesDP_zero_eq (c := c - 1) hd_le
    have hcs_ltW : countSuffixesDP σ (σ - d) 0 c < W :=
      lt_of_le_of_lt ((countSuffixesDP_le_pow hσ c 0 (σ - d) (by omega)).trans
        (Nat.pow_le_pow_right hσ (Nat.add_le_add (Nat.zero_le M)
          (Nat.mul_le_mul_right σ hcK)))) hPowW
    have hmul_ltW : (d - 1).factorial * countSuffixesDP σ 0 0 (c - 1) * d < W := by
      rw [hmul_eq, hcs_eq]; exact hcs_ltW
    have haddr_new : tableAddr σ M base c 0 (σ - (d - 1)) - 1 = tableAddr σ M base c 0 (σ - d) :=
      tableAddr_sub_one hd1 hd_le
    have haddr_new_lt : tableAddr σ M base c 0 (σ - d) < base + (K + 1) * (M + 1) * (σ + 1) :=
      tableAddr_lt_end hcK (Nat.zero_le M) (by omega)
    have hsub_ge1 : 1 ≤ tableAddr σ M base c 0 (σ - (d - 1)) := by
      simp only [tableAddr]; omega
    have hd1_ltW : d + 1 < W := by
      have h1 : d + 1 ≤ σ + 1 := by omega
      have h2 : σ + 1 ≤ (K + 1) * (M + 1) * (σ + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos M))
      omega
    let t' := execState [.sub 12 12 4, .mul 9 9 11, .storeInd 12 9, .add 11 11 4]
      { t with pc := t.pc + 2 }
    have hb : Executes W P
        (.block [.sub 12 12 4, .mul 9 9 11, .storeInd 12 9, .add 11 11 4]) 4
        { t with pc := t.pc + 2 } t' :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, tr12, tr4, tr9, tr11, and_true]
        repeat' constructor <;> omega)
    have ht'_2 : t'.regs 2 = σ := by simp [t', tr2]
    have ht'_4 : t'.regs 4 = 1 := by simp [t', tr4]
    have ht'_6 : t'.regs 6 = σ + 1 := by simp [t', tr6]
    have ht'_11 : t'.regs 11 = d + 1 := by simp [t', tr11, tr4]
    have ht'_9 : t'.regs 9 = d.factorial * countSuffixesDP σ 0 0 (c - 1) := by
      simp [t', tr9, tr11, hmul_eq]
    have ht'_12 : t'.regs 12 = tableAddr σ M base c 0 (σ - d) := by
      simp [t', tr12, tr4, haddr_new]
    have ht'_pres : ∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → t'.regs r = st.regs r := by
      intro r hr
      simp only [t', execState_cons, execState_nil, stepState_def]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact tpres r hr
    have ht'_mem : t'.mem = Function.update t.mem (tableAddr σ M base c 0 (σ - d))
        (countSuffixesDP σ (σ - d) 0 c) := by
      simp [t', tr12, tr4, tr9, tr11, haddr_new, hmul_eq, hcs_eq]
    clear_value t'
    refine ⟨by omega, t', hb, d + 1, by omega, by omega, by omega, ht'_2, ht'_4, ht'_6, ht'_11,
      by simpa [Nat.add_sub_cancel] using ht'_9, by simpa [Nat.add_sub_cancel] using ht'_12,
      ht'_pres, fun d' hd' ↦ ?_, fun addr haddr ↦ ?_⟩
    · rw [ht'_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hlt | rfl
      · rw [Function.update_of_ne (by simp only [tableAddr]; omega)]
        exact tfill d' hlt
      · rw [Function.update_self]
    · have hlo : base + c * ((M + 1) * (σ + 1)) ≤ tableAddr σ M base c 0 (σ - d) := by
        simp [tableAddr, Nat.mul_assoc]
      have hhi : tableAddr σ M base c 0 (σ - d) < base + c * ((M + 1) * (σ + 1)) + (σ + 1) := by
        simp [tableAddr, Nat.mul_assoc]
      rw [ht'_mem, Function.update_of_ne (by omega)]
      exact tfrm addr haddr
  have hinv0 : Inv σ st1.regs st1.mem :=
    ⟨1, le_rfl, by omega, by omega,
      by rw [hs1_r 2 (by decide), hr2], by rw [hs1_r 4 (by decide), hr4],
      by rw [hs1_r 6 (by decide), hr6], hs1_11, by simpa using hs1_9,
      by simpa using hs1_12, fun r hr ↦ hs1_r r (by omega),
      fun d' hd' ↦ by
        have hd0 : d' = 0 := by omega
        subst hd0; rw [hs1_mem, Nat.sub_zero, Function.update_self]
        simpa [hc_sub] using
          factorial_mul_countSuffixesDP_zero_eq (c := c - 1) (d := 0) (Nat.zero_le _),
      fun addr haddr ↦ by
        have hlo : base + c * ((M + 1) * (σ + 1)) ≤ tableAddr σ M base c 0 σ := by
          simp [tableAddr, Nat.mul_assoc]
        have hhi : tableAddr σ M base c 0 σ < base + c * ((M + 1) * (σ + 1)) + (σ + 1) := by
          simp [tableAddr, Nat.mul_assoc]
        rw [hs1_mem, Function.update_of_ne (by omega)]⟩
  obtain ⟨st2, hinv2, hrun2⟩ := executes_whileLt (by omega) (by omega) Inv
    (fun regs mem ⟨d, _, hdσ, hv, _, _, tr6, tr11, _⟩ ↦ by omega) hstep σ st1 hinv0
  rcases hinv2 with ⟨d2, hd1, hdσ, hv, _, _, _, _, _, _, hpres2, hfill2, hfrm2⟩
  have hd2_eq : d2 = σ + 1 := by omega
  subst hd2_eq
  refine ⟨st2, (executes_seq hpre hrun2).mono_steps (by omega), hpres2, fun q hq ↦ ?_, hfrm2⟩
  simpa [show σ - (σ - q) = q by omega] using hfill2 (σ - q) (by omega)

private lemma executes_fillPosFreeInner {W : ℕ} {P : WordRAM.Program}
    (hR : 21 ≤ P.numRegs) {M K σ base c m : ℕ} (hσ : 1 ≤ σ) (hc1 : 1 ≤ c) (hcK : c ≤ K)
    (hm1 : 1 ≤ m) (hm_le : m ≤ M)
    (hEndW : base + (K + 1) * (M + 1) * (σ + 1) + 4 ≤ W) (hPowW : σ ^ (M + K * σ) < W)
    (st : WordRAM.State)
    (hr2 : st.regs 2 = σ) (hr4 : st.regs 4 = 1) (hr5 : st.regs 5 = M + 1)
    (hr6 : st.regs 6 = σ + 1) (hr9 : st.regs 9 = countSuffixesDP σ σ m c)
    (hr10 : st.regs 10 = m) (hr11 : st.regs 11 = 1)
    (hr12 : st.regs 12 = tableAddr σ M base c m σ)
    (hr15 : st.regs 15 = base + c * ((M + 1) * (σ + 1)) + m * (σ + 1))
    (hr16 : st.regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + m * (σ + 1))
    (hfill : ∀ m' < m, ∀ q ≤ σ, st.mem (tableAddr σ M base c m' q) = countSuffixesDP σ q m' c)
    (hσ_mem : st.mem (tableAddr σ M base c m σ) = countSuffixesDP σ σ m c) :
    ∃ st', Executes W P (.whileLt 11 6 fillPosFreeInnerStmt) (11 * σ + 2) st st' ∧
      (∀ r, (r ≤ 8 ∨ r = 10 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 19 ∨ 21 ≤ r) →
        st'.regs r = st.regs r) ∧
      (∀ m' < m, ∀ q ≤ σ, st'.mem (tableAddr σ M base c m' q) = countSuffixesDP σ q m' c) ∧
      (∀ q ≤ σ, st'.mem (tableAddr σ M base c m q) = countSuffixesDP σ q m c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → st'.mem addr = st.mem addr) := by
  let InvD (u : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ d, 1 ≤ d ∧ d ≤ σ + 1 ∧ (σ + 1) - d = u ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 5 = M + 1 ∧ regs 6 = σ + 1 ∧
      regs 10 = m ∧ regs 11 = d ∧
      regs 9 = countSuffixesDP σ (σ - (d - 1)) m c ∧
      regs 12 = tableAddr σ M base c m (σ - (d - 1)) ∧
      regs 15 = base + c * ((M + 1) * (σ + 1)) + m * (σ + 1) ∧
      regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + m * (σ + 1) ∧
      (∀ r, (r ≤ 8 ∨ r = 10 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 19 ∨ 21 ≤ r) →
        regs r = st.regs r) ∧
      (∀ m' < m, ∀ q ≤ σ, mem (tableAddr σ M base c m' q) = countSuffixesDP σ q m' c) ∧
      (∀ d' < d, mem (tableAddr σ M base c m (σ - d')) = countSuffixesDP σ (σ - d') m c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → mem addr = st.mem addr)
  have hstepD : ∀ u (t : WordRAM.State), InvD (u + 1) t.regs t.mem →
      t.regs 11 < t.regs 6 ∧
      ∃ t', Executes W P fillPosFreeInnerStmt 9 { t with pc := t.pc + 2 } t' ∧
        InvD u t'.regs t'.mem := by
    rintro u t ⟨d, hd1, hdσ, hu, tr2, tr4, tr5, tr6, tr10, tr11, tr9, tr12, tr15, tr16,
      tpres, tfill, tcur, tfrm⟩
    have hd_le : d ≤ σ := by omega
    let q := σ - d
    have hq_lt : q < σ := by omega
    have hq1_eq : σ - (d - 1) = q + 1 := by omega
    have haddr_q : tableAddr σ M base c m (σ - (d - 1)) - 1 = tableAddr σ M base c m q :=
      tableAddr_sub_one hd1 hd_le
    have haddr_prev : tableAddr σ M base c m q - (σ + 1) = tableAddr σ M base c (m - 1) q :=
      tableAddr_sub_row hm1
    have haddr_q_lt : tableAddr σ M base c m q < base + (K + 1) * (M + 1) * (σ + 1) :=
      tableAddr_lt_end (K := K) hcK hm_le (by omega)
    have haddr_q_ltW : tableAddr σ M base c m q < W := by omega
    have hsub1_ge : 1 ≤ tableAddr σ M base c m (σ - (d - 1)) := by
      simp only [tableAddr]; omega
    have hsub2_ge : σ + 1 ≤ tableAddr σ M base c m q := by
      simp only [tableAddr]
      have hpos : 1 ≤ c * (M + 1) + m := by omega
      have hle : 1 * (σ + 1) ≤ (c * (M + 1) + m) * (σ + 1) := Nat.mul_le_mul_right _ hpos
      omega
    have hprev_val : t.mem (tableAddr σ M base c (m - 1) q) =
        countSuffixesDP σ q (m - 1) c := tfill (m - 1) (by omega) q (by omega)
    have hdp_step : d * countSuffixesDP σ (q + 1) m c + q * countSuffixesDP σ q (m - 1) c =
        countSuffixesDP σ q m c := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel, countSuffixesDP_step hq_lt m' c', show σ - q = d by omega]
    have hdp_ltW : countSuffixesDP σ q m c < W :=
      lt_of_le_of_lt ((countSuffixesDP_le_pow hσ c m q (by omega)).trans
        (Nat.pow_le_pow_right hσ (Nat.add_le_add hm_le (Nat.mul_le_mul_right σ hcK)))) hPowW
    have hprev_val_ltW : countSuffixesDP σ q (m - 1) c < W :=
      lt_of_le_of_lt ((countSuffixesDP_le_pow hσ c (m - 1) q (by omega)).trans
        (Nat.pow_le_pow_right hσ (Nat.add_le_add (by omega) (Nat.mul_le_mul_right σ hcK))))
        hPowW
    have hmul1_ltW : q * countSuffixesDP σ q (m - 1) c < W := by omega
    have hmul2_ltW : d * countSuffixesDP σ (q + 1) m c < W := by omega
    have hd1_ltW : d + 1 < W := by
      have h1 : d + 1 ≤ σ + 1 := by omega
      have h2 : σ + 1 ≤ (K + 1) * (M + 1) * (σ + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos M))
      omega
    let b1 : List WordRAM.Instr :=
      [.sub 12 12 4, .sub 17 12 6, .loadInd 17 17, .sub 20 2 11]
    let b2 : List WordRAM.Instr :=
      [.mul 17 20 17, .mul 18 11 9, .add 9 18 17, .storeInd 12 9, .add 11 11 4]
    let t1 := execState b1 { t with pc := t.pc + 2 }
    have hb1 : Executes W P (.block b1) 4 { t with pc := t.pc + 2 } t1 :=
      executes_block_of_guard b1 _ (by
        dsimp only [b1]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, tr12, tr4, tr6, tr2, tr11, haddr_q, haddr_prev, hprev_val,
          and_true]
        repeat' constructor <;> omega)
    have ht1_12 : t1.regs 12 = tableAddr σ M base c m q := by
      simp [t1, b1, tr12, tr4, haddr_q]
    have ht1_17 : t1.regs 17 = countSuffixesDP σ q (m - 1) c := by
      simp [t1, b1, tr12, tr4, tr6, haddr_q, haddr_prev, hprev_val]
    have ht1_20 : t1.regs 20 = q := by simp [t1, b1, tr2, tr11, q]
    have ht1_r : ∀ r, r ≠ 12 ∧ r ≠ 17 ∧ r ≠ 20 → t1.regs r = t.regs r := fun r hr ↦ by
      simp [t1, b1, hr.1, hr.2.1, hr.2.2]
    have ht1_mem : t1.mem = t.mem := rfl
    clear_value t1
    let t2 := execState b2 t1
    have hb2 : Executes W P (.block b2) 5 t1 t2 :=
      executes_block_of_guard b2 t1 (by
        dsimp only [b2]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, ht1_r 9 (by decide), ht1_r 11 (by decide),
          ht1_r 4 (by decide), tr9, tr11, tr4, hq1_eq, ht1_12, ht1_17, ht1_20, and_true]
        rw [hdp_step]
        repeat' constructor <;> omega)
    have ht2_r : ∀ r, r ≠ 9 ∧ r ≠ 11 ∧ r ≠ 17 ∧ r ≠ 18 → t2.regs r = t1.regs r := fun r hr ↦ by
      simp [t2, b2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    have ht2_9 : t2.regs 9 = countSuffixesDP σ q m c := by
      simp [t2, b2, ht1_r 9 (by decide), ht1_r 11 (by decide), tr9, tr11, hq1_eq,
        ht1_17, ht1_20, hdp_step]
    have ht2_11 : t2.regs 11 = d + 1 := by
      simp [t2, b2, ht1_r 11 (by decide), ht1_r 4 (by decide), tr11, tr4]
    have ht2_mem : t2.mem = Function.update t.mem (tableAddr σ M base c m q)
        (countSuffixesDP σ q m c) := by
      simp [t2, b2, ht1_mem, ht1_12, ht1_r 9 (by decide), ht1_r 11 (by decide), tr9, tr11,
        hq1_eq, ht1_17, ht1_20, hdp_step]
    have ht2_12 : t2.regs 12 = tableAddr σ M base c m q :=
      (ht2_r 12 (by decide)).trans ht1_12
    clear_value t2
    have hlo_q : base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ tableAddr σ M base c m q :=
      tableAddr_ge_row hm1
    have hhi_q : tableAddr σ M base c m q < base + (c + 1) * ((M + 1) * (σ + 1)) := by
      have := tableAddr_lt_end (σ := σ) (M := M) (base := base) (c := c) (m := m) (q := q)
        (K := c) le_rfl hm_le (by omega)
      rwa [Nat.mul_assoc (c + 1)] at this
    refine ⟨by omega, t2, Executes.mono_steps (executes_seq hb1 hb2) (by omega),
      d + 1, by omega, by omega, by omega,
      (ht2_r 2 (by decide)).trans ((ht1_r 2 (by decide)).trans tr2),
      (ht2_r 4 (by decide)).trans ((ht1_r 4 (by decide)).trans tr4),
      (ht2_r 5 (by decide)).trans ((ht1_r 5 (by decide)).trans tr5),
      (ht2_r 6 (by decide)).trans ((ht1_r 6 (by decide)).trans tr6),
      (ht2_r 10 (by decide)).trans ((ht1_r 10 (by decide)).trans tr10),
      ht2_11, by simpa [Nat.add_sub_cancel] using ht2_9,
      by simpa [Nat.add_sub_cancel, q] using ht2_12,
      (ht2_r 15 (by decide)).trans ((ht1_r 15 (by decide)).trans tr15),
      (ht2_r 16 (by decide)).trans ((ht1_r 16 (by decide)).trans tr16),
      fun r hr ↦ (ht2_r r (by omega)).trans ((ht1_r r (by omega)).trans (tpres r hr)),
      fun m' hm' q' hq' ↦ ?_, fun d' hd' ↦ ?_, fun addr haddr ↦ ?_⟩
    · rw [ht2_mem, Function.update_of_ne]
      · exact tfill m' hm' q' hq'
      · intro heq
        have hinj := tableAddr_injective (σ := σ) (M := M) (base := base)
          (le_trans (le_of_lt hm') hm_le) hm_le hq' (by omega) heq
        omega
    · rw [ht2_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hlt | rfl
      · rw [Function.update_of_ne (by simp only [tableAddr]; omega)]
        exact tcur d' hlt
      · rw [Function.update_self]
    · rw [ht2_mem, Function.update_of_ne (by omega)]
      exact tfrm addr haddr
  have hinvD0 : InvD σ st.regs st.mem :=
    ⟨1, le_rfl, by omega, by omega, hr2, hr4, hr5, hr6, hr10, hr11,
      by simpa using hr9, by simpa using hr12, hr15, hr16, fun _ _ ↦ rfl, hfill,
      fun d' hd' ↦ by
        have hd0 : d' = 0 := by omega
        subst hd0; simpa using hσ_mem,
      fun _ _ ↦ rfl⟩
  obtain ⟨st', hinvD, hrunD⟩ := executes_whileLt (by omega) (by omega) InvD
    (fun regs mem ⟨d, _, hdσ, hv, _, _, _, hr6', _, hr11', _⟩ ↦ by omega) hstepD σ st hinvD0
  rcases hinvD with ⟨d2, _, hdσ2, hv2, _, _, _, _, _, _, _, _, _, _, spres, sfill, scur, sfrm⟩
  have hd2_eq : d2 = σ + 1 := by omega
  subst hd2_eq
  refine ⟨st', hrunD.mono_steps (by omega), spres, sfill, fun q hq ↦ ?_, sfrm⟩
  simpa [show σ - (σ - q) = q by omega] using scur (σ - q) (by omega)

private lemma executes_fillPosFreeRows {W : ℕ} {P : WordRAM.Program}
    (hR : 21 ≤ P.numRegs) {M K σ base c : ℕ} (hσ : 1 ≤ σ) (hc1 : 1 ≤ c) (hcK : c ≤ K)
    (hEndW : base + (K + 1) * (M + 1) * (σ + 1) + 4 ≤ W) (hPowW : σ ^ (M + K * σ) < W)
    (st : WordRAM.State)
    (hr2 : st.regs 2 = σ) (hr4 : st.regs 4 = 1) (hr5 : st.regs 5 = M + 1) (hr6 : st.regs 6 = σ + 1)
    (hr13 : st.regs 13 = c) (hr14 : st.regs 14 = base + c * ((M + 1) * (σ + 1)))
    (hr19 : st.regs 19 = base + (c - 1) * ((M + 1) * (σ + 1)))
    (hprev : ∀ m ≤ M, ∀ q ≤ σ,
      st.mem (tableAddr σ M base (c - 1) m q) = countSuffixesDP σ q m (c - 1))
    (hrow0 : ∀ q ≤ σ, st.mem (tableAddr σ M base c 0 q) = countSuffixesDP σ q 0 c) :
    ∃ st', Executes W P fillPosFreeRowsStmt (M * (11 * σ + 11) + 5) st st' ∧
      (∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → st'.regs r = st.regs r) ∧
      (∀ m ≤ M, ∀ q ≤ σ, st'.mem (tableAddr σ M base c m q) = countSuffixesDP σ q m c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → st'.mem addr = st.mem addr) := by
  let initIs : List WordRAM.Instr := [.loadConst 10 1, .add 15 14 6, .add 16 19 6]
  have h14_lt : st.regs 14 + st.regs 6 < W := by
    rw [hr14, hr6]
    have h1 : c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
      calc c * ((M + 1) * (σ + 1)) + (σ + 1)
          ≤ K * ((M + 1) * (σ + 1)) + (M + 1) * (σ + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hcK) (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
        _ = (K + 1) * (M + 1) * (σ + 1) := by ring
    omega
  have h19_lt : st.regs 19 + st.regs 6 < W := by
    rw [hr19, hr6]
    have h1 : (c - 1) * ((M + 1) * (σ + 1)) + (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
      calc (c - 1) * ((M + 1) * (σ + 1)) + (σ + 1)
          ≤ K * ((M + 1) * (σ + 1)) + (M + 1) * (σ + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
              (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
        _ = (K + 1) * (M + 1) * (σ + 1) := by ring
    omega
  let st1 := execState initIs st
  have hinit : Executes W P (.block initIs) 3 st st1 :=
    executes_block_of_guard initIs st (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hr14, hr6, hr19, and_true]
      repeat' constructor <;> omega)
  have hs1_10 : st1.regs 10 = 1 := by simp [st1, initIs]
  have hs1_15 : st1.regs 15 = base + c * ((M + 1) * (σ + 1)) + (σ + 1) := by
    simp [st1, initIs, hr14, hr6]
  have hs1_16 : st1.regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + (σ + 1) := by
    simp [st1, initIs, hr19, hr6]
  have hs1_r : ∀ r, r ≠ 10 ∧ r ≠ 15 ∧ r ≠ 16 → st1.regs r = st.regs r := fun r hr ↦ by
    simp [st1, initIs, hr.1, hr.2.1, hr.2.2]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ m, 1 ≤ m ∧ m ≤ M + 1 ∧ (M + 1) - m = v ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 5 = M + 1 ∧ regs 6 = σ + 1 ∧
      regs 10 = m ∧
      regs 15 = base + c * ((M + 1) * (σ + 1)) + m * (σ + 1) ∧
      regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + m * (σ + 1) ∧
      (∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → regs r = st.regs r) ∧
      (∀ m' < m, ∀ q ≤ σ, mem (tableAddr σ M base c m' q) = countSuffixesDP σ q m' c) ∧
      (∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → mem addr = st.mem addr)
  have hstep : ∀ v (s : WordRAM.State), Inv (v + 1) s.regs s.mem →
      s.regs 10 < s.regs 5 ∧
      ∃ s', Executes W P
        (.seq (.block [.loadInd 9 16, .add 12 15 2, .storeInd 12 9, .loadConst 11 1])
          (.seq (.whileLt 11 6 fillPosFreeInnerStmt)
            (.block [.add 10 10 4, .add 15 15 6, .add 16 16 6])))
        (11 * σ + 9) { s with pc := s.pc + 2 } s' ∧ Inv v s'.regs s'.mem := by
    rintro v s ⟨m, hm1, hmM, hv, sr2, sr4, sr5, sr6, sr10, sr15, sr16, spres, sfill, sfrm⟩
    have hm_le : m ≤ M := by omega
    have hprev_addr : s.regs 16 = tableAddr σ M base (c - 1) m 0 := by
      rw [sr16]; simp only [tableAddr]; ring
    have hprev_mem : s.mem (tableAddr σ M base (c - 1) m 0) = countSuffixesDP σ 0 m (c - 1) := by
      rw [sfrm _ (Or.inl (by
        simp only [tableAddr]
        have hc_mul : (c - 1) * (M + 1) + (M + 1) = c * (M + 1) := by
          calc (c - 1) * (M + 1) + (M + 1) = (c - 1 + 1) * (M + 1) := by ring
            _ = c * (M + 1) := by rw [Nat.sub_add_cancel hc1]
        have h1 : (c - 1) * (M + 1) + m + 1 ≤ c * (M + 1) := by omega
        have hmul : ((c - 1) * (M + 1) + m) * (σ + 1) < c * ((M + 1) * (σ + 1)) := by
          calc ((c - 1) * (M + 1) + m) * (σ + 1)
              < ((c - 1) * (M + 1) + m + 1) * (σ + 1) := by rw [Nat.succ_mul]; omega
            _ ≤ (c * (M + 1)) * (σ + 1) := Nat.mul_le_mul_right _ h1
            _ = c * ((M + 1) * (σ + 1)) := Nat.mul_assoc c _ _
        omega))]
      exact hprev m hm_le 0 (Nat.zero_le _)
    have hprev_ltW : countSuffixesDP σ 0 m (c - 1) < W :=
      lt_of_le_of_lt ((countSuffixesDP_le_pow hσ (c - 1) m 0 (Nat.zero_le _)).trans
        (Nat.pow_le_pow_right hσ (Nat.add_le_add hm_le (Nat.mul_le_mul_right σ (by omega)))))
        hPowW
    have haddr_σ_lt : tableAddr σ M base c m σ < base + (K + 1) * (M + 1) * (σ + 1) :=
      tableAddr_lt_end (K := K) hcK hm_le le_rfl
    have haddr_σ_ltW : tableAddr σ M base c m σ < W := by omega
    have haddr_prev_ltW : tableAddr σ M base (c - 1) m 0 < W :=
      lt_of_lt_of_le (tableAddr_lt_end (K := K) (by omega) hm_le (Nat.zero_le _)) (by omega)
    have hpre_15_σ : s.regs 15 + s.regs 2 = tableAddr σ M base c m σ := by
      rw [sr15, sr2]; simp only [tableAddr]; ring
    have h1_ltW : 1 < W := by
      have : 1 ≤ (K + 1) * (M + 1) * (σ + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos M)) (by omega)
      omega
    let preIs : List WordRAM.Instr :=
      [.loadInd 9 16, .add 12 15 2, .storeInd 12 9, .loadConst 11 1]
    let s1 := execState preIs { s with pc := s.pc + 2 }
    have hs1 : Executes W P (.block preIs) 4 { s with pc := s.pc + 2 } s1 :=
      executes_block_of_guard preIs _ (by
        dsimp only [preIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hprev_addr, hprev_mem, hpre_15_σ, and_true]
        repeat' constructor <;> omega)
    have hs1_9_raw : s1.regs 9 = countSuffixesDP σ 0 m (c - 1) := by
      simp [s1, preIs, hprev_addr, hprev_mem]
    have hs1_mem_raw : s1.mem = Function.update s.mem (tableAddr σ M base c m σ)
        (countSuffixesDP σ 0 m (c - 1)) := by
      simp [s1, preIs, hprev_addr, hprev_mem, hpre_15_σ]
    have hs1_9 : s1.regs 9 = countSuffixesDP σ σ m c := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simpa [countSuffixesDP_sigma] using hs1_9_raw
    have hs1_11 : s1.regs 11 = 1 := by simp [s1, preIs]
    have hs1_12 : s1.regs 12 = tableAddr σ M base c m σ := by
      simp [s1, preIs, hpre_15_σ]
    have hs1_r : ∀ r, r ≠ 9 ∧ r ≠ 11 ∧ r ≠ 12 → s1.regs r = s.regs r := fun r hr ↦ by
      simp [s1, preIs, hr.1, hr.2.1, hr.2.2]
    have hs1_mem : s1.mem = Function.update s.mem (tableAddr σ M base c m σ)
        (countSuffixesDP σ σ m c) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simpa [countSuffixesDP_sigma] using hs1_mem_raw
    clear_value s1
    have hs1_fill : ∀ m' < m, ∀ q ≤ σ,
        s1.mem (tableAddr σ M base c m' q) = countSuffixesDP σ q m' c := by
      intro m' hm' q' hq'
      rw [hs1_mem, Function.update_of_ne]
      · exact sfill m' hm' q' hq'
      · intro heq
        have hinj := tableAddr_injective (σ := σ) (M := M) (base := base)
          (le_trans (le_of_lt hm') hm_le) hm_le hq' le_rfl heq
        omega
    have hs1_σ_mem : s1.mem (tableAddr σ M base c m σ) = countSuffixesDP σ σ m c := by
      rw [hs1_mem, Function.update_self]
    have hs1_frm : ∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → s1.mem addr = st.mem addr := by
      intro addr haddr
      have hlo : base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ tableAddr σ M base c m σ :=
        tableAddr_ge_row hm1
      have hhi : tableAddr σ M base c m σ < base + (c + 1) * ((M + 1) * (σ + 1)) := by
        have := tableAddr_lt_end (σ := σ) (M := M) (base := base) (K := c) le_rfl hm_le le_rfl
        rwa [Nat.mul_assoc (c + 1)] at this
      rw [hs1_mem, Function.update_of_ne (by omega)]
      exact sfrm addr haddr
    obtain ⟨s2, hrunD, s2pres_raw, s2fill, s2cur, s2frm_raw⟩ := executes_fillPosFreeInner
      hR hσ hc1 hcK hm1 hm_le hEndW hPowW s1
      (by rw [hs1_r 2 (by decide), sr2]) (by rw [hs1_r 4 (by decide), sr4])
      (by rw [hs1_r 5 (by decide), sr5]) (by rw [hs1_r 6 (by decide), sr6]) hs1_9
      (by rw [hs1_r 10 (by decide), sr10]) hs1_11 hs1_12
      (by rw [hs1_r 15 (by decide), sr15]) (by rw [hs1_r 16 (by decide), sr16])
      hs1_fill hs1_σ_mem
    have s2r2 : s2.regs 2 = σ := (s2pres_raw 2 (by omega)).trans ((hs1_r 2 (by decide)).trans sr2)
    have s2r4 : s2.regs 4 = 1 := (s2pres_raw 4 (by omega)).trans ((hs1_r 4 (by decide)).trans sr4)
    have s2r5 : s2.regs 5 = M + 1 :=
      (s2pres_raw 5 (by omega)).trans ((hs1_r 5 (by decide)).trans sr5)
    have s2r6 : s2.regs 6 = σ + 1 :=
      (s2pres_raw 6 (by omega)).trans ((hs1_r 6 (by decide)).trans sr6)
    have s2r10 : s2.regs 10 = m :=
      (s2pres_raw 10 (by omega)).trans ((hs1_r 10 (by decide)).trans sr10)
    have s2r15 : s2.regs 15 = base + c * ((M + 1) * (σ + 1)) + m * (σ + 1) :=
      (s2pres_raw 15 (by omega)).trans ((hs1_r 15 (by decide)).trans sr15)
    have s2r16 : s2.regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + m * (σ + 1) :=
      (s2pres_raw 16 (by omega)).trans ((hs1_r 16 (by decide)).trans sr16)
    have s2pres : ∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) →
        s2.regs r = st.regs r := fun r hr ↦
      (s2pres_raw r (by omega)).trans ((hs1_r r (by omega)).trans (spres r hr))
    have s2frm : ∀ addr, addr < base + c * ((M + 1) * (σ + 1)) + (σ + 1) ∨
        base + (c + 1) * ((M + 1) * (σ + 1)) ≤ addr → s2.mem addr = st.mem addr := fun addr haddr ↦
      (s2frm_raw addr haddr).trans (hs1_frm addr haddr)
    have hs2_15_ltW : s2.regs 15 + s2.regs 6 < W := by
      rw [s2r15, s2r6]
      have h1 : (c * (M + 1) + (m + 1)) * (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
        calc (c * (M + 1) + (m + 1)) * (σ + 1)
            ≤ (K * (M + 1) + (M + 1)) * (σ + 1) :=
              Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hcK) (by omega))
          _ = (K + 1) * (M + 1) * (σ + 1) := by ring
      have h2 : c * ((M + 1) * (σ + 1)) + m * (σ + 1) + (σ + 1) =
          (c * (M + 1) + (m + 1)) * (σ + 1) := by ring
      omega
    have hs2_16_ltW : s2.regs 16 + s2.regs 6 < W := by
      rw [s2r16, s2r6]
      have h1 : (c - 1) * ((M + 1) * (σ + 1)) + (m + 1) * (σ + 1) ≤
          (K + 1) * (M + 1) * (σ + 1) := by
        calc (c - 1) * ((M + 1) * (σ + 1)) + (m + 1) * (σ + 1)
            ≤ K * ((M + 1) * (σ + 1)) + (M + 1) * (σ + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
                (Nat.mul_le_mul_right _ (by omega))
          _ = (K + 1) * (M + 1) * (σ + 1) := by ring
      have h2 : (c - 1) * ((M + 1) * (σ + 1)) + m * (σ + 1) + (σ + 1) =
          (c - 1) * ((M + 1) * (σ + 1)) + (m + 1) * (σ + 1) := by ring
      omega
    have hm1_ltW : m + 1 < W := by
      have : m + 1 ≤ (K + 1) * (M + 1) * (σ + 1) :=
        (by omega : m + 1 ≤ M + 1).trans
          ((Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans
            (Nat.le_mul_of_pos_right _ (by omega)))
      omega
    let tailIs : List WordRAM.Instr := [.add 10 10 4, .add 15 15 6, .add 16 16 6]
    let s3 := execState tailIs s2
    have hs3 : Executes W P (.block tailIs) 3 s2 s3 :=
      executes_block_of_guard tailIs s2 (by
        dsimp only [tailIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, s2r10, s2r4, s2r15, s2r6, s2r16, and_true]
        repeat' constructor <;> omega)
    have hs3_2 : s3.regs 2 = σ := by simp [s3, tailIs, s2r2]
    have hs3_4 : s3.regs 4 = 1 := by simp [s3, tailIs, s2r4]
    have hs3_5 : s3.regs 5 = M + 1 := by simp [s3, tailIs, s2r5]
    have hs3_6 : s3.regs 6 = σ + 1 := by simp [s3, tailIs, s2r6]
    have hs3_10 : s3.regs 10 = m + 1 := by simp [s3, tailIs, s2r10, s2r4]
    have hs3_15 : s3.regs 15 = base + c * ((M + 1) * (σ + 1)) + (m + 1) * (σ + 1) := by
      simp [s3, tailIs, s2r15, s2r6, Nat.succ_mul, Nat.add_assoc]
    have hs3_16 : s3.regs 16 = base + (c - 1) * ((M + 1) * (σ + 1)) + (m + 1) * (σ + 1) := by
      simp [s3, tailIs, s2r16, s2r6, Nat.succ_mul, Nat.add_assoc]
    have hs3_pres : ∀ r, (r ≤ 8 ∨ r = 13 ∨ r = 14 ∨ r = 19 ∨ 21 ≤ r) → s3.regs r = st.regs r := by
      intro r hr
      simp only [s3, tailIs, execState_cons, execState_nil, stepState_def]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact s2pres r hr
    have hs3_mem : s3.mem = s2.mem := rfl
    clear_value s3
    refine ⟨by omega, s3,
      Executes.mono_steps (executes_seq hs1 (executes_seq hrunD hs3)) (by omega),
      m + 1, by omega, by omega, by omega, hs3_2, hs3_4, hs3_5, hs3_6, hs3_10,
      hs3_15, hs3_16, hs3_pres, fun m' hm' q' hq' ↦ ?_, by simpa [hs3_mem] using s2frm⟩
    rw [hs3_mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
    · exact s2fill m' hlt q' hq'
    · exact s2cur q' hq'
  have hinv0 : Inv M st1.regs st1.mem :=
    ⟨1, le_rfl, by omega, by omega,
      by rw [hs1_r 2 (by decide), hr2], by rw [hs1_r 4 (by decide), hr4],
      by rw [hs1_r 5 (by decide), hr5], by rw [hs1_r 6 (by decide), hr6], hs1_10,
      by simpa [Nat.one_mul] using hs1_15, by simpa [Nat.one_mul] using hs1_16,
      fun r hr ↦ hs1_r r (by omega),
      fun m' hm' q hq ↦ by
        have hm0 : m' = 0 := by omega
        subst hm0; rw [hs1_mem]; exact hrow0 q hq,
      fun _ _ ↦ by rw [hs1_mem]⟩
  obtain ⟨st2, hinv2, hrun2⟩ := executes_whileLt (by omega) (by omega) Inv
    (fun regs mem ⟨m, _, hmM, hv, _, _, _, hr5', hr10', _⟩ ↦ by omega) hstep M st1 hinv0
  rcases hinv2 with ⟨m2, _, _, hv2, _, _, _, _, _, _, _, hpres2, hfill2, hfrm2⟩
  have hm2_eq : m2 = M + 1 := by omega
  subst hm2_eq
  refine ⟨st2, (executes_seq hinit hrun2).mono_steps
    (by rw [show 11 * σ + 9 + 2 = 11 * σ + 11 by omega]; omega),
    hpres2, fun m hm q hq ↦ ?_, hfrm2⟩
  exact hfill2 m (by omega) q hq

/-- Hoare-style specification for `countSuffixesTableStmt`. -/
theorem executes_countSuffixesTable {W : ℕ} {P : WordRAM.Program}
    (hR : 21 ≤ P.numRegs) {M K σ base : ℕ} (hσ : 1 ≤ σ)
    (hEndW : base + (K + 1) * (M + 1) * (σ + 1) + 4 ≤ W)
    (hPowW : σ ^ (M + K * σ) < W) (st : WordRAM.State)
    (hr0 : st.regs 0 = M) (hr1 : st.regs 1 = K) (hr2 : st.regs 2 = σ) (hr3 : st.regs 3 = base) :
    ∃ st', Executes W P countSuffixesTableStmt (20 * (M + 1) * (K + 1) * (σ + 1)) st st' ∧
      (∀ r, (r ≤ 3 ∨ 21 ≤ r) → st'.regs r = st.regs r) ∧
      st'.regs 4 = 1 ∧ st'.regs 5 = M + 1 ∧ st'.regs 6 = σ + 1 ∧
      st'.regs 7 = (M + 1) * (σ + 1) ∧ st'.regs 8 = K + 1 ∧
      (∀ c ≤ K, ∀ m ≤ M, ∀ q ≤ σ, st'.mem (tableAddr σ M base c m q) = countSuffixesDP σ q m c) ∧
      (∀ addr, addr < base ∨ base + (K + 1) * (M + 1) * (σ + 1) ≤ addr →
        st'.mem addr = st.mem addr) := by
  have h1_lt : 1 ≤ (K + 1) * (M + 1) * (σ + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos M)) (by omega)
  have hstride_lt : (M + 1) * (σ + 1) < W := by
    have : (M + 1) * (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left ((M + 1) * (σ + 1)) (Nat.succ_pos K)
    omega
  have hM1_lt : M + 1 < W :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right (M + 1) (by omega)) hstride_lt
  have hQ_lt : σ + 1 < W :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left (σ + 1) (Nat.succ_pos M)) hstride_lt
  have hK1_lt : K + 1 < W := by
    have : K + 1 ≤ (K + 1) * ((M + 1) * (σ + 1)) :=
      Nat.le_mul_of_pos_right (K + 1) (Nat.mul_pos (Nat.succ_pos M) (by omega))
    rw [← Nat.mul_assoc] at this
    omega
  have hbase_lt : base < W := by omega
  let init1 : List WordRAM.Instr :=
    [.loadConst 4 1, .add 5 0 4, .add 6 2 4, .mul 7 5 6]
  let init2 : List WordRAM.Instr :=
    [.add 8 1 4, .loadConst 9 1, .loadConst 10 0, .move 12 3]
  let st1 := execState init1 st
  have hinit1 : Executes W P (.block init1) 4 st st1 :=
    executes_block_of_guard init1 st (by
      dsimp only [init1]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hr0, hr2, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 → st1.regs r = st.regs r := fun r hr ↦ by
    simp [st1, init1, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs1_4 : st1.regs 4 = 1 := by simp [st1, init1]
  have hs1_5 : st1.regs 5 = M + 1 := by simp [st1, init1, hr0]
  have hs1_6 : st1.regs 6 = σ + 1 := by simp [st1, init1, hr2]
  have hs1_7 : st1.regs 7 = (M + 1) * (σ + 1) := by simp [st1, init1, hr0, hr2]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  let st2 := execState init2 st1
  have hinit2 : Executes W P (.block init2) 4 st1 st2 :=
    executes_block_of_guard init2 st1 (by
      dsimp only [init2]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hs1_r 1 (by decide), hs1_r 3 (by decide), hs1_4, hr1, hr3, and_true]
      repeat' constructor <;> omega)
  have hs2_r : ∀ r, r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 12 → st2.regs r = st1.regs r := fun r hr ↦ by
    simp [st2, init2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs2_8 : st2.regs 8 = K + 1 := by
    simp [st2, init2, hs1_r 1 (by decide), hs1_4, hr1]
  have hs2_9 : st2.regs 9 = 1 := by simp [st2, init2]
  have hs2_10 : st2.regs 10 = 0 := by simp [st2, init2]
  have hs2_12 : st2.regs 12 = base := by simp [st2, init2, hs1_r 3 (by decide), hr3]
  have hs2_mem : st2.mem = st.mem := hs1_mem
  clear_value st2
  have hEndW0 : base + (M + 1) * (σ + 1) + 4 ≤ W := by
    have : (M + 1) * (σ + 1) ≤ (K + 1) * (M + 1) * (σ + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left ((M + 1) * (σ + 1)) (Nat.succ_pos K)
    omega
  have hPowW0 : σ ^ M < W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hσ (by omega : M ≤ M + K * σ)) hPowW
  obtain ⟨st3, hfill0, hs3_pres, hs3_12, hs3_tbl, hs3_frm⟩ :=
    executes_fillZeroPlane hR hσ hEndW0 hPowW0 st2
      (by rw [hs2_r 2 (by decide), hs1_r 2 (by decide), hr2])
      (by rw [hs2_r 4 (by decide), hs1_4])
      (by rw [hs2_r 5 (by decide), hs1_5])
      (by rw [hs2_r 6 (by decide), hs1_6])
      hs2_9 hs2_10 hs2_12
  have hs3_3 : st3.regs 3 = base :=
    (hs3_pres 3 (by omega)).trans ((hs2_r 3 (by decide)).trans ((hs1_r 3 (by decide)).trans hr3))
  let initP2 : List WordRAM.Instr := [.loadConst 13 1, .move 14 12, .move 19 3]
  let st4 := execState initP2 st3
  have h12_ltW : st3.regs 12 < W := by rw [hs3_12]; omega
  have hinitP2 : Executes W P (.block initP2) 3 st3 st4 :=
    executes_block_of_guard initP2 st3 (by
      dsimp only [initP2]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hs3_12, hs3_3, and_true]
      repeat' constructor <;> omega)
  have hs4_r : ∀ r, r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 19 → st4.regs r = st3.regs r := fun r hr ↦ by
    simp [st4, initP2, hr.1, hr.2.1, hr.2.2]
  have hs4_13 : st4.regs 13 = 1 := by simp [st4, initP2]
  have hs4_14 : st4.regs 14 = base + 1 * ((M + 1) * (σ + 1)) := by
    simp [st4, initP2, hs3_12]
  have hs4_19 : st4.regs 19 = base + 0 * ((M + 1) * (σ + 1)) := by
    simp [st4, initP2, hs3_3]
  have hs4_mem : st4.mem = st3.mem := rfl
  clear_value st4
  let InvC (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ c, 1 ≤ c ∧ c ≤ K + 1 ∧ (K + 1) - c = v ∧
      regs 2 = σ ∧ regs 4 = 1 ∧ regs 5 = M + 1 ∧ regs 6 = σ + 1 ∧
      regs 7 = (M + 1) * (σ + 1) ∧ regs 8 = K + 1 ∧
      regs 13 = c ∧
      regs 14 = base + c * ((M + 1) * (σ + 1)) ∧
      regs 19 = base + (c - 1) * ((M + 1) * (σ + 1)) ∧
      (∀ r, (r ≤ 8 ∨ 21 ≤ r) → regs r = st3.regs r) ∧
      (∀ c' < c, ∀ m ≤ M, ∀ q ≤ σ,
        mem (tableAddr σ M base c' m q) = countSuffixesDP σ q m c') ∧
      (∀ addr, addr < base ∨ base + c * ((M + 1) * (σ + 1)) ≤ addr → mem addr = st.mem addr)
  have hstepC : ∀ v (s : WordRAM.State), InvC (v + 1) s.regs s.mem →
      s.regs 13 < s.regs 8 ∧
      ∃ s', Executes W P
        (.seq fillZeroFreeRowStmt
          (.seq fillPosFreeRowsStmt
            (.block [.add 13 13 4, .move 19 14, .add 14 14 7])))
        (M * (11 * σ + 11) + 6 * σ + 14) { s with pc := s.pc + 2 } s' ∧
        InvC v s'.regs s'.mem := by
    rintro v s
      ⟨c, hc1, hcK1, hv, sr2, sr4, sr5, sr6, sr7, sr8, sr13, sr14, sr19, spres, sfill, sfrm⟩
    have hcK : c ≤ K := by omega
    refine ⟨by omega, ?_⟩
    obtain ⟨s1, hrun1, hs1_pres, hrow0, hs1_frm⟩ :=
      executes_fillZeroFreeRow hR hσ hc1 hcK hEndW hPowW { s with pc := s.pc + 2 }
        sr2 sr4 sr6 sr13 sr14 sr19 (sfill (c - 1) (by omega) 0 (Nat.zero_le M) 0 (Nat.zero_le σ))
    have hprev1 : ∀ m ≤ M, ∀ q ≤ σ,
        s1.mem (tableAddr σ M base (c - 1) m q) = countSuffixesDP σ q m (c - 1) := by
      intro m hm q hq
      rw [hs1_frm _ (Or.inl (by
        have h1 := tableAddr_lt_end (σ := σ) (M := M) (base := base) (c := c - 1) (m := m) (q := q)
          (K := c - 1) le_rfl hm hq
        rw [show c - 1 + 1 = c by omega, Nat.mul_assoc] at h1
        exact h1))]
      exact sfill (c - 1) (by omega) m hm q hq
    obtain ⟨s2, hrun2, hs2_pres, hs2_plane, hs2_frm⟩ :=
      executes_fillPosFreeRows hR hσ hc1 hcK hEndW hPowW s1
        ((hs1_pres 2 (by omega)).trans sr2) ((hs1_pres 4 (by omega)).trans sr4)
        ((hs1_pres 5 (by omega)).trans sr5) ((hs1_pres 6 (by omega)).trans sr6)
        ((hs1_pres 13 (by omega)).trans sr13) ((hs1_pres 14 (by omega)).trans sr14)
        ((hs1_pres 19 (by omega)).trans sr19) hprev1 hrow0
    have hs2_13 : s2.regs 13 = c :=
      (hs2_pres 13 (by omega)).trans ((hs1_pres 13 (by omega)).trans sr13)
    have hs2_4 : s2.regs 4 = 1 :=
      (hs2_pres 4 (by omega)).trans ((hs1_pres 4 (by omega)).trans sr4)
    have hs2_7 : s2.regs 7 = (M + 1) * (σ + 1) :=
      (hs2_pres 7 (by omega)).trans ((hs1_pres 7 (by omega)).trans sr7)
    have hs2_14 : s2.regs 14 = base + c * ((M + 1) * (σ + 1)) :=
      (hs2_pres 14 (by omega)).trans ((hs1_pres 14 (by omega)).trans sr14)
    have h14_next_ltW : s2.regs 14 + s2.regs 7 < W := by
      rw [hs2_14, hs2_7]
      have hle : (c + 1) * ((M + 1) * (σ + 1)) ≤ (K + 1) * (M + 1) * (σ + 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hle
      omega
    let tailIs : List WordRAM.Instr := [.add 13 13 4, .move 19 14, .add 14 14 7]
    let s3 := execState tailIs s2
    have hrun3 : Executes W P (.block tailIs) 3 s2 s3 :=
      executes_block_of_guard tailIs s2 (by
        dsimp only [tailIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hs2_13, hs2_4, hs2_14, hs2_7, and_true]
        repeat' constructor <;> omega)
    have hs3_r : ∀ r, r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 19 → s3.regs r = s2.regs r := fun r hr ↦ by
      simp [s3, tailIs, hr.1, hr.2.1, hr.2.2]
    have hs3_2 : s3.regs 2 = σ :=
      (hs3_r 2 (by decide)).trans
        ((hs2_pres 2 (by omega)).trans ((hs1_pres 2 (by omega)).trans sr2))
    have hs3_4 : s3.regs 4 = 1 := (hs3_r 4 (by decide)).trans hs2_4
    have hs3_5 : s3.regs 5 = M + 1 :=
      (hs3_r 5 (by decide)).trans
        ((hs2_pres 5 (by omega)).trans ((hs1_pres 5 (by omega)).trans sr5))
    have hs3_6 : s3.regs 6 = σ + 1 :=
      (hs3_r 6 (by decide)).trans
        ((hs2_pres 6 (by omega)).trans ((hs1_pres 6 (by omega)).trans sr6))
    have hs3_7 : s3.regs 7 = (M + 1) * (σ + 1) := (hs3_r 7 (by decide)).trans hs2_7
    have hs3_8 : s3.regs 8 = K + 1 :=
      (hs3_r 8 (by decide)).trans
        ((hs2_pres 8 (by omega)).trans ((hs1_pres 8 (by omega)).trans sr8))
    have hs3_13 : s3.regs 13 = c + 1 := by simp [s3, tailIs, hs2_13, hs2_4]
    have hs3_14 : s3.regs 14 = base + (c + 1) * ((M + 1) * (σ + 1)) := by
      simp [s3, tailIs, hs2_14, hs2_7, Nat.succ_mul]; omega
    have hs3_19 : s3.regs 19 = base + c * ((M + 1) * (σ + 1)) := by
      simp [s3, tailIs, hs2_14]
    have hs3_mem : s3.mem = s2.mem := rfl
    clear_value s3
    refine ⟨s3, Executes.mono_steps (executes_seq hrun1 (executes_seq hrun2 hrun3)) (by omega),
      c + 1, by omega, by omega, by omega, hs3_2, hs3_4, hs3_5, hs3_6, hs3_7, hs3_8, hs3_13,
      hs3_14, by simpa [Nat.add_sub_cancel] using hs3_19,
      fun r hr ↦ (hs3_r r (by omega)).trans
        ((hs2_pres r (by omega)).trans ((hs1_pres r (by omega)).trans (spres r hr))),
      fun c' hc' m hm q hq ↦ ?_, fun addr haddr ↦ ?_⟩
    · rw [hs3_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
      · have haddr_lt : tableAddr σ M base c' m q < base + c * ((M + 1) * (σ + 1)) := by
          have := tableAddr_lt_end (σ := σ) (M := M) (base := base) (c := c') (m := m) (q := q)
            (K := c - 1) (by omega) hm hq
          rw [show c - 1 + 1 = c by omega, Nat.mul_assoc] at this
          exact this
        rw [hs2_frm _ (Or.inl (by omega)), hs1_frm _ (Or.inl (by omega))]
        exact sfill c' hlt m hm q hq
      · exact hs2_plane m hm q hq
    · rw [hs3_mem]
      rcases haddr with hlo | hhi
      · have hlo_c : addr < base + c * ((M + 1) * (σ + 1)) := by omega
        rw [hs2_frm _ (Or.inl (by omega)), hs1_frm _ (Or.inl hlo_c)]
        exact sfrm addr (Or.inl hlo)
      · have h_c : base + c * ((M + 1) * (σ + 1)) ≤ addr := by
          rw [Nat.succ_mul] at hhi; omega
        have h_cσ : base + c * ((M + 1) * (σ + 1)) + (σ + 1) ≤ addr := by
          have : σ + 1 ≤ (M + 1) * (σ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
          rw [Nat.succ_mul] at hhi; omega
        rw [hs2_frm _ (Or.inr hhi), hs1_frm _ (Or.inr h_cσ)]
        exact sfrm addr (Or.inr h_c)
  have hinvC0 : InvC K st4.regs st4.mem :=
    ⟨1, le_rfl, by omega, by omega,
      (hs4_r 2 (by decide)).trans ((hs3_pres 2 (by omega)).trans
        ((hs2_r 2 (by decide)).trans ((hs1_r 2 (by decide)).trans hr2))),
      (hs4_r 4 (by decide)).trans ((hs3_pres 4 (by omega)).trans
        ((hs2_r 4 (by decide)).trans hs1_4)),
      (hs4_r 5 (by decide)).trans ((hs3_pres 5 (by omega)).trans
        ((hs2_r 5 (by decide)).trans hs1_5)),
      (hs4_r 6 (by decide)).trans ((hs3_pres 6 (by omega)).trans
        ((hs2_r 6 (by decide)).trans hs1_6)),
      (hs4_r 7 (by decide)).trans ((hs3_pres 7 (by omega)).trans
        ((hs2_r 7 (by decide)).trans hs1_7)),
      (hs4_r 8 (by decide)).trans ((hs3_pres 8 (by omega)).trans hs2_8),
      hs4_13, hs4_14, hs4_19,
      fun r hr ↦ hs4_r r (by omega),
      fun c' hc' m hm q hq ↦ by
        have hc0 : c' = 0 := by omega
        subst hc0; rw [hs4_mem]; exact hs3_tbl m hm q hq,
      fun addr haddr ↦ by
        rw [hs4_mem, hs3_frm addr (by simpa [Nat.one_mul] using haddr), hs2_mem]⟩
  obtain ⟨st5, hinvC5, hrunC⟩ := executes_whileLt (by omega) (by omega) InvC
    (fun regs mem ⟨c, _, hcK1, hv, _, _, _, _, _, hr8', hr13', _⟩ ↦ by omega) hstepC K st4 hinvC0
  rcases hinvC5 with ⟨c5, _, _, hv5, sr2', sr4', sr5', sr6', sr7', sr8', _, _, _, spres5,
    sfill5, sfrm5⟩
  have hc5_eq : c5 = K + 1 := by omega
  subst hc5_eq
  refine ⟨st5, (executes_seq (executes_seq hinit1 hinit2)
    (executes_seq hfill0 (executes_seq hinitP2 hrunC))).mono_steps
      (by simpa only [Nat.add_assoc] using countSuffixesTable_steps_bd M K hσ),
    fun r hr ↦ ?_, sr4', sr5', sr6', sr7', sr8',
    fun c hc m hm q hq ↦ sfill5 c (by omega) m hm q hq,
    fun addr haddr ↦ sfrm5 addr (by simpa [Nat.mul_assoc] using haddr)⟩
  exact (spres5 r (by omega)).trans ((hs3_pres r (by omega)).trans
    ((hs2_r r (by omega)).trans (hs1_r r (by omega))))

end Papers.arxiv_2304_04583
