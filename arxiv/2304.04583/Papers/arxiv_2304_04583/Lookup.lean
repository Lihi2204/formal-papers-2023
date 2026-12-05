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

public import Papers.arxiv_2304_04583.DPTable

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Algorithm, Preliminaries Specs, and $O(1)$ DP Table Lookup

Standalone Word-RAM programs for `\label{lem:countsuffixes}` (`countSuffixesTableProgram`)
and `\label{thm:counting}` (`countingProgram`), preliminary order and arch-index
characterizations from Section 2 (`lex_iff_exists_prefix_eq`, `universalityIndex`,
`archUniversalIndices_spec`), and the $O(1)$-step DP table lookup subroutine
`evalNextSuffixCountStmt` used in Sections 4–5 of Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`).

## Main declarations

- `Papers.«arxiv-2304.04583».countSuffixesTableProgram`,
  `Papers.«arxiv-2304.04583».countSuffixesTable_wordRAM`:
  standalone Word-RAM DP table builder (`\label{lem:countsuffixes}`).
- `Papers.«arxiv-2304.04583».countingProgram`,
  `Papers.«arxiv-2304.04583».counting_wordRAM`:
  $O(n k \sigma)$ Word-RAM counting algorithm (`\label{thm:counting}`).
- `Papers.«arxiv-2304.04583».lex_iff_exists_prefix_eq`,
  `Papers.«arxiv-2304.04583».universalityIndex`,
  `Papers.«arxiv-2304.04583».universalityIndex_spec`,
  `Papers.«arxiv-2304.04583».archUniversalIndices_spec`:
  Section 2 characterizations of fixed-length lexicographic order, subsequence universality index,
  and the universal subsequence `(i_1, ..., i_σ)` of an arch (`\label{def:arch}`).
- `Papers.«arxiv-2304.04583».suffixCountByState_le_pow`,
  `Papers.«arxiv-2304.04583».fullWordBound`, `Papers.«arxiv-2304.04583».clog_fullWordBound_le`,
  `Papers.«arxiv-2304.04583».evalNextSuffixCountStmt`,
  `Papers.«arxiv-2304.04583».executes_evalNextSuffixCount`:
  $O(1)$-step DP lookup gadget and shared $O(n \log \sigma)$ bit-width bound for ranking,
  unranking, and enumeration.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 2 (`\label{sec:prelims}`, lines 128, 139, `\label{def:arch}` lines 144–154):
    `lex_iff_exists_prefix_eq`, `universalityIndex`, `universalityIndex_spec`,
    `archUniversalIndices_spec`.
  - Section 3.2 (`\label{lem:countsuffixes}`, `\label{thm:counting}`, lines 337–358):
    `countSuffixesTableProgram`, `countSuffixesTable_wordRAM`, `countingProgram`,
    `counting_wordRAM`.
  - Sections 4–5 (DP lookup step, lines 406–430, 453–463):
    `evalNextSuffixCountStmt`, `executes_evalNextSuffixCount`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. Standalone DP Builder and Counting Programs -/

/-- Standalone Word-RAM program (`\label{lem:countsuffixes}`) reading `[n, k, σ]` from `mem[0..2]`
and writing `countSuffixesDP σ q m c` to `mem[tableAddr σ n 3 c m q]` for all `c ≤ k`,
`m ≤ n`, `q ≤ σ`. -/
def countSuffixesTableProgram : WordRAM.Program :=
  (Stmt.seq
    (.block [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
      .loadConst 10 2, .loadInd 2 10, .loadConst 3 3])
    countSuffixesTableStmt).toProgram 21

/-- **Lemma (`\label{lem:countsuffixes}`):** `countSuffixesTableProgram` computes
`countSuffixesDP σ q m c` for all `0 ≤ q ≤ σ`, `0 ≤ m ≤ n`, and `0 ≤ c ≤ k` in
`20 * (n + 1) * (k + 1) * (σ + 1) + 16` Word-RAM steps. -/
theorem countSuffixesTable_wordRAM (n k σ : ℕ) (hσ : 1 ≤ σ) :
    ∃ outMem : ℕ → ℕ,
      countSuffixesTableProgram.OutputsWithin
        (max (3 + (k + 1) * (n + 1) * (σ + 1) + σ + 128) (wordSizeBound (n + k * σ) σ))
        [n, k, σ] (20 * (n + 1) * (k + 1) * (σ + 1) + 16) outMem ∧
      ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ, outMem (tableAddr σ n 3 c m q) = countSuffixesDP σ q m c := by
  let P := countSuffixesTableProgram
  have hR : P.numRegs = 21 := rfl
  let W := max (3 + (k + 1) * (n + 1) * (σ + 1) + σ + 128) (wordSizeBound (n + k * σ) σ)
  have hW_tbl : 3 + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W := le_trans (by omega) (le_max_left _ _)
  have h128 : 128 ≤ W := le_trans (by omega) (le_max_left _ _)
  have hW_pow : σ ^ (n + k * σ) < W := by
    have h1 : σ ^ (n + k * σ) < wordSizeBound (n + k * σ) σ := by
      rw [wordSizeBound_def]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have hW_n : n < W := by
    have : n + k * σ + σ + 4 ≤ wordSizeBound (n + k * σ) σ := by
      rw [wordSizeBound_def]; exact le_max_left _ _
    omega
  have hW_k : k < W := by
    have : k + 1 ≤ (k + 1) * ((n + 1) * (σ + 1)) :=
      Nat.le_mul_of_pos_right (k + 1) (Nat.mul_pos (Nat.succ_pos n) (by omega))
    rw [← Nat.mul_assoc] at this
    omega
  have hW_σ : σ < W := by omega
  have hin : ∀ x ∈ ([n, k, σ] : List ℕ), x < W := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hm0 : (WordRAM.initState [n, k, σ]).mem 0 = n :=
    WordRAM.initState_mem_of_lt (by simp)
  have hm1 : (WordRAM.initState [n, k, σ]).mem 1 = k :=
    WordRAM.initState_mem_of_lt (by simp)
  have hm2 : (WordRAM.initState [n, k, σ]).mem 2 = σ :=
    WordRAM.initState_mem_of_lt (by simp)
  let initIs : List WordRAM.Instr :=
    [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
     .loadConst 10 2, .loadInd 2 10, .loadConst 3 3]
  let st1 := execState initIs (WordRAM.initState [n, k, σ])
  have hinit : Executes W P (.block initIs) 7 (WordRAM.initState [n, k, σ]) st1 :=
    executes_block_of_guard initIs _ (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, hm0, hm1, hm2, and_true]
      repeat' constructor <;> omega)
  have hs1_0 : st1.regs 0 = n := by simp [st1, initIs]
  have hs1_1 : st1.regs 1 = k := by simp [st1, initIs]
  have hs1_2 : st1.regs 2 = σ := by simp [st1, initIs]
  have hs1_3 : st1.regs 3 = 3 := by simp [st1, initIs]
  clear_value st1
  obtain ⟨st2, htbl, _, _, _, _, _, _, hmem2, _⟩ :=
    executes_countSuffixesTable (W := W) (P := P) (by decide) hσ hW_tbl hW_pow st1
      hs1_0 hs1_1 hs1_2 hs1_3
  have hSize_lt : (Stmt.seq (.block initIs) countSuffixesTableStmt).size < W := by
    have hsz : (Stmt.seq (.block initIs) countSuffixesTableStmt).size = 74 := by
      simp [initIs, countSuffixesTableStmt_size]
    omega
  have hlen_le : ([n, k, σ] : List ℕ).length ≤ W := by
    simp only [List.length_cons, List.length_nil]; omega
  exact ⟨st2.mem,
    toProgram_outputsWithin hin hlen_le hSize_lt ((executes_seq hinit htbl).mono_steps (by omega)),
    hmem2⟩

/-- Word-RAM program (`\label{thm:counting}`) reading `[n, k, σ]` from `mem[0..2]` and writing
`|\mathcal{U}(n, k, \sigma)|` to `mem[3]`. Uses table size `(k + 1) * (n - k * σ + 1) * (σ + 1)`
when `k * σ ≤ n` so all DP values stay `≤ σ ^ n`. -/
def countingProgram : WordRAM.Program :=
  (Stmt.seq
    (.block [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
      .loadConst 10 2, .loadInd 2 10, .mul 11 1 2, .loadConst 3 4])
    (.ifLt 0 11
      (.block [.loadConst 10 3, .loadConst 11 0, .storeInd 10 11])
      (.seq (.block [.sub 0 0 11])
        (.seq countSuffixesTableStmt
          (.block [.mul 10 1 7, .mul 11 0 6, .add 10 10 11, .add 10 3 10,
            .loadInd 11 10, .loadConst 10 3, .storeInd 10 11]))))).toProgram 21

/-- **Theorem (`\label{thm:counting}`):** `countingProgram` computes `(universalWords n k σ).card`
at `mem[3]` in `20 * (n + 1) * (k + 1) * (σ + 1) + 32` Word-RAM steps with word bound
`countingWordBound n k σ` (which has bit-width $O(n \log \sigma)$ when `k * σ ≤ n`). -/
theorem counting_wordRAM (n k σ : ℕ) (hσ : 1 ≤ σ) :
    ∃ outMem : ℕ → ℕ,
      countingProgram.OutputsWithin (countingWordBound n k σ) [n, k, σ]
        (20 * (n + 1) * (k + 1) * (σ + 1) + 32) outMem ∧
      outMem 3 = (universalWords n k σ).card := by
  let P := countingProgram
  have hR : P.numRegs = 21 := rfl
  let W := countingWordBound n k σ
  have hW_tbl : 4 + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W := le_trans (by omega) (le_max_left _ _)
  have h128 : 128 ≤ W := le_trans (by omega) (le_max_left _ _)
  have hW_word : wordSizeBound n σ ≤ W := le_max_right _ _
  have hW_nσ4 : n + σ + 4 ≤ W := by
    have : n + σ + 4 ≤ wordSizeBound n σ := by rw [wordSizeBound_def]; exact le_max_left _ _
    omega
  have hW_pow : σ ^ n < W := by
    have h1 : σ ^ n < wordSizeBound n σ := by
      rw [wordSizeBound_def]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_lt_of_le h1 hW_word
  have hW_n : n < W := by omega
  have hW_σ : σ < W := by omega
  have hW_k : k < W := by
    have : k + 1 ≤ (k + 1) * ((n + 1) * (σ + 1)) :=
      Nat.le_mul_of_pos_right (k + 1) (Nat.mul_pos (Nat.succ_pos n) (by omega))
    rw [← Nat.mul_assoc] at this
    omega
  have hW_kσ : k * σ < W := by
    have h1 : k * σ ≤ (k + 1) * (σ + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ σ)
    have h2 : (k + 1) * (σ + 1) ≤ (k + 1) * (n + 1) * (σ + 1) := by
      calc (k + 1) * (σ + 1) = (k + 1) * 1 * (σ + 1) := by ring
        _ ≤ (k + 1) * (n + 1) * (σ + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hin : ∀ x ∈ ([n, k, σ] : List ℕ), x < W := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hm0 : (WordRAM.initState [n, k, σ]).mem 0 = n :=
    WordRAM.initState_mem_of_lt (by simp)
  have hm1 : (WordRAM.initState [n, k, σ]).mem 1 = k :=
    WordRAM.initState_mem_of_lt (by simp)
  have hm2 : (WordRAM.initState [n, k, σ]).mem 2 = σ :=
    WordRAM.initState_mem_of_lt (by simp)
  let initIs : List WordRAM.Instr :=
    [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
     .loadConst 10 2, .loadInd 2 10, .mul 11 1 2, .loadConst 3 4]
  let thenIs : List WordRAM.Instr := [.loadConst 10 3, .loadConst 11 0, .storeInd 10 11]
  let tailIs : List WordRAM.Instr :=
    [.mul 10 1 7, .mul 11 0 6, .add 10 10 11, .add 10 3 10, .loadInd 11 10,
     .loadConst 10 3, .storeInd 10 11]
  let elseStmt : Stmt := .seq (.block [.sub 0 0 11]) (.seq countSuffixesTableStmt (.block tailIs))
  let bodyStmt : Stmt := .seq (.block initIs) (.ifLt 0 11 (.block thenIs) elseStmt)
  have hP_eq : countingProgram = bodyStmt.toProgram 21 := rfl
  have hSize_lt : bodyStmt.size < W := by
    have hsz : bodyStmt.size = 88 := by
      simp [bodyStmt, initIs, thenIs, elseStmt, tailIs, countSuffixesTableStmt_size]
    omega
  have hlen_le : ([n, k, σ] : List ℕ).length ≤ W := by
    simp only [List.length_cons, List.length_nil]; omega
  let st1 := execState initIs (WordRAM.initState [n, k, σ])
  have hinit : Executes W P (.block initIs) 8 (WordRAM.initState [n, k, σ]) st1 :=
    executes_block_of_guard initIs _ (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hm0, hm1, hm2, and_true]
      repeat' constructor <;> omega)
  have hs1_0 : st1.regs 0 = n := by simp [st1, initIs]
  have hs1_1 : st1.regs 1 = k := by simp [st1, initIs]
  have hs1_2 : st1.regs 2 = σ := by simp [st1, initIs]
  have hs1_3 : st1.regs 3 = 4 := by simp [st1, initIs]
  have hs1_11 : st1.regs 11 = k * σ := by simp [st1, initIs]
  clear_value st1
  by_cases hlt : n < k * σ
  · let stT := execState thenIs { st1 with pc := st1.pc + elseStmt.size + 2 }
    have hthen : Executes W P (.block thenIs) 3 { st1 with pc := st1.pc + elseStmt.size + 2 } stT :=
      executes_block_of_guard thenIs _ (by
        dsimp only [thenIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, and_true]
        repeat' constructor <;> omega)
    have hstT_mem : stT.mem 3 = 0 := by simp [stT, thenIs]
    clear_value stT
    have hif := executes_ifLt_true (P := P) (r1 := 0) (r2 := 11) (by omega) (by omega)
      (by rw [hs1_0, hs1_11]; exact hlt) hthen
    refine ⟨stT.mem, ?_, ?_⟩
    · rw [hP_eq]
      exact toProgram_outputsWithin hin hlen_le hSize_lt
        ((executes_seq hinit hif).mono_steps (by omega))
    · rw [card_universalWords_eq hσ, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hstT_mem]
  · have hk_le : k * σ ≤ n := Nat.le_of_not_lt hlt
    let M := n - k * σ
    have hM_le : M ≤ n := Nat.sub_le n (k * σ)
    have hEndW_M : 4 + (k + 1) * (M + 1) * (σ + 1) + 4 ≤ W := by
      have h1 : (k + 1) * (M + 1) * (σ + 1) ≤ (k + 1) * (n + 1) * (σ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    have hPowW_M : σ ^ (M + k * σ) < W := by
      rw [show M + k * σ = n by omega]; exact hW_pow
    let stSub := execState [.sub 0 0 11] { st1 with pc := st1.pc + 1 }
    have hsub : Executes W P (.block [.sub 0 0 11]) 1 { st1 with pc := st1.pc + 1 } stSub :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, hs1_0, hs1_11, and_true]
        repeat' constructor <;> omega)
    have hsSub_0 : stSub.regs 0 = M := by simp [stSub, hs1_0, hs1_11, M]
    have hsSub_r : ∀ r, r ≠ 0 → stSub.regs r = st1.regs r := fun r hr ↦ by simp [stSub, hr]
    clear_value stSub
    obtain ⟨stTbl, htbl, hsTbl_pres, _, _, hsTbl_6, hsTbl_7, _, hmemTbl, _⟩ :=
      executes_countSuffixesTable (W := W) (P := P) (by decide) hσ hEndW_M hPowW_M stSub
        hsSub_0 (by rw [hsSub_r 1 (by decide), hs1_1])
        (by rw [hsSub_r 2 (by decide), hs1_2]) (by rw [hsSub_r 3 (by decide), hs1_3])
    have hsTbl_0 : stTbl.regs 0 = M := (hsTbl_pres 0 (by omega)).trans hsSub_0
    have hsTbl_1 : stTbl.regs 1 = k :=
      (hsTbl_pres 1 (by omega)).trans ((hsSub_r 1 (by decide)).trans hs1_1)
    have hsTbl_3 : stTbl.regs 3 = 4 :=
      (hsTbl_pres 3 (by omega)).trans ((hsSub_r 3 (by decide)).trans hs1_3)
    have hres_eq : stTbl.mem (tableAddr σ M 4 k M 0) = countSuffixesDP σ 0 M k :=
      hmemTbl k le_rfl M le_rfl 0 (Nat.zero_le σ)
    have hres_ltW : countSuffixesDP σ 0 M k < W :=
      lt_of_le_of_lt ((countSuffixesDP_le_pow hσ k M 0 (Nat.zero_le _)).trans
        (Nat.pow_le_pow_right hσ (by rw [show M + k * σ = n by omega]))) hW_pow
    have haddr_eq : 4 + (k * ((M + 1) * (σ + 1)) + M * (σ + 1)) = tableAddr σ M 4 k M 0 := by
      rw [tableAddr_def, Nat.add_zero]; ring
    have haddr_ltW : tableAddr σ M 4 k M 0 < W :=
      lt_of_lt_of_le (tableAddr_lt_end (K := k) le_rfl le_rfl (Nat.zero_le σ)) (by omega)
    have hprod1_ltW : k * ((M + 1) * (σ + 1)) < W := by omega
    have hprod2_ltW : M * (σ + 1) < W := by omega
    let stTail := execState tailIs stTbl
    have htail : Executes W P (.block tailIs) 7 stTbl stTail :=
      executes_block_of_guard tailIs stTbl (by
        dsimp only [tailIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hsTbl_0, hsTbl_1, hsTbl_3, hsTbl_6, hsTbl_7, haddr_eq,
          hres_eq, and_true]
        repeat' constructor <;> omega)
    have hstTail_mem : stTail.mem 3 = countSuffixesDP σ 0 M k := by
      simp [stTail, tailIs, hsTbl_0, hsTbl_1, hsTbl_3, hsTbl_6, hsTbl_7, haddr_eq, hres_eq]
    clear_value stTail
    have hif := executes_ifLt_false (P := P) (r1 := 0) (r2 := 11)
      (sThen := .block thenIs) (sElse := elseStmt) (by omega) (by omega)
      (by rw [hs1_0, hs1_11]; exact hk_le)
      (executes_seq hsub (executes_seq htbl htail))
    have hsteps_bd : 8 + (1 + 20 * (M + 1) * (k + 1) * (σ + 1) + 7 + 2) ≤
        20 * (n + 1) * (k + 1) * (σ + 1) + 32 := by
      have h1 : 20 * (M + 1) * (k + 1) * (σ + 1) ≤ 20 * (n + 1) * (k + 1) * (σ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      omega
    have hout := toProgram_outputsWithin hin hlen_le hSize_lt
      ((executes_seq hinit hif).mono_steps hsteps_bd)
    rw [← hP_eq] at hout
    refine ⟨_, hout, ?_⟩
    rw [card_universalWords_eq hσ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    simpa [M] using hstTail_mem

/-! ### 2. Lexicographic Order, Universality Index, and Arch Indices (Section 2) -/

/-- Equal-length lexicographic order characterization (Section 2, line 128): for words `w, v` of
length `n`, `w < v` iff there exists a 0-based mismatch index `i < n` with `w.take i = v.take i`
and `w[i] < v[i]`. -/
theorem lex_iff_exists_prefix_eq {n : ℕ} {w v : List ℕ} (hw : w.length = n) (hv : v.length = n) :
    w < v ↔ ∃ (i : ℕ) (hi : i < n),
      w.take i = v.take i ∧ w[i]'(by omega) < v[i]'(by omega) := by
  rw [List.lt_iff_strictPrefix_or_exists]
  constructor
  · rintro (hsp | ⟨i, hi, heq, hlt⟩)
    · exact absurd hsp.length_lt (by omega)
    · refine ⟨i, by omega, List.ext_getElem (by simp; omega) (fun j hj1 hj2 ↦ ?_), hlt⟩
      simp only [List.length_take] at hj1
      simpa [List.getElem_take] using heq j (by omega)
  · rintro ⟨i, hi, htake, hlt⟩
    refine Or.inr ⟨i, by omega, fun j hj ↦ ?_, hlt⟩
    have hget := congrArg (fun l ↦ l[j]?) htake
    simpa [List.getElem?_take, hj, show j < w.length by omega, show j < v.length by omega]
      using hget

/-- The subsequence universality index of `w` over `{1, ..., σ}`: the number of completed arches
in `archScan σ w` (Section 2, line 139). -/
@[expose] def universalityIndex (σ : ℕ) (w : List ℕ) : ℕ :=
  (archScan σ w).1

/-- Definitional unfolding of `universalityIndex`. -/
theorem universalityIndex_def (σ : ℕ) (w : List ℕ) :
    universalityIndex σ w = (archScan σ w).1 :=
  rfl

/-- Characterization of `universalityIndex` (Section 2, line 139): for `1 ≤ σ` and `IsWordOver σ w`,
`universalityIndex σ w` is the largest `k` such that `w` is `k`-subsequence universal. -/
theorem universalityIndex_spec {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ} (hw : IsWordOver σ w) :
    IsSigmaUniversal (universalityIndex σ w) σ w ∧
      ∀ k : ℕ, IsSigmaUniversal k σ w → k ≤ universalityIndex σ w := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [isSigmaUniversal_iff_archCount_ge hσ hw, universalityIndex,
      archScan_eq_sigmaArchFactorisation hσ hw]
  · rw [isSigmaUniversal_iff_archCount_ge hσ hw] at hk
    rwa [universalityIndex, archScan_eq_sigmaArchFactorisation hσ hw]

private lemma firstOccIndicesAux_props (pos : ℕ) (seen : Finset ℕ) (w : List ℕ) :
    (firstOccIndicesAux pos seen w).Pairwise (· < ·) ∧
    (∀ i ∈ firstOccIndicesAux pos seen w,
      pos ≤ i ∧ i < pos + w.length ∧
      (∀ (hi : i - pos < w.length),
        w[i - pos] ∉ seen ∧ ∀ j (hj : j < i - pos), w[j]'(by omega) ≠ w[i - pos])) ∧
    (∀ a ∈ w, a ∉ seen →
      ∃ i ∈ firstOccIndicesAux pos seen w,
        ∃ (hi : i - pos < w.length), w[i - pos] = a) := by
  induction w generalizing pos seen with
  | nil => simp
  | cons a xs ih =>
    simp only [firstOccIndicesAux_cons]
    split_ifs with ha
    · obtain ⟨hpw, hall, hex⟩ := ih (pos + 1) seen
      refine ⟨hpw, fun i hi ↦ ?_, fun b hb hbs ↦ ?_⟩
      · obtain ⟨hip1, hlt, hprop⟩ := hall i hi
        refine ⟨by omega, by simp; omega, fun hiw ↦ ?_⟩
        obtain ⟨hns, hprev⟩ := hprop (by simp at hiw ⊢; omega)
        have hisub : i - pos = (i - (pos + 1)) + 1 := by omega
        refine ⟨?_, fun j hj ↦ ?_⟩
        · simpa [hisub] using hns
        · cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            intro heq
            have hmem : a = (a :: xs)[i - pos] := by simpa using heq
            rw [hmem, show (a :: xs)[i - pos] = xs[i - (pos + 1)] by simp [hisub]] at ha
            exact hns ha
          | succ j' =>
            simp only [hisub, List.getElem_cons_succ]
            exact hprev j' (by omega)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd ha hbs
        · obtain ⟨i, hi, hil, hget⟩ := hex b hb' hbs
          have hpi : pos < i := (hall i hi).1
          refine ⟨i, hi, by simp; omega, ?_⟩
          simpa [show i - pos = (i - (pos + 1)) + 1 by omega] using hget
    · obtain ⟨hpw, hall, hex⟩ := ih (pos + 1) (insert a seen)
      refine ⟨List.pairwise_cons.mpr ⟨fun i hi ↦ by have := (hall i hi).1; omega, hpw⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · refine ⟨le_rfl, by simp, fun _ ↦ ⟨by simpa using ha, fun j hj ↦ by omega⟩⟩
        · obtain ⟨hip1, hlt, hprop⟩ := hall i hi'
          have hisub : i - pos = (i - (pos + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, fun _ ↦ ?_⟩
          obtain ⟨hns, hprev⟩ := hprop (by omega)
          rw [Finset.mem_insert, not_or] at hns
          refine ⟨by simpa [hisub] using hns.2, fun j hj ↦ ?_⟩
          cases j with
          | zero => simpa [hisub] using Ne.symm hns.1
          | succ j' => simpa [hisub] using hprev j' (by omega)
      · intro b hb hbs
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨pos, List.mem_cons_self .., by simp, by simp⟩
        · by_cases hba : b = a
          · subst hba; exact ⟨pos, List.mem_cons_self .., by simp, by simp⟩
          · obtain ⟨i, hi, hil, hget⟩ := hex b hb' (by simp [Finset.mem_insert, hba, hbs])
            have hpi : pos < i := (hall i hi).1
            refine ⟨i, List.mem_cons_of_mem _ hi, by simp; omega, ?_⟩
            simpa [show i - pos = (i - (pos + 1)) + 1 by omega] using hget

private lemma firstOccIndicesAux_append_singleton (pos : ℕ) (seen : Finset ℕ) (p : List ℕ)
    (a : ℕ) (hanot : a ∉ p) (haseen : a ∉ seen) :
    firstOccIndicesAux pos seen (p ++ [a]) = firstOccIndicesAux pos seen p ++ [pos + p.length] := by
  induction p generalizing pos seen with
  | nil => simp [haseen]
  | cons b xs ih =>
    simp only [List.cons_append, firstOccIndicesAux_cons, List.length_cons]
    have hanot' : a ∉ xs := fun h ↦ hanot (List.mem_cons_of_mem _ h)
    have hne : a ≠ b := fun h ↦ hanot (h ▸ List.mem_cons_self ..)
    split_ifs with hb
    · rw [ih (pos + 1) seen hanot' haseen]; ring_nf
    · rw [ih (pos + 1) (insert b seen) hanot' (by simp [Finset.mem_insert, hne, haseen])]
      simp [Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- Verification of all defining properties of the universal subsequence `archUniversalIndices w`
for an arch `w` over `{1, ..., σ}` (Definition `\label{def:arch}`, lines 144–154): strict
monotonicity, length `σ`, covering every symbol in $\Sigma$ at its first occurrence, and ending
at position `w.length`. -/
theorem archUniversalIndices_spec {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ} (ha : IsSigmaArch σ w) :
    (archUniversalIndices w).length = σ ∧
    (archUniversalIndices w).Pairwise (· < ·) ∧
    (archUniversalIndices w).getLast? = some w.length ∧
    (∀ i ∈ archUniversalIndices w,
      1 ≤ i ∧ i ≤ w.length ∧
      ∀ (hi : i - 1 < w.length) (j : ℕ) (hj : j < i - 1), w[j]'(by omega) ≠ w[i - 1]) ∧
    (∀ a ∈ sigmaAlphabet σ,
      ∃ i ∈ archUniversalIndices w, ∃ (hi : i - 1 < w.length), w[i - 1] = a) := by
  have hsub₁ : sigmaAlphabet σ ⊆ w.toFinset :=
    fun a ha' ↦ List.mem_toFinset.mpr ((isSigmaUniversal_one_iff.mp ha.1).2 a ha')
  have hsub₂ : w.toFinset ⊆ sigmaAlphabet σ :=
    fun a ha' ↦ ha.1.1 a (List.mem_toFinset.mp ha')
  have hcard : w.toFinset.card = σ := by
    rw [Finset.Subset.antisymm hsub₂ hsub₁, card_sigmaAlphabet]
  have hlen : (archUniversalIndices w).length = σ := by
    rw [length_archUniversalIndices, hcard]
  obtain ⟨hpw, hall, hex⟩ := firstOccIndicesAux_props 1 ∅ w
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  obtain ⟨_, p', ⟨a', ha'⟩, hcat, hanot⟩ :=
    List.isArch_iff_exists_snoc.mp ((isSigmaArch_iff_toSigmaWord ha.1.1).mp ha)
  have hmap := congrArg (List.map Subtype.val) hcat
  have hw_eq : w = p'.map Subtype.val ++ [a'] := by
    rw [← map_val_toSigmaWord w ha.1.1, hmap, List.map_append]; rfl
  have hanot' : a' ∉ p'.map Subtype.val := fun hm ↦ by
    rcases List.mem_map.mp hm with ⟨y, hy, hyval⟩
    have hy_eq : y = ⟨a', ha'⟩ := Subtype.ext hyval
    exact hanot (hy_eq ▸ hy)
  have hlast : (archUniversalIndices w).getLast? = some w.length := by
    rw [hw_eq, archUniversalIndices_def,
      firstOccIndicesAux_append_singleton 1 ∅ (p'.map Subtype.val) a' hanot' (by simp)]
    simp [List.getLast?_append, Nat.add_comm]
  rw [← archUniversalIndices_def] at hpw hall hex
  refine ⟨hlen, hpw, hlast, fun i hi ↦ ?_, fun a haσ ↦ ?_⟩
  · obtain ⟨hi1, hilt, hprop⟩ := hall i hi
    exact ⟨hi1, by omega, fun hiw j hj ↦ (hprop hiw).2 j hj⟩
  · obtain ⟨i, hi, hil, hget⟩ := hex a ((isSigmaUniversal_one_iff.mp ha.1).2 a haσ) (by simp)
    exact ⟨i, hi, hil, hget⟩

/-! ### 3. Counting Bound and $O(1)$-Step DP Table Lookup (Sections 4–5) -/

private lemma factorial_le_pow_lookup {d σ : ℕ} (hd : d ≤ σ) : d.factorial ≤ σ ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul hd (ih (by omega))

private lemma countSuffixesDP_succ_le_pow_exact {σ : ℕ} (hσ : 1 ≤ σ) :
    ∀ (c m q : ℕ), q ≤ σ → countSuffixesDP σ q m (c + 1) ≤ σ ^ (m + (σ - q) + c * σ)
  | c, 0, q, hq => by
    rw [countSuffixesDP_zero_middle, Nat.zero_add]
    calc (σ - q).factorial * (σ.factorial) ^ c
        ≤ σ ^ (σ - q) * (σ ^ σ) ^ c := Nat.mul_le_mul
          (factorial_le_pow_lookup (by omega))
          (Nat.pow_le_pow_left (factorial_le_pow_lookup le_rfl) c)
      _ = σ ^ (σ - q + c * σ) := by rw [← pow_mul, ← pow_add, Nat.mul_comm σ c]
  | 0, m + 1, q, hq => by
    have hdown : ∀ (d q : ℕ), q ≤ σ → σ - q = d →
        countSuffixesDP σ q (m + 1) 1 ≤ σ ^ (m + 1 + (σ - q) + 0 * σ) := by
      intro d; induction d with
      | zero =>
        intro q hq hd; have hq_eq : q = σ := by omega
        subst hq_eq; rw [countSuffixesDP_sigma, countSuffixesDP_zero_right]; simp
      | succ d ih =>
        intro q hq hd; rw [countSuffixesDP_step (by omega)]
        have h1 := ih (q + 1) (by omega) (by omega)
        have h2 := countSuffixesDP_succ_le_pow_exact hσ 0 m q hq
        rw [show m + 1 + (σ - (q + 1)) + 0 * σ = m + (σ - q) + 0 * σ by omega] at h1
        calc (σ - q) * countSuffixesDP σ (q + 1) (m + 1) 1 + q * countSuffixesDP σ q m 1
            ≤ (σ - q) * σ ^ (m + (σ - q) + 0 * σ) + q * σ ^ (m + (σ - q) + 0 * σ) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = σ * σ ^ (m + (σ - q) + 0 * σ) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq]
          _ = σ ^ (m + 1 + (σ - q) + 0 * σ) := by
              rw [← pow_succ', show m + (σ - q) + 0 * σ + 1 = m + 1 + (σ - q) + 0 * σ by omega]
    exact hdown (σ - q) q hq rfl
  | c + 1, m + 1, q, hq => by
    have hdown : ∀ (d q : ℕ), q ≤ σ → σ - q = d →
        countSuffixesDP σ q (m + 1) (c + 2) ≤ σ ^ (m + 1 + (σ - q) + (c + 1) * σ) := by
      intro d; induction d with
      | zero =>
        intro q hq hd; have hq_eq : q = σ := by omega
        subst hq_eq; rw [countSuffixesDP_sigma]
        have h0 := countSuffixesDP_succ_le_pow_exact hσ c (m + 1) 0 (Nat.zero_le _)
        have hexp : m + 1 + (q - 0) + c * q = m + 1 + (q - q) + (c + 1) * q := by
          rw [Nat.sub_self, Nat.sub_zero, Nat.succ_mul]; omega
        rwa [hexp] at h0
      | succ d ih =>
        intro q hq hd; rw [countSuffixesDP_step (by omega)]
        have h1 := ih (q + 1) (by omega) (by omega)
        have h2 := countSuffixesDP_succ_le_pow_exact hσ (c + 1) m q hq
        rw [show m + 1 + (σ - (q + 1)) + (c + 1) * σ = m + (σ - q) + (c + 1) * σ by omega] at h1
        calc (σ - q) * countSuffixesDP σ (q + 1) (m + 1) (c + 2) +
              q * countSuffixesDP σ q m (c + 2)
            ≤ (σ - q) * σ ^ (m + (σ - q) + (c + 1) * σ) +
                q * σ ^ (m + (σ - q) + (c + 1) * σ) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = σ * σ ^ (m + (σ - q) + (c + 1) * σ) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq]
          _ = σ ^ (m + 1 + (σ - q) + (c + 1) * σ) := by
              rw [← pow_succ',
                show m + (σ - q) + (c + 1) * σ + 1 = m + 1 + (σ - q) + (c + 1) * σ by omega]
    exact hdown (σ - q) q hq rfl

/-- Upper bound `suffixCountByState n k σ pos ℓ q ≤ σ ^ n` whenever `1 ≤ σ` and `q ≤ σ`. -/
theorem suffixCountByState_le_pow {n k σ pos ℓ q : ℕ} (hσ : 1 ≤ σ)
    (hq : q ≤ σ) : suffixCountByState n k σ pos ℓ q ≤ σ ^ n := by
  rw [suffixCountByState_def]
  dsimp only
  split_ifs with hk hlt
  · simp only [countSuffixesDP_zero_right]
    exact Nat.pow_le_pow_right hσ (Nat.sub_le n pos)
  · exact Nat.zero_le _
  · obtain ⟨c, hc⟩ : ∃ c, k - ℓ = c + 1 := ⟨k - ℓ - 1, by omega⟩
    have hc1 : k - ℓ - 1 = c := by omega
    rw [hc1] at hlt
    rw [hc1, hc]
    have hle := countSuffixesDP_succ_le_pow_exact hσ c (n - (pos + (σ - q) + σ * c)) q hq
    refine hle.trans (Nat.pow_le_pow_right hσ ?_)
    rw [Nat.mul_comm c σ]
    omega

/-- Shared Word-RAM word-size bound accommodating table storage `[0..k] × [0..n] × [0..σ]` at
offset `base` together with DP counts up to `σ ^ (n + k * σ)`. -/
@[expose] def fullWordBound (base n k σ : ℕ) : ℕ :=
  max (base + (k + 1) * (n + 1) * (σ + 1) + σ + 256) (wordSizeBound (n + k * σ) σ)

/-- Definitional unfolding of `fullWordBound`. -/
theorem fullWordBound_def (base n k σ : ℕ) :
    fullWordBound base n k σ =
      max (base + (k + 1) * (n + 1) * (σ + 1) + σ + 256) (wordSizeBound (n + k * σ) σ) :=
  rfl

private lemma self_add_one_le_two_pow_lk : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := self_add_one_le_two_pow_lk n; have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- For `1 ≤ n`, `1 ≤ σ`, `k * σ ≤ n`, and `base ≤ 2 * n + 64`, `fullWordBound base n k σ` has
$O(n \log \sigma)$ bit-width. -/
theorem clog_fullWordBound_le {base n k σ : ℕ} (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hk : k * σ ≤ n)
    (hbase : base ≤ 2 * n + 64) :
    Nat.clog 2 (fullWordBound base n k σ) ≤ 3 * n * Nat.clog 2 (σ + 1) + 9 := by
  rw [fullWordBound_def, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  set b := Nat.clog 2 (σ + 1)
  have hb_pos : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hσ_le : σ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (σ + 1)
  have hkn : k ≤ n := le_trans (Nat.le_mul_of_pos_right k hσ) hk
  have hn_le : n + 1 ≤ 2 ^ n := self_add_one_le_two_pow_lk n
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
  have h2_2n : n ≤ 2 ^ (3 * n * b) :=
    le_trans (by omega : n ≤ 2 ^ n) (hpow_nb.trans (Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left (n * b) (by decide))))
  have h1_pos : 1 ≤ 2 ^ (3 * n * b) := Nat.one_le_two_pow
  have hw_le : wordSizeBound (n + k * σ) σ ≤ 2 ^ (3 * n * b + 9) := by
    have hlog := clog_wordSizeBound_le (n := n + k * σ) (by omega) hσ
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hlog
    have hnb_eq : (n + k * σ) * Nat.clog 2 (σ + 1) + 4 ≤ 3 * n * b + 9 := by
      have : n + k * σ ≤ 3 * n := by omega
      have hmul := Nat.mul_le_mul_right b this
      change (n + k * σ) * b + 4 ≤ 3 * n * b + 9
      omega
    exact hlog.trans (Nat.pow_le_pow_right (by decide) hnb_eq)
  have hpow9 : 2 ^ (3 * n * b + 9) = 512 * 2 ^ (3 * n * b) := by
    rw [pow_add, Nat.mul_comm]; rfl
  have hleft : base + (k + 1) * (n + 1) * (σ + 1) + σ + 256 ≤ 2 ^ (3 * n * b + 9) := by
    rw [hpow9]; rw [h3pow] at hprod; omega
  exact max_le hleft hw_le

/-- Constant-time Word-RAM DP lookup subroutine computing
`r21 := suffixCountByState n k σ (pos + 1) ℓ' q'` for candidate symbol `r20 = x` extending the
current prefix of length `r17 = pos` with arch state `(r18, r19) = (ℓ, q)` and last-seen table
at `r16 = seenBase`, reading the precomputed DP table `[0..k] × [0..n] × [0..σ]` at `r3 = tblBase`.
Preserves `r0..r7`, `r16..r20`, `r27..`, and memory. -/
def evalNextSuffixCountStmt : Stmt :=
  .seq (.block [.add 8 18 4, .add 9 16 20, .loadInd 10 9, .add 24 17 4])
    (.seq
      (.ifLt 10 8
        (.seq (.block [.add 23 19 4])
          (.ifLt 23 2
            (.block [.move 22 18])
            (.block [.add 22 18 4, .loadConst 23 0])))
        (.block [.move 22 18, .move 23 19]))
      (.ifLt 22 1
        (.seq (.block [.sub 11 1 22, .sub 12 11 4, .mul 13 12 2, .sub 14 2 23,
            .add 15 24 14, .add 15 15 13])
          (.ifLt 0 15
            (.block [.loadConst 21 0])
            (.block [.sub 25 0 15, .mul 26 11 7, .mul 12 25 6, .add 26 26 12,
              .add 26 3 26, .add 26 26 23, .loadInd 21 26])))
        (.block [.sub 11 0 24, .mul 12 11 6, .add 12 3 12, .add 12 12 23, .loadInd 21 12])))

/-- Compiled instruction count of `evalNextSuffixCountStmt`. -/
@[simp] theorem evalNextSuffixCountStmt_size : evalNextSuffixCountStmt.size = 37 := by
  simp only [evalNextSuffixCountStmt, Stmt.size_seq, Stmt.size_block, Stmt.size_ifLt,
    List.length_cons, List.length_nil]

private lemma req_lt_table_size (n k σ : ℕ) : n + σ + k * σ < (k + 1) * (n + 1) * (σ + 1) := by
  have h1 : n + σ + k * σ + 1 ≤ (k * n + k + n + 1) * (σ + 1) := by
    calc n + σ + k * σ + 1
        ≤ n + (k + 1) * (σ + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega
      _ ≤ (k + 1) * (σ + 1) + n * (σ + 1) := by
        have : n ≤ n * (σ + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos σ)
        omega
      _ ≤ (k * n + k + n + 1) * (σ + 1) := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (k * n + k + n + 1) * (σ + 1) = (k + 1) * (n + 1) * (σ + 1) := by ring
  omega

/-- Hoare-style specification and 26-step bound for `evalNextSuffixCountStmt`. -/
theorem executes_evalNextSuffixCount {W : ℕ} {P : WordRAM.Program} (hR : 27 ≤ P.numRegs)
    {n k σ tblBase seenBase pos x : ℕ} (hσ : 1 ≤ σ) (hpos : pos < n) (hx : x ∈ sigmaAlphabet σ)
    {p : List ℕ} (hp : IsWordOver σ p) (hseenW : seenBase + σ < W)
    (hEndW : tblBase + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W) (hPowW : σ ^ n < W)
    (st : WordRAM.State)
    (hr0 : st.regs 0 = n) (hr1 : st.regs 1 = k) (hr2 : st.regs 2 = σ) (hr3 : st.regs 3 = tblBase)
    (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1) (hr7 : st.regs 7 = (n + 1) * (σ + 1))
    (hr16 : st.regs 16 = seenBase) (hr17 : st.regs 17 = pos)
    (hr18 : st.regs 18 = (archScan σ p).1) (hr19 : st.regs 19 = (archScan σ p).2.card)
    (hr20 : st.regs 20 = x) (h18W : st.regs 18 + 2 < W)
    (hseen : ∀ b ∈ sigmaAlphabet σ,
      st.mem (seenBase + b) = st.regs 18 + 1 ↔ b ∈ (archScan σ p).2)
    (hseen_le : ∀ b ∈ sigmaAlphabet σ, st.mem (seenBase + b) ≤ st.regs 18 + 1)
    (htbl : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
      st.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c) :
    ∃ st', Executes W P evalNextSuffixCountStmt 26 st st' ∧
      (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ 27 ≤ r) → st'.regs r = st.regs r) ∧
      st'.regs 21 =
        suffixCountByState n k σ (pos + 1)
          (archScan σ (p ++ [x])).1 (archScan σ (p ++ [x])).2.card ∧
      st'.mem = st.mem := by
  have hx_bounds : 1 ≤ x ∧ x ≤ σ := mem_sigmaAlphabet_iff.mp hx
  have hS_lt : (archScan σ p).2.card < σ := archScan_card_lt hσ hp
  have hreq_big := req_lt_table_size n k σ
  have hn_ltW : n < W := by
    have : n + 1 ≤ (k + 1) * (n + 1) * (σ + 1) := by
      calc n + 1 ≤ (n + 1) * (σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ (k + 1) * ((n + 1) * (σ + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        _ = (k + 1) * (n + 1) * (σ + 1) := by ring
    omega
  have hk_ltW : k < W := by
    have : k + 1 ≤ (k + 1) * ((n + 1) * (σ + 1)) :=
      Nat.le_mul_of_pos_right (k + 1) (Nat.mul_pos (Nat.succ_pos n) (by omega))
    rw [← Nat.mul_assoc] at this
    omega
  have hσ_ltW : σ < W := by
    have : σ + 1 ≤ (k + 1) * (n + 1) * (σ + 1) :=
      Nat.le_mul_of_pos_left (σ + 1) (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n))
    omega
  have hseen_x_le := hseen_le x hx
  let b1 : List WordRAM.Instr :=
    [.add 8 18 4, .add 9 16 20, .loadInd 10 9, .add 24 17 4]
  let st1 := execState b1 st
  have hb1 : Executes W P (.block b1) 4 st st1 :=
    executes_block_of_guard b1 st (by
      dsimp only [b1]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hr4, hr16, hr20, hr17, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 24 → st1.regs r = st.regs r := fun r h ↦ by
    simp [st1, b1, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hs1_8 : st1.regs 8 = (archScan σ p).1 + 1 := by simp [st1, b1, hr18, hr4]
  have hs1_10 : st1.regs 10 = st.mem (seenBase + x) := by simp [st1, b1, hr16, hr20]
  have hs1_24 : st1.regs 24 = pos + 1 := by simp [st1, b1, hr17, hr4]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  set ℓ' := (archScan σ (p ++ [x])).1
  set q' := (archScan σ (p ++ [x])).2.card
  have hq'_lt : q' < σ := by
    simp only [q', archScan_append_singleton, archStep_def]
    split_ifs with hfull
    · exact hσ
    · by_cases hxin : x ∈ (archScan σ p).2
      · rwa [Finset.insert_eq_of_mem hxin]
      · have hcard := Finset.card_insert_of_notMem hxin
        rw [hcard] at hfull ⊢
        omega
  obtain ⟨st2, hnext, hs2_keep, hs2_22, hs2_23, hs2_mem⟩ : ∃ st2, Executes W P
      (.ifLt 10 8
        (.seq (.block [.add 23 19 4])
          (.ifLt 23 2 (.block [.move 22 18]) (.block [.add 22 18 4, .loadConst 23 0])))
        (.block [.move 22 18, .move 23 19])) 6 st1 st2 ∧
      (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ r = 24 ∨ 27 ≤ r) → st2.regs r = st1.regs r) ∧
      st2.regs 22 = ℓ' ∧ st2.regs 23 = q' ∧ st2.mem = st.mem := by
    by_cases h_in : x ∈ (archScan σ p).2
    · have hmem_eq := (hseen x hx).mpr h_in
      have hℓ'_eq : ℓ' = (archScan σ p).1 := by
        simp [ℓ', archScan_append_singleton, archStep_def, Finset.insert_eq_of_mem h_in,
          Nat.ne_of_lt hS_lt]
      have hq'_eq : q' = (archScan σ p).2.card := by
        simp [q', archScan_append_singleton, archStep_def, Finset.insert_eq_of_mem h_in,
          Nat.ne_of_lt hS_lt]
      let elseIs : List WordRAM.Instr := [.move 22 18, .move 23 19]
      let stE := execState elseIs { st1 with pc := st1.pc + 1 }
      have helse : Executes W P (.block elseIs) 2 { st1 with pc := st1.pc + 1 } stE :=
        executes_block_of_guard elseIs _ (by
          dsimp only [elseIs]
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
            Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
            hs1_r 18 (by decide), hs1_r 19 (by decide), hr18, hr19, and_true]
          repeat' constructor <;> omega)
      have hif := (executes_ifLt_false (P := P) (r1 := 10) (r2 := 8)
        (sThen := .seq (.block [.add 23 19 4])
          (.ifLt 23 2 (.block [.move 22 18]) (.block [.add 22 18 4, .loadConst 23 0])))
        (sElse := .block elseIs) (by omega) (by omega)
        (by rw [hs1_10, hs1_8, hmem_eq, hr18]) helse).mono_steps (by decide : 2 + 2 ≤ 6)
      refine ⟨_, hif, fun r hr ↦ ?_,
        by simp [stE, elseIs, hℓ'_eq, hs1_r 18 (by decide), hr18],
        by simp [stE, elseIs, hq'_eq, hs1_r 19 (by decide), hr19], hs1_mem⟩
      dsimp only [stE, elseIs]
      simp only [execState_cons, execState_nil, stepState_def,
        Function.update_of_ne (by omega : r ≠ 23), Function.update_of_ne (by omega : r ≠ 22)]
    · have hmem_lt : st.mem (seenBase + x) < (archScan σ p).1 + 1 := by
        have hne : st.mem (seenBase + x) ≠ st.regs 18 + 1 := fun h ↦ h_in ((hseen x hx).mp h)
        omega
      have hins_card := Finset.card_insert_of_notMem h_in
      let sThenSt := { st1 with pc := st1.pc + (Stmt.block [.move 22 18, .move 23 19]).size + 2 }
      let stA := execState [.add 23 19 4] sThenSt
      have hA : Executes W P (.block [.add 23 19 4]) 1 sThenSt stA :=
        executes_block_of_guard _ _ (by
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, sThenSt,
            hs1_r 19 (by decide), hs1_r 4 (by decide), hr19, hr4, and_true]
          repeat' constructor <;> omega)
      have hA_r : ∀ r, r ≠ 23 → stA.regs r = st1.regs r := fun r hr ↦ by
        simp [stA, sThenSt, hr]
      have hA_23 : stA.regs 23 = (archScan σ p).2.card + 1 := by
        simp [stA, sThenSt, hs1_r 19 (by decide), hs1_r 4 (by decide), hr19, hr4]
      have hA_mem : stA.mem = st.mem := hs1_mem
      clear_value stA
      by_cases hfull : (archScan σ p).2.card + 1 < σ
      · have hℓ'_eq : ℓ' = (archScan σ p).1 := by
          simp [ℓ', archScan_append_singleton, archStep_def, hins_card, Nat.ne_of_lt hfull]
        have hq'_eq : q' = (archScan σ p).2.card + 1 := by
          simp [q', archScan_append_singleton, archStep_def, hins_card, Nat.ne_of_lt hfull]
        let stB := execState [.move 22 18]
          { stA with pc := stA.pc + (Stmt.block [.add 22 18 4, .loadConst 23 0]).size + 2 }
        have hB : Executes W P (Stmt.block [.move 22 18]) 1
            { stA with pc := stA.pc + (Stmt.block [.add 22 18 4, .loadConst 23 0]).size + 2 }
            stB :=
          executes_block_of_guard _ _ (by
            simp only [execGuard_cons, execGuard_nil, stepGuard_def,
              hA_r 18 (by decide), hs1_r 18 (by decide), hr18, and_true]
            repeat' constructor <;> omega)
        have hif2 := executes_ifLt_true (P := P) (r1 := 23) (r2 := 2)
          (sThen := .block [.move 22 18]) (sElse := .block [.add 22 18 4, .loadConst 23 0])
          (by omega) (by omega)
          (by rw [hA_23, hA_r 2 (by decide), hs1_r 2 (by decide), hr2]; exact hfull) hB
        have hif1 := (executes_ifLt_true (P := P) (r1 := 10) (r2 := 8)
          (sThen := .seq (.block [.add 23 19 4])
            (.ifLt 23 2 (.block [.move 22 18]) (.block [.add 22 18 4, .loadConst 23 0])))
          (sElse := .block [.move 22 18, .move 23 19]) (by omega) (by omega)
          (by rw [hs1_10, hs1_8]; exact hmem_lt) (executes_seq hA hif2)).mono_steps
          (by decide : 1 + (1 + 1) + 1 ≤ 6)
        refine ⟨stB, hif1, fun r hr ↦ ?_, ?_, ?_, hA_mem⟩
        · simp only [stB, execState_cons, execState_nil, stepState_def,
            Function.update_of_ne (by omega : r ≠ 22)]
          exact (hA_r r (by omega))
        · simp [stB, hℓ'_eq, hA_r 18 (by decide), hs1_r 18 (by decide), hr18]
        · simp [stB, hq'_eq, hA_23]
      · have heq_σ : (archScan σ p).2.card + 1 = σ := by omega
        have hℓ'_eq : ℓ' = (archScan σ p).1 + 1 := by
          simp [ℓ', archScan_append_singleton, archStep_def, hins_card, heq_σ]
        have hq'_eq : q' = 0 := by
          simp [q', archScan_append_singleton, archStep_def, hins_card, heq_σ]
        let else2 : List WordRAM.Instr := [.add 22 18 4, .loadConst 23 0]
        let stB := execState else2 { stA with pc := stA.pc + 1 }
        have hB : Executes W P (.block else2) 2 { stA with pc := stA.pc + 1 } stB :=
          executes_block_of_guard else2 _ (by
            dsimp only [else2]
            simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
              hA_r 18 (by decide), hA_r 4 (by decide), hs1_r 18 (by decide), hs1_r 4 (by decide),
              hr18, hr4, and_true]
            repeat' constructor <;> omega)
        have hif2 := executes_ifLt_false (P := P) (r1 := 23) (r2 := 2)
          (sThen := .block [.move 22 18]) (sElse := .block else2) (by omega) (by omega)
          (by rw [hA_23, hA_r 2 (by decide), hs1_r 2 (by decide), hr2]; omega) hB
        have hif1 := (executes_ifLt_true (P := P) (r1 := 10) (r2 := 8)
          (sThen := .seq (.block [.add 23 19 4])
            (.ifLt 23 2 (.block [.move 22 18]) (.block else2)))
          (sElse := .block [.move 22 18, .move 23 19]) (by omega) (by omega)
          (by rw [hs1_10, hs1_8]; exact hmem_lt) (executes_seq hA hif2)).mono_steps
          (by decide : 1 + (2 + 2) + 1 ≤ 6)
        refine ⟨_, hif1, fun r hr ↦ ?_, ?_, ?_, hA_mem⟩
        · simp only [stB, else2, execState_cons, execState_nil, stepState_def,
            Function.update_of_ne (by omega : r ≠ 22), Function.update_of_ne (by omega : r ≠ 23)]
          exact hA_r r (by omega)
        · simp [stB, else2, hℓ'_eq, hA_r 18 (by decide), hs1_r 18 (by decide), hr18,
            hA_r 4 (by decide), hs1_r 4 (by decide), hr4]
        · simp [stB, else2, hq'_eq]
  have hs2_r : ∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ 27 ≤ r) → st2.regs r = st.regs r := fun r hr ↦
    (hs2_keep r (by omega)).trans (hs1_r r (by omega))
  have hs2_0 : st2.regs 0 = n := (hs2_r 0 (by omega)).trans hr0
  have hs2_1 : st2.regs 1 = k := (hs2_r 1 (by omega)).trans hr1
  have hs2_2 : st2.regs 2 = σ := (hs2_r 2 (by omega)).trans hr2
  have hs2_3 : st2.regs 3 = tblBase := (hs2_r 3 (by omega)).trans hr3
  have hs2_4 : st2.regs 4 = 1 := (hs2_r 4 (by omega)).trans hr4
  have hs2_6 : st2.regs 6 = σ + 1 := (hs2_r 6 (by omega)).trans hr6
  have hs2_7 : st2.regs 7 = (n + 1) * (σ + 1) := (hs2_r 7 (by omega)).trans hr7
  have hs2_24 : st2.regs 24 = pos + 1 := (hs2_keep 24 (by omega)).trans hs1_24
  have hres_ltW : suffixCountByState n k σ (pos + 1) ℓ' q' < W :=
    lt_of_le_of_lt (suffixCountByState_le_pow hσ hq'_lt.le) hPowW
  let thenStmt : Stmt :=
    .seq (.block [.sub 11 1 22, .sub 12 11 4, .mul 13 12 2, .sub 14 2 23,
        .add 15 24 14, .add 15 15 13])
      (.ifLt 0 15
        (.block [.loadConst 21 0])
        (.block [.sub 25 0 15, .mul 26 11 7, .mul 12 25 6, .add 26 26 12,
          .add 26 3 26, .add 26 26 23, .loadInd 21 26]))
  let elseB : List WordRAM.Instr :=
    [.sub 11 0 24, .mul 12 11 6, .add 12 3 12, .add 12 12 23, .loadInd 21 12]
  obtain ⟨st3, heval, hs3_keep, hs3_21, hs3_mem⟩ : ∃ st3, Executes W P
      (.ifLt 22 1 thenStmt (.block elseB)) 16 st2 st3 ∧
      (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ 27 ≤ r) → st3.regs r = st2.regs r) ∧
      st3.regs 21 = suffixCountByState n k σ (pos + 1) ℓ' q' ∧
      st3.mem = st.mem := by
    by_cases hlt : ℓ' < k
    · let c' := k - ℓ'
      let req := (pos + 1) + (σ - q') + σ * (c' - 1)
      have hc'_pos : 1 ≤ c' := by omega
      have hℓ'_le : ℓ' ≤ k := by omega
      have hreq_le : req ≤ n + σ + k * σ := by
        have : σ * (c' - 1) ≤ k * σ := by
          rw [Nat.mul_comm σ (c' - 1)]
          exact Nat.mul_le_mul_right σ (by omega)
        omega
      have hreq_ltW : req < W := by omega
      have hmid_ltW : (pos + 1) + (σ - q') < W := by omega
      have hmul_ltW : (k - ℓ' - 1) * σ < W := by
        have : (k - ℓ' - 1) * σ ≤ k * σ := Nat.mul_le_mul_right σ (by omega)
        omega
      have hreq_alt_ltW : pos + 1 + (σ - q') + (k - ℓ' - 1) * σ < W := by
        rw [Nat.mul_comm]; exact hreq_ltW
      let prepB : List WordRAM.Instr :=
        [.sub 11 1 22, .sub 12 11 4, .mul 13 12 2, .sub 14 2 23, .add 15 24 14, .add 15 15 13]
      let stP := execState prepB { st2 with pc := st2.pc + elseB.length + 2 }
      have hprep : Executes W P (.block prepB) 6 { st2 with pc := st2.pc + elseB.length + 2 } stP :=
        executes_block_of_guard prepB _ (by
          dsimp only [prepB]
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
            Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
            not_false_eq_true, hs2_1, hs2_22, hs2_4, hs2_2, hs2_23, hs2_24, and_true]
          repeat' constructor <;> omega)
      have hsP_r : ∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ 27 ≤ r) → stP.regs r = st2.regs r := by
        intro r hr
        simp only [stP, prepB, execState_cons, execState_nil, stepState_def,
          Function.update_of_ne (by omega : r ≠ 11), Function.update_of_ne (by omega : r ≠ 12),
          Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 14),
          Function.update_of_ne (by omega : r ≠ 15)]
      have hsP_0 : stP.regs 0 = n := (hsP_r 0 (by omega)).trans hs2_0
      have hsP_3 : stP.regs 3 = tblBase := (hsP_r 3 (by omega)).trans hs2_3
      have hsP_6 : stP.regs 6 = σ + 1 := (hsP_r 6 (by omega)).trans hs2_6
      have hsP_7 : stP.regs 7 = (n + 1) * (σ + 1) := (hsP_r 7 (by omega)).trans hs2_7
      have hsP_11 : stP.regs 11 = c' := by simp [stP, prepB, hs2_1, hs2_22, c']
      have hsP_15 : stP.regs 15 = req := by
        simp [stP, prepB, hs2_1, hs2_22, hs2_4, hs2_2, hs2_23, hs2_24, c', req, Nat.mul_comm]
      have hsP_23 : stP.regs 23 = q' := by simp [stP, prepB, hs2_23]
      have hsP_mem : stP.mem = st.mem := hs2_mem
      clear_value stP
      by_cases hn_req : n < req
      · have hsuff_zero : suffixCountByState n k σ (pos + 1) ℓ' q' = 0 := by
          rw [suffixCountByState_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_gt hlt))]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa [c', req] using hn_req) h)
        let stZ := execState [.loadConst 21 0] { stP with pc := stP.pc + 7 + 2 }
        have hZ : Executes W P (.block [.loadConst 21 0]) 1
            { stP with pc := stP.pc + 7 + 2 } stZ :=
          executes_block_of_guard _ _ (by
            simp only [execGuard_cons, execGuard_nil, stepGuard_def, and_true]
            repeat' constructor <;> omega)
        have hifR := executes_ifLt_true (P := P) (r1 := 0) (r2 := 15)
          (sThen := .block [.loadConst 21 0])
          (sElse := .block [.sub 25 0 15, .mul 26 11 7, .mul 12 25 6, .add 26 26 12,
            .add 26 3 26, .add 26 26 23, .loadInd 21 26])
          (by omega) (by omega) (by rw [hsP_0, hsP_15]; exact hn_req) hZ
        have hifO := (executes_ifLt_true (P := P) (r1 := 22) (r2 := 1)
          (sThen := thenStmt) (sElse := .block elseB) (by omega) (by omega)
          (by rw [hs2_22, hs2_1]; exact hlt) (executes_seq hprep hifR)).mono_steps
          (k₂ := 16) (by omega)
        refine ⟨_, hifO, fun r hr ↦ ?_, ?_, hsP_mem⟩
        · dsimp only [stZ]
          simp only [execState_cons, execState_nil, stepState_def,
            Function.update_of_ne (by omega : r ≠ 21)]
          exact hsP_r r hr
        · simp [stZ, hsuff_zero]
      · have hreq_le_n : req ≤ n := Nat.le_of_not_lt hn_req
        let m' := n - req
        have hm'_le : m' ≤ n := Nat.sub_le n req
        have hsuff_val : suffixCountByState n k σ (pos + 1) ℓ' q' = countSuffixesDP σ q' m' c' := by
          rw [suffixCountByState_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_gt hlt))]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by simpa [c', req] using hn_req))
        have hdp_val : st.mem (tableAddr σ n tblBase c' m' q') = countSuffixesDP σ q' m' c' :=
          htbl c' (by omega) m' hm'_le q' hq'_lt.le
        have hdp_ltW : countSuffixesDP σ q' m' c' < W := by rw [← hsuff_val]; exact hres_ltW
        have haddr_lt_end : tableAddr σ n tblBase c' m' q' <
            tblBase + (k + 1) * (n + 1) * (σ + 1) :=
          tableAddr_lt_end (by omega : c' ≤ k) hm'_le hq'_lt.le
        have haddr_ltW : tableAddr σ n tblBase c' m' q' < W := by omega
        have haddr_eq : tblBase + (c' * ((n + 1) * (σ + 1)) + m' * (σ + 1)) + q' =
            tableAddr σ n tblBase c' m' q' := by
          rw [tableAddr_def]; ring
        have haddr_raw : tblBase + (c' * ((n + 1) * (σ + 1)) + m' * (σ + 1)) + q' < W :=
          haddr_eq.symm ▸ haddr_ltW
        have hp1_ltW : c' * ((n + 1) * (σ + 1)) < W := by omega
        have hp2_ltW : (n - req) * (σ + 1) < W := by change m' * (σ + 1) < W; omega
        have hp12_ltW : c' * ((n + 1) * (σ + 1)) + (n - req) * (σ + 1) < W := by
          change c' * ((n + 1) * (σ + 1)) + m' * (σ + 1) < W; omega
        have hbase12_ltW : tblBase + (c' * ((n + 1) * (σ + 1)) + (n - req) * (σ + 1)) < W := by
          change tblBase + (c' * ((n + 1) * (σ + 1)) + m' * (σ + 1)) < W; omega
        have haddr_ltW' : tableAddr σ n tblBase c' (n - req) q' < W := haddr_ltW
        have hdp_ltW' : countSuffixesDP σ q' (n - req) c' < W := hdp_ltW
        let readB : List WordRAM.Instr :=
          [.sub 25 0 15, .mul 26 11 7, .mul 12 25 6, .add 26 26 12,
           .add 26 3 26, .add 26 26 23, .loadInd 21 26]
        let stR := execState readB { stP with pc := stP.pc + 1 }
        have hread : Executes W P (.block readB) 7 { stP with pc := stP.pc + 1 } stR :=
          executes_block_of_guard readB _ (by
            dsimp only [readB]
            simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
              Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
              not_false_eq_true, hsP_0, hsP_15, hsP_11, hsP_7, hsP_6, hsP_3, hsP_23,
              hsP_mem, m', haddr_eq, hdp_val, and_true]
            repeat' constructor <;> omega)
        have hifR := executes_ifLt_false (P := P) (r1 := 0) (r2 := 15)
          (sThen := .block [.loadConst 21 0]) (sElse := .block readB)
          (by omega) (by omega) (by rw [hsP_0, hsP_15]; exact hreq_le_n) hread
        have hifO := (executes_ifLt_true (P := P) (r1 := 22) (r2 := 1)
          (sThen := thenStmt) (sElse := .block elseB) (by omega) (by omega)
          (by rw [hs2_22, hs2_1]; exact hlt) (executes_seq hprep hifR)).mono_steps
          (k₂ := 16) (by omega)
        refine ⟨_, hifO, fun r hr ↦ ?_, ?_, hsP_mem⟩
        · dsimp only [stR, readB]
          simp only [execState_cons, execState_nil, stepState_def,
            Function.update_of_ne (by omega : r ≠ 21), Function.update_of_ne (by omega : r ≠ 12),
            Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 26)]
          exact hsP_r r hr
        · dsimp only [stR, readB]
          simp only [execState_cons, execState_nil, stepState_def,
            Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
            not_false_eq_true, hsP_0, hsP_15, hsP_11, hsP_7, hsP_6, hsP_3, hsP_23, hsP_mem]
          rw [show n - req = m' by rfl, haddr_eq, hdp_val, hsuff_val]
    · have hk_le : k ≤ ℓ' := Nat.le_of_not_lt hlt
      let m' := n - (pos + 1)
      have hm'_le : m' ≤ n := Nat.sub_le n (pos + 1)
      have hsuff_val : suffixCountByState n k σ (pos + 1) ℓ' q' = countSuffixesDP σ q' m' 0 := by
        rw [suffixCountByState_def]; simp [hk_le, m']
      have hdp_val : st.mem (tableAddr σ n tblBase 0 m' q') = countSuffixesDP σ q' m' 0 :=
        htbl 0 (Nat.zero_le k) m' hm'_le q' hq'_lt.le
      have hdp_ltW : countSuffixesDP σ q' m' 0 < W := by rw [← hsuff_val]; exact hres_ltW
      have haddr_lt_end : tableAddr σ n tblBase 0 m' q' <
          tblBase + (k + 1) * (n + 1) * (σ + 1) :=
        tableAddr_lt_end (Nat.zero_le k) hm'_le hq'_lt.le
      have haddr_ltW : tableAddr σ n tblBase 0 m' q' < W := by omega
      have haddr_eq : tblBase + m' * (σ + 1) + q' = tableAddr σ n tblBase 0 m' q' := by
        rw [tableAddr_def]; simp [Nat.add_assoc]
      have haddr_raw : tblBase + m' * (σ + 1) + q' < W := haddr_eq.symm ▸ haddr_ltW
      have hm'_prod_ltW : (n - (pos + 1)) * (σ + 1) < W := by
        change m' * (σ + 1) < W; omega
      have hbase_prod_ltW : tblBase + (n - (pos + 1)) * (σ + 1) < W := by
        change tblBase + m' * (σ + 1) < W; omega
      have haddr_ltW' : tableAddr σ n tblBase 0 (n - (pos + 1)) q' < W := haddr_ltW
      have hdp_ltW' : countSuffixesDP σ q' (n - (pos + 1)) 0 < W := hdp_ltW
      let stE := execState elseB { st2 with pc := st2.pc + 1 }
      have helse : Executes W P (.block elseB) 5 { st2 with pc := st2.pc + 1 } stE :=
        executes_block_of_guard elseB _ (by
          dsimp only [elseB]
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
            Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
            not_false_eq_true, hs2_0, hs2_24, hs2_6, hs2_3, hs2_23, hs2_mem,
            m', haddr_eq, hdp_val, and_true]
          repeat' constructor <;> omega)
      have hifO := (executes_ifLt_false (P := P) (r1 := 22) (r2 := 1)
        (sThen := thenStmt) (sElse := .block elseB) (by omega) (by omega)
        (by rw [hs2_22, hs2_1]; exact hk_le) helse).mono_steps (k₂ := 16) (by omega)
      refine ⟨_, hifO, fun r hr ↦ ?_, ?_, hs2_mem⟩
      · dsimp only [stE, elseB]
        simp only [execState_cons, execState_nil, stepState_def,
          Function.update_of_ne (by omega : r ≠ 21), Function.update_of_ne (by omega : r ≠ 11),
          Function.update_of_ne (by omega : r ≠ 12)]
      · dsimp only [stE, elseB]
        simp only [execState_cons, execState_nil, stepState_def, Function.update_self,
          Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          hs2_0, hs2_24, hs2_6, hs2_3, hs2_23, hs2_mem]
        rw [show n - (pos + 1) = m' by rfl, haddr_eq, hdp_val, hsuff_val]
  refine ⟨st3, (executes_seq hb1 (executes_seq hnext heval)).mono_steps (k₂ := 26) (by omega),
    fun r hr ↦ (hs3_keep r hr).trans (hs2_r r hr), hs3_21, hs3_mem⟩

end Papers.arxiv_2304_04583
