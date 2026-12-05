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

public import Papers.arxiv_2304_04583.Lookup

import Mathlib.Tactic.Ring

/-!
# Ranking $k$-Subsequence Universal Words (Section 4)

Formalization of Section 4 (`\label{sec:ranking}`, lines 360–431) of Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`), establishing the
exact lexicographic rank decomposition for arbitrary words $w \in \Sigma^n$ and verifying the
$O(n k \sigma)$ Word-RAM ranking algorithm (Section 4 Theorem, lines 419–421) with
$O(n \log \sigma)$ word bit-width under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.04583».rankingPosSet`:
  position-$i$ lexicographic predecessor slice $\mathcal{R}(i)$ of $\mathcal{U}(n, k, \sigma)$.
- `Papers.«arxiv-2304.04583».card_rankingPosSet_eq`,
  `Papers.«arxiv-2304.04583».card_filter_lt_universalWords_eq`:
  prefix-count sum identity for $|\mathcal{R}(i)|$ and disjoint partition of
  $\{u \in \mathcal{U}(n, k, \sigma) \mid u < w\}$.
- `Papers.«arxiv-2304.04583».rankElem_universalWords_eq_sum`,
  `Papers.«arxiv-2304.04583».rankElem_universalWords_eq_of_isWordOver`,
  `Papers.«arxiv-2304.04583».rankElem_universalWords_le_pow`:
  1-based rank formula generalized to all $w \in \Sigma^n$ and upper bound $\sigma^n$.
- `Papers.«arxiv-2304.04583».rankingFromTableStmt`,
  `Papers.«arxiv-2304.04583».rankingFromTable_executes`:
  $O(n \sigma)$-step Word-RAM ranking loop after DP table preprocessing.
- `Papers.«arxiv-2304.04583».rankingProgram`,
  `Papers.«arxiv-2304.04583».ranking_wordRAM`:
  standalone $O(n k \sigma)$-step Word-RAM ranking program (Section 4 Theorem, lines 419–421) with
  $O(n \log \sigma)$ word bit-width when $1 \le n$, $1 \le \sigma$, and $k\sigma \le n$.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 4 (`\label{sec:ranking}`, lines 394–431): `rankingPosSet`, `card_rankingPosSet_eq`,
    `card_filter_lt_universalWords_eq`, `rankElem_universalWords_eq_of_isWordOver`,
    `rankingProgram`, `ranking_wordRAM`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. Position-by-Position Rank Decomposition (Section 4) -/

/-- Position-`i` lexicographic predecessor slice
`\mathcal{R}(i) = {u ∈ \mathcal{U}(n, k, \sigma) | u < w ∧ u[0..i) = w[0..i) ∧ u[i] < w[i]}`
(Section 4, line 400). -/
@[expose] noncomputable def rankingPosSet (n k σ : ℕ) (w : List ℕ) (i : ℕ) : Finset (List ℕ) :=
  (universalWords n k σ).filter fun u ↦ u < w ∧ u.take i = w.take i ∧ u.getD i 0 < w.getD i 0

/-- Definitional unfolding of `rankingPosSet`. -/
theorem rankingPosSet_def (n k σ : ℕ) (w : List ℕ) (i : ℕ) :
    rankingPosSet n k σ w i =
      (universalWords n k σ).filter
        fun u ↦ u < w ∧ u.take i = w.take i ∧ u.getD i 0 < w.getD i 0 :=
  rfl

/-- Membership characterization for `rankingPosSet n k σ w i`. -/
@[simp]
theorem mem_rankingPosSet_iff {n k σ : ℕ} {w : List ℕ} {i : ℕ} {u : List ℕ} :
    u ∈ rankingPosSet n k σ w i ↔
      u ∈ universalWords n k σ ∧ u < w ∧ u.take i = w.take i ∧ u.getD i 0 < w.getD i 0 := by
  simp only [rankingPosSet_def, Finset.mem_filter]

private lemma list_getD_eq_getElem {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    w.getD i 0 = w[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma take_snoc_prefix_iff_take_eq {n : ℕ} {w u : List ℕ} {i x : ℕ}
    (hw : w.length = n) (hu : u.length = n) (hi : i < n) :
    (w.take i ++ [x]) <+: u ↔ u.take i = w.take i ∧ u[i]'(by omega) = x := by
  constructor
  · rintro ⟨t, rfl⟩
    have htk : (w.take i).length = i := List.length_take_of_le (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, List.take_left' htk]
    · rw [List.getElem_append_left (by simp [htk]), List.getElem_append_right (by omega)]
      simp [htk]
  · rintro ⟨htake, hxi⟩
    have hsub : u.take (i + 1) = w.take i ++ [x] := by
      rw [List.take_succ_eq_append_getElem (by omega), htake, hxi]
    exact hsub ▸ List.take_prefix (i + 1) u

/-- Exact formula for $|\mathcal{R}(i)|$ in terms of `suffixCountByState` and `archScan` for any
word `w` of length `n` over `{1, ..., σ}` and any position `i < n`. -/
theorem card_rankingPosSet_eq {n k σ i : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) (hi : i < n) :
    (rankingPosSet n k σ w i).card =
      ∑ x ∈ Finset.Ico 1 (w[i]'(by omega)),
        suffixCountByState n k σ (i + 1)
          (archScan σ (w.take i ++ [x])).1 (archScan σ (w.take i ++ [x])).2.card := by
  have hwi_le : w[i]'(by omega) ≤ σ :=
    (mem_sigmaAlphabet_iff.mp (hw _ (List.getElem_mem (by omega)))).2
  have hpart : rankingPosSet n k σ w i =
      (Finset.Ico 1 (w[i]'(by omega))).biUnion
        fun x ↦ (universalWords n k σ).filter ((w.take i ++ [x]) <+: ·) := by
    ext u
    simp only [mem_rankingPosSet_iff, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro ⟨hu, _, htake, hget⟩
      have hu_len : u.length = n := (mem_universalWords_iff.mp hu).1
      have hui_pos : 1 ≤ u[i]'(by omega) :=
        (mem_sigmaAlphabet_iff.mp
          ((mem_universalWords_iff.mp hu).2.1 _ (List.getElem_mem (by omega)))).1
      rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)] at hget
      exact ⟨u[i]'(by omega), ⟨hui_pos, hget⟩, hu,
        (take_snoc_prefix_iff_take_eq hw_len hu_len hi).mpr ⟨htake, rfl⟩⟩
    · rintro ⟨x, ⟨_, hxw⟩, hu, hpfx⟩
      have hu_len : u.length = n := (mem_universalWords_iff.mp hu).1
      obtain ⟨htake, hux⟩ := (take_snoc_prefix_iff_take_eq hw_len hu_len hi).mp hpfx
      have hget : u.getD i 0 < w.getD i 0 := by
        rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega), hux]
        exact hxw
      have hlt : u < w :=
        (lex_iff_exists_prefix_eq hu_len hw_len).mpr ⟨i, hi, htake, by rw [hux]; exact hxw⟩
      exact ⟨hu, hlt, htake, hget⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.Ico 1 (w[i]'(by omega)) : Set ℕ)
        (fun x ↦ (universalWords n k σ).filter ((w.take i ++ [x]) <+: ·)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨hu_mem, hp₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hp₂⟩ := Finset.mem_filter.mp hu₂
    have hu_len : u.length = n := (mem_universalWords_iff.mp hu_mem).1
    have h₁ := (take_snoc_prefix_iff_take_eq hw_len hu_len hi).mp hp₁
    have h₂ := (take_snoc_prefix_iff_take_eq hw_len hu_len hi).mp hp₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hx1, hxlt⟩ := Finset.mem_Ico.mp hx
  have hpx_over : IsWordOver σ (w.take i ++ [x]) := by
    rw [isWordOver_append]
    refine ⟨fun a ha ↦ hw a (List.mem_of_mem_take ha), fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha
    subst ha
    exact mem_sigmaAlphabet_iff.mpr ⟨hx1, by omega⟩
  have hpx_len : (w.take i ++ [x]).length = i + 1 := by
    simp [List.length_take_of_le (by omega : i ≤ w.length)]
  rw [← Finset.prefixCount_def,
    prefixCount_universalWords_eq hσ (n - (i + 1)) (by omega) hpx_over, hpx_len]

/-- Disjoint partition of strictly lexicographically smaller universal words by first mismatch
position `i ∈ Finset.range n`. -/
theorem card_filter_lt_universalWords_eq {n k σ : ℕ} (_hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (_hw : IsWordOver σ w) :
    ((universalWords n k σ).filter (· < w)).card =
      ∑ i ∈ Finset.range n, (rankingPosSet n k σ w i).card := by
  have hpart : (universalWords n k σ).filter (· < w) =
      (Finset.range n).biUnion (rankingPosSet n k σ w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_rankingPosSet_iff]
    constructor
    · rintro ⟨hu, hlt⟩
      have hu_len : u.length = n := (mem_universalWords_iff.mp hu).1
      obtain ⟨i, hi, htake, hget⟩ := (lex_iff_exists_prefix_eq hu_len hw_len).mp hlt
      refine ⟨i, hi, hu, hlt, htake, ?_⟩
      rwa [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)]
    · rintro ⟨i, _, hu, hlt, _⟩
      exact ⟨hu, hlt⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) (rankingPosSet n k σ w) := by
    intro i hi j hj hne
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hui huj
    obtain ⟨hu, _, htake_i, hget_i⟩ := mem_rankingPosSet_iff.mp hui
    obtain ⟨_, _, htake_j, hget_j⟩ := mem_rankingPosSet_iff.mp huj
    have hu_len : u.length = n := (mem_universalWords_iff.mp hu).1
    rcases lt_or_gt_of_ne hne with hij | hji
    · have heq := congrArg (fun l : List ℕ ↦ l[i]?) htake_j
      simp only [List.getElem?_take, hij, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : i < u.length),
        List.getElem?_eq_getElem (by omega : i < w.length), Option.some.injEq] at heq
      rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega), heq] at hget_i
      exact lt_irrefl _ hget_i
    · have heq := congrArg (fun l : List ℕ ↦ l[j]?) htake_i
      simp only [List.getElem?_take, hji, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : j < u.length),
        List.getElem?_eq_getElem (by omega : j < w.length), Option.some.injEq] at heq
      rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega), heq] at hget_j
      exact lt_irrefl _ hget_j
  rw [hpart, Finset.card_biUnion hdisj]

/-- Exact 1-based rank decomposition `(universalWords n k σ).rankElem w = 1 + ∑ i < n, |R(i)|`
for any word `w` of length `n` over `{1, ..., σ}`. -/
theorem rankElem_universalWords_eq_sum {n k σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    (universalWords n k σ).rankElem w =
      1 + ∑ i ∈ Finset.range n, (rankingPosSet n k σ w i).card := by
  rw [Finset.rankElem_def]
  have hfilt : @Finset.filter (List ℕ) (· < w) (fun y ↦ LinearOrder.toDecidableLT y w)
      (universalWords n k σ) = (universalWords n k σ).filter (· < w) := by
    ext y; simp
  rw [hfilt, card_filter_lt_universalWords_eq hσ hw_len hw, Nat.add_comm]

/-- Generalized Section 4 rank formula (line 396): `List.lexRankByCount` evaluated with
`suffixCountByState` agrees with `(universalWords n k σ).rankElem w` for every word `w` of
length `n` over `{1, ..., σ}`, without requiring `w ∈ universalWords n k σ`. -/
theorem rankElem_universalWords_eq_of_isWordOver {n k σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    List.lexRankByCount
        (fun p ↦ if IsWordOver σ p then
          suffixCountByState n k σ p.length (archScan σ p).1 (archScan σ p).2.card else 0) w =
      (universalWords n k σ).rankElem w := by
  rw [List.lexRankByCount_def, hw_len, rankElem_universalWords_eq_sum hσ hw_len hw]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [list_getD_eq_getElem (by omega), card_rankingPosSet_eq hσ hw_len hw hi]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hx1, hxlt⟩ := Finset.mem_Ico.mp hx
  have hwi_le : w[i]'(by omega) ≤ σ :=
    (mem_sigmaAlphabet_iff.mp (hw _ (List.getElem_mem (by omega)))).2
  have hpx_over : IsWordOver σ (w.take i ++ [x]) := by
    rw [isWordOver_append]
    refine ⟨fun a ha ↦ hw a (List.mem_of_mem_take ha), fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha
    subst ha
    exact mem_sigmaAlphabet_iff.mpr ⟨hx1, by omega⟩
  have hpx_len : (w.take i ++ [x]).length = i + 1 := by
    simp [List.length_take_of_le (by omega : i ≤ w.length)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpx_over h), hpx_len]

/-- Upper bound `(universalWords n k σ).rankElem w ≤ σ ^ n` for every word `w` of length `n`
over `{1, ..., σ}`, ensuring the running rank stays below the Word-RAM word bound. -/
theorem rankElem_universalWords_le_pow {n k σ : ℕ} {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    (universalWords n k σ).rankElem w ≤ σ ^ n := by
  rw [Finset.rankElem_def]
  have hfilt : @Finset.filter (List ℕ) (· < w) (fun y ↦ LinearOrder.toDecidableLT y w)
      (universalWords n k σ) = (universalWords n k σ).filter (· < w) := by
    ext y; simp
  rw [hfilt]
  have hw_mem : w ∈ wordsOfLength n σ := mem_wordsOfLength_iff.mpr ⟨hw_len, hw⟩
  have hsub : (universalWords n k σ).filter (· < w) ⊆ (wordsOfLength n σ).erase w := by
    intro u hu
    obtain ⟨hu_mem, hu_lt⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu_len, hu_univ⟩ := mem_universalWords_iff.mp hu_mem
    exact Finset.mem_erase.mpr ⟨ne_of_lt hu_lt, mem_wordsOfLength_iff.mpr ⟨hu_len, hu_univ.1⟩⟩
  have hcard := Finset.card_le_card hsub
  have herase : ((wordsOfLength n σ).erase w).card + 1 = σ ^ n := by
    rw [Finset.card_erase_add_one hw_mem, card_wordsOfLength]
  omega

/-! ### 2. Word-RAM Ranking Subroutine (`O(n σ)` after DP Table Construction) -/

/-- Bounded-word RAM ranking loop from a precomputed DP table at `r3 = tblBase` with input word
at `r27 = wordBase` and zero-initialized timestamp array at `r16 = seenBase`. Computes
`r28 := (universalWords n k σ).rankElem w` in `n * (30 * σ + 19) + 6` steps while preserving
`r0..r7`, `r16`, `r27`, `r30..`, and memory outside `[seenBase + 1, seenBase + σ]`. -/
def rankingFromTableStmt : Stmt :=
  .seq (.block [.loadConst 17 0, .loadConst 18 0, .loadConst 19 0, .loadConst 28 1])
    (.whileLt 17 0
      (.seq (.block [.add 29 27 17, .loadInd 29 29, .loadConst 20 1])
        (.seq
          (.whileLt 20 29
            (.seq evalNextSuffixCountStmt (.block [.add 28 28 21, .add 20 20 4])))
          (.seq (archStepStmt 20) (.block [.add 17 17 4])))))

/-- Compiled instruction count of `rankingFromTableStmt`. -/
@[simp]
theorem rankingFromTableStmt_size : rankingFromTableStmt.size = 64 := by
  simp only [rankingFromTableStmt, Stmt.size_seq, Stmt.size_block, Stmt.size_whileLt,
    evalNextSuffixCountStmt_size, archStepStmt_size, List.length_cons, List.length_nil]

private lemma sum_Ico_succ_right_ranking {f : ℕ → ℕ} {x : ℕ} (hx : 1 ≤ x) :
    ∑ y ∈ Finset.Ico 1 (x + 1), f y = (∑ y ∈ Finset.Ico 1 x, f y) + f x := by
  have heq : Finset.Ico 1 (x + 1) = insert x (Finset.Ico 1 x) := by
    ext y; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [heq, Finset.sum_insert (by simp), Nat.add_comm]

/-- Hoare-style specification and `O(n σ)` step bound for `rankingFromTableStmt`. -/
theorem rankingFromTable_executes {W : ℕ} {P : WordRAM.Program}
    (hR : 30 ≤ P.numRegs) {n k σ tblBase seenBase wordBase : ℕ} (hσ : 1 ≤ σ)
    {w : List ℕ} (hw_len : w.length = n) (hw : IsWordOver σ w)
    (hseenW : seenBase + σ < W)
    (hEndW : tblBase + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W)
    (hwordW : wordBase + n ≤ W) (hPowW : σ ^ n < W)
    (hdisj_word : wordBase + n ≤ seenBase + 1 ∨ seenBase + σ < wordBase)
    (hdisj_tbl : tblBase + (k + 1) * (n + 1) * (σ + 1) ≤ seenBase + 1 ∨ seenBase + σ < tblBase)
    (st : WordRAM.State)
    (hr0 : st.regs 0 = n) (hr1 : st.regs 1 = k) (hr2 : st.regs 2 = σ) (hr3 : st.regs 3 = tblBase)
    (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1) (hr7 : st.regs 7 = (n + 1) * (σ + 1))
    (hr16 : st.regs 16 = seenBase) (hr27 : st.regs 27 = wordBase)
    (hmw : ∀ (i : ℕ) (hi : i < n), st.mem (wordBase + i) = w[i]'(by rw [hw_len]; exact hi))
    (htbl : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
      st.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c)
    (hseen0 : ∀ b ∈ sigmaAlphabet σ, st.mem (seenBase + b) = 0) :
    ∃ st', Executes W P rankingFromTableStmt (n * (30 * σ + 19) + 6) st st' ∧
      (∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ 30 ≤ r) → st'.regs r = st.regs r) ∧
      st'.regs 28 = (universalWords n k σ).rankElem w ∧
      (∀ addr, addr < seenBase + 1 ∨ seenBase + σ < addr → st'.mem addr = st.mem addr) := by
  have h1_ltW : 1 < W := lt_of_le_of_lt (Nat.one_le_pow n σ hσ) hPowW
  have hn_ltW : n < W := by
    have h1 : n + 1 ≤ (k + 1) * (n + 1) * (σ + 1) := by
      calc n + 1 ≤ (n + 1) * (σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ (k + 1) * ((n + 1) * (σ + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        _ = (k + 1) * (n + 1) * (σ + 1) := by ring
    omega
  have hn2_ltW : n + 2 < W := by
    have h1 : 2 * (n + 1) ≤ (k + 1) * (n + 1) * (σ + 1) := by
      have ha : 2 ≤ (k + 1) * (σ + 1) := by
        calc 2 = 1 * 2 := by decide
          _ ≤ (k + 1) * (σ + 1) := Nat.mul_le_mul (Nat.succ_pos k) (by omega)
      calc 2 * (n + 1) ≤ (k + 1) * (σ + 1) * (n + 1) := Nat.mul_le_mul_right _ ha
        _ = (k + 1) * (n + 1) * (σ + 1) := by ring
    omega
  have hσ_ltW : σ < W := by
    have h1 : σ + 1 ≤ (k + 1) * (n + 1) * (σ + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n))
    omega
  have hrank_le : (universalWords n k σ).rankElem w ≤ σ ^ n :=
    rankElem_universalWords_le_pow hw_len hw
  have hrank_eq := rankElem_universalWords_eq_sum (k := k) hσ hw_len hw
  let initIs : List WordRAM.Instr :=
    [.loadConst 17 0, .loadConst 18 0, .loadConst 19 0, .loadConst 28 1]
  let st1 := execState initIs st
  have hinit : Executes W P (.block initIs) 4 st st1 :=
    executes_block_of_guard initIs st (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 28 → st1.regs r = st.regs r := fun r hr ↦ by
    simp [st1, initIs, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hs1_17 : st1.regs 17 = 0 := by simp [st1, initIs]
  have hs1_18 : st1.regs 18 = 0 := by simp [st1, initIs]
  have hs1_19 : st1.regs 19 = 0 := by simp [st1, initIs]
  have hs1_28 : st1.regs 28 = 1 := by simp [st1, initIs]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  let InvOut (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ pos ≤ n, n - pos = v ∧
      (∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ 30 ≤ r) → regs r = st.regs r) ∧
      regs 17 = pos ∧
      regs 18 = (archScan σ (w.take pos)).1 ∧
      regs 19 = (archScan σ (w.take pos)).2.card ∧
      regs 28 = 1 + ∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card ∧
      (∀ b ∈ sigmaAlphabet σ,
        mem (seenBase + b) = regs 18 + 1 ↔ b ∈ (archScan σ (w.take pos)).2) ∧
      (∀ b ∈ sigmaAlphabet σ, mem (seenBase + b) ≤ regs 18 + 1) ∧
      (∀ addr, addr < seenBase + 1 ∨ seenBase + σ < addr → mem addr = st.mem addr)
  let innerBody : Stmt := .seq evalNextSuffixCountStmt (.block [.add 28 28 21, .add 20 20 4])
  let outerBody : Stmt :=
    .seq (.block [.add 29 27 17, .loadInd 29 29, .loadConst 20 1])
      (.seq (.whileLt 20 29 innerBody) (.seq (archStepStmt 20) (.block [.add 17 17 4])))
  have hstep_inner : ∀ (pos : ℕ) (hpos : pos < n) (s : WordRAM.State)
      (hpres : ∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ 30 ≤ r) → s.regs r = st.regs r)
      (hr17' : s.regs 17 = pos) (hr18' : s.regs 18 = (archScan σ (w.take pos)).1)
      (hr19' : s.regs 19 = (archScan σ (w.take pos)).2.card)
      (hr28' : s.regs 28 = 1 + ∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card)
      (hseen : ∀ b ∈ sigmaAlphabet σ,
        s.mem (seenBase + b) = s.regs 18 + 1 ↔ b ∈ (archScan σ (w.take pos)).2)
      (hseen_le : ∀ b ∈ sigmaAlphabet σ, s.mem (seenBase + b) ≤ s.regs 18 + 1)
      (htbl_s : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
        s.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c)
      (h18_ltW : s.regs 18 + 2 < W) (s1 : WordRAM.State)
      (hs1_pres : ∀ r, r ≠ 20 ∧ r ≠ 29 → s1.regs r = s.regs r)
      (hs1_20 : s1.regs 20 = 1)
      (hs1_29 : s1.regs 29 = w[pos]'(by rw [hw_len]; exact hpos))
      (hs1_mem' : s1.mem = s.mem),
      ∃ s2, Executes W P (.whileLt 20 29 innerBody) (30 * σ + 2) s1 s2 ∧
        (∀ r, (r ≤ 7 ∨ r = 16 ∨ (17 ≤ r ∧ r ≤ 19) ∨ r = 27 ∨ 30 ≤ r) → s2.regs r = s.regs r) ∧
        s2.regs 20 = w[pos]'(by rw [hw_len]; exact hpos) ∧
        s2.regs 28 = 1 + ∑ j ∈ Finset.range (pos + 1), (rankingPosSet n k σ w j).card ∧
        s2.mem = s.mem := by
    intro pos hpos s hpres hr17' hr18' hr19' hr28' hseen hseen_le htbl_s h18_ltW s1
      hs1_pres hs1_20 hs1_29 hs1_mem'
    have hp_over : IsWordOver σ (w.take pos) := fun a ha ↦ hw a (List.mem_of_mem_take ha)
    have hwi_mem_σ : w[pos]'(by rw [hw_len]; exact hpos) ∈ sigmaAlphabet σ :=
      hw _ (List.getElem_mem (by rw [hw_len]; exact hpos))
    obtain ⟨hwi1, hwiσ⟩ := mem_sigmaAlphabet_iff.mp hwi_mem_σ
    let wi := w[pos]'(by rw [hw_len]; exact hpos)
    let fNext : ℕ → ℕ := fun y ↦
      suffixCountByState n k σ (pos + 1)
        (archScan σ (w.take pos ++ [y])).1 (archScan σ (w.take pos ++ [y])).2.card
    have hpos_card : (rankingPosSet n k σ w pos).card = ∑ y ∈ Finset.Ico 1 wi, fNext y :=
      card_rankingPosSet_eq hσ hw_len hw hpos
    let InvIn (u : ℕ) (regs mem : ℕ → ℕ) : Prop :=
      ∃ x, 1 ≤ x ∧ x ≤ wi ∧ wi - x = u ∧
        (∀ r, (r ≤ 7 ∨ r = 16 ∨ (17 ≤ r ∧ r ≤ 19) ∨ r = 27 ∨ 30 ≤ r) → regs r = s.regs r) ∧
        regs 20 = x ∧ regs 29 = wi ∧
        regs 28 = 1 + (∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card) +
          ∑ y ∈ Finset.Ico 1 x, fNext y ∧
        mem = s.mem
    have hstep_in : ∀ u (t : WordRAM.State), InvIn (u + 1) t.regs t.mem →
        t.regs 20 < t.regs 29 ∧
        ∃ t', Executes W P innerBody 28 { t with pc := t.pc + 2 } t' ∧
          InvIn u t'.regs t'.mem := by
      rintro u t ⟨x, hx1, hx_le, hu, tpres, tr20, tr29, tr28, tmem⟩
      have hx_lt : x < wi := by omega
      have hx_mem : x ∈ sigmaAlphabet σ := mem_sigmaAlphabet_iff.mpr ⟨hx1, by omega⟩
      refine ⟨by omega, ?_⟩
      have ht0 : t.regs 0 = n := (tpres 0 (by omega)).trans ((hpres 0 (by omega)).trans hr0)
      have ht1 : t.regs 1 = k := (tpres 1 (by omega)).trans ((hpres 1 (by omega)).trans hr1)
      have ht2 : t.regs 2 = σ := (tpres 2 (by omega)).trans ((hpres 2 (by omega)).trans hr2)
      have ht3 : t.regs 3 = tblBase := (tpres 3 (by omega)).trans ((hpres 3 (by omega)).trans hr3)
      have ht4 : t.regs 4 = 1 := (tpres 4 (by omega)).trans ((hpres 4 (by omega)).trans hr4)
      have ht6 : t.regs 6 = σ + 1 := (tpres 6 (by omega)).trans ((hpres 6 (by omega)).trans hr6)
      have ht7 : t.regs 7 = (n + 1) * (σ + 1) :=
        (tpres 7 (by omega)).trans ((hpres 7 (by omega)).trans hr7)
      have ht16 : t.regs 16 = seenBase :=
        (tpres 16 (by omega)).trans ((hpres 16 (by omega)).trans hr16)
      have ht17 : t.regs 17 = pos := (tpres 17 (by omega)).trans hr17'
      have ht18 : t.regs 18 = (archScan σ (w.take pos)).1 := (tpres 18 (by omega)).trans hr18'
      have ht19 : t.regs 19 = (archScan σ (w.take pos)).2.card :=
        (tpres 19 (by omega)).trans hr19'
      have ht18_ltW : t.regs 18 + 2 < W := by rw [ht18, ← hr18']; exact h18_ltW
      have hseen_t : ∀ b ∈ sigmaAlphabet σ,
          t.mem (seenBase + b) = t.regs 18 + 1 ↔ b ∈ (archScan σ (w.take pos)).2 := by
        intro b hb; rw [tmem, ht18, ← hr18']; exact hseen b hb
      have hseen_le_t : ∀ b ∈ sigmaAlphabet σ, t.mem (seenBase + b) ≤ t.regs 18 + 1 := by
        intro b hb; rw [tmem, ht18, ← hr18']; exact hseen_le b hb
      have htbl_t : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
          t.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c := by
        intro c hc m hm q hq; rw [tmem]; exact htbl_s c hc m hm q hq
      obtain ⟨tE, hE, htE_pres, htE_21, htE_mem⟩ :=
        executes_evalNextSuffixCount (W := W) (P := P) (by omega) hσ hpos hx_mem hp_over
          hseenW hEndW hPowW { t with pc := t.pc + 2 }
          ht0 ht1 ht2 ht3 ht4 ht6 ht7 ht16 ht17 ht18 ht19 tr20 ht18_ltW
          hseen_t hseen_le_t htbl_t
      have hIco_sub : Finset.Ico 1 (x + 1) ⊆ Finset.Ico 1 wi := by
        intro y hy; simp only [Finset.mem_Ico] at hy ⊢; omega
      have hsum_le_pos :
          ∑ y ∈ Finset.Ico 1 (x + 1), fNext y ≤ (rankingPosSet n k σ w pos).card := by
        rw [hpos_card]
        exact Finset.sum_le_sum_of_subset hIco_sub
      have hrange_sub : Finset.range (pos + 1) ⊆ Finset.range n := by
        intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      have hpartial_le : t.regs 28 + fNext x ≤ (universalWords n k σ).rankElem w := by
        calc t.regs 28 + fNext x
            = 1 + (∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card +
                ∑ y ∈ Finset.Ico 1 (x + 1), fNext y) := by
              rw [tr28, sum_Ico_succ_right_ranking hx1]; omega
          _ ≤ 1 + (∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card +
                (rankingPosSet n k σ w pos).card) := by omega
          _ = 1 + ∑ j ∈ Finset.range (pos + 1), (rankingPosSet n k σ w j).card := by
              rw [Finset.sum_range_succ]
          _ ≤ 1 + ∑ j ∈ Finset.range n, (rankingPosSet n k σ w j).card :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset hrange_sub) 1
          _ = (universalWords n k σ).rankElem w := hrank_eq.symm
      have htE_28 : tE.regs 28 = t.regs 28 := htE_pres 28 (by omega)
      have htE_20 : tE.regs 20 = x := (htE_pres 20 (by omega)).trans tr20
      have htE_4 : tE.regs 4 = 1 := (htE_pres 4 (by omega)).trans ht4
      let tailB : List WordRAM.Instr := [.add 28 28 21, .add 20 20 4]
      let t' := execState tailB tE
      have htail : Executes W P (.block tailB) 2 tE t' :=
        executes_block_of_guard tailB tE (by
          dsimp only [tailB]
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
            Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
            not_false_eq_true, htE_28, htE_21, htE_20, htE_4, and_true]
          dsimp only [fNext] at hpartial_le
          repeat' constructor <;> omega)
      have ht'_pres : ∀ r, r ≠ 20 ∧ r ≠ 28 → t'.regs r = tE.regs r := fun r hr ↦ by
        simp [t', tailB, hr.1, hr.2]
      have ht'_20 : t'.regs 20 = x + 1 := by simp [t', tailB, htE_20, htE_4]
      have ht'_28 : t'.regs 28 = 1 + (∑ j ∈ Finset.range pos, (rankingPosSet n k σ w j).card) +
          ∑ y ∈ Finset.Ico 1 (x + 1), fNext y := by
        simp only [t', tailB, execState_cons, execState_nil, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, htE_28, htE_21, tr28]
        rw [sum_Ico_succ_right_ranking hx1, Nat.add_assoc]
      have ht'_mem : t'.mem = tE.mem := rfl
      clear_value t'
      exact ⟨t', Executes.mono_steps (k₂ := 28) (executes_seq hE htail) (by omega),
        x + 1, by omega, by omega, by omega,
        fun r hr ↦ (ht'_pres r ⟨by omega, by omega⟩).trans
          ((htE_pres r (by omega)).trans (tpres r hr)),
        ht'_20, (ht'_pres 29 (by decide)).trans ((htE_pres 29 (by omega)).trans tr29),
        ht'_28, ht'_mem.trans (htE_mem.trans tmem)⟩
    have hinv_in0 : InvIn (wi - 1) s1.regs s1.mem :=
      ⟨1, le_rfl, hwi1, rfl, fun r hr ↦ hs1_pres r ⟨by omega, by omega⟩,
        hs1_20, hs1_29, by simp [hs1_pres 28 (by decide), hr28'], hs1_mem'⟩
    obtain ⟨s2, hinv_inF, hrun_in⟩ := executes_whileLt (by omega) (by omega) InvIn
      (fun regs mem ⟨x, _, hx_le, hu, _, tr20, tr29, _⟩ ↦ by omega) hstep_in (wi - 1) s1 hinv_in0
    rcases hinv_inF with ⟨xF, hxF1, hxF_le, huF, hs2_pres, hs2_20, _, hs2_28, hs2_mem⟩
    have hxF_eq : xF = wi := by omega
    rw [hxF_eq] at hs2_20 hs2_28
    have hs2_28_eq :
        s2.regs 28 = 1 + ∑ j ∈ Finset.range (pos + 1), (rankingPosSet n k σ w j).card := by
      rw [hs2_28, Nat.add_assoc, ← hpos_card, Finset.sum_range_succ]
    have hrun_in_bd : Executes W P (.whileLt 20 29 innerBody) (30 * σ + 2) s1 s2 :=
      Executes.mono_steps (k₂ := 30 * σ + 2) hrun_in (by
        have h1 : wi - 1 ≤ σ := by omega
        have h2 : (wi - 1) * (28 + 2) ≤ σ * 30 := Nat.mul_le_mul h1 (by decide)
        omega)
    exact ⟨s2, hrun_in_bd, hs2_pres, hs2_20, hs2_28_eq, hs2_mem⟩
  have hstep_out : ∀ v (s : WordRAM.State), InvOut (v + 1) s.regs s.mem →
      s.regs 17 < s.regs 0 ∧
      ∃ s', Executes W P outerBody (30 * σ + 17) { s with pc := s.pc + 2 } s' ∧
        InvOut v s'.regs s'.mem := by
    rintro v s ⟨pos, hpos_le, hv, hpres, hr17', hr18', hr19', hr28', hseen, hseen_le, hfrm⟩
    have hpos : pos < n := by omega
    have hpres0 : s.regs 0 = n := (hpres 0 (by omega)).trans hr0
    have hpres2 : s.regs 2 = σ := (hpres 2 (by omega)).trans hr2
    have hpres4 : s.regs 4 = 1 := (hpres 4 (by omega)).trans hr4
    have hpres16 : s.regs 16 = seenBase := (hpres 16 (by omega)).trans hr16
    have hpres27 : s.regs 27 = wordBase := (hpres 27 (by omega)).trans hr27
    refine ⟨by omega, ?_⟩
    have hp_over : IsWordOver σ (w.take pos) := fun a ha ↦ hw a (List.mem_of_mem_take ha)
    have hwi_mem_σ : w[pos]'(by rw [hw_len]; exact hpos) ∈ sigmaAlphabet σ :=
      hw _ (List.getElem_mem (by rw [hw_len]; exact hpos))
    obtain ⟨hwi1, hwiσ⟩ := mem_sigmaAlphabet_iff.mp hwi_mem_σ
    have hwi_mem : s.mem (wordBase + pos) = w[pos]'(by rw [hw_len]; exact hpos) := by
      have hdisj_i : wordBase + pos < seenBase + 1 ∨ seenBase + σ < wordBase + pos := by
        rcases hdisj_word with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [hfrm _ hdisj_i, hmw pos hpos]
    have htbl_s : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
        s.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c := by
      intro c hc m hm q hq
      have hlt_end := tableAddr_lt_end (σ := σ) (M := n) (base := tblBase) hc hm hq
      have hlo : tblBase ≤ tableAddr σ n tblBase c m q := by
        rw [tableAddr_def]; omega
      have hdisj_t : tableAddr σ n tblBase c m q < seenBase + 1 ∨
          seenBase + σ < tableAddr σ n tblBase c m q := by
        rcases hdisj_tbl with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [hfrm _ hdisj_t, htbl c hc m hm q hq]
    have h18_ltW : s.regs 18 + 2 < W := by
      have h1 : (archScan σ (w.take pos)).1 ≤ (w.take pos).length :=
        archScan_fst_le_length σ (w.take pos)
      have h2 : (w.take pos).length ≤ pos := List.length_take_le pos w
      omega
    let preIs : List WordRAM.Instr := [.add 29 27 17, .loadInd 29 29, .loadConst 20 1]
    let s1 := execState preIs { s with pc := s.pc + 2 }
    have hpre : Executes W P (.block preIs) 3 { s with pc := s.pc + 2 } s1 :=
      executes_block_of_guard preIs _ (by
        dsimp only [preIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, hpres27, hr17', hwi_mem, and_true]
        repeat' constructor <;> omega)
    have hs1_pres : ∀ r, r ≠ 20 ∧ r ≠ 29 → s1.regs r = s.regs r := fun r hr ↦ by
      simp [s1, preIs, hr.1, hr.2]
    have hs1_20 : s1.regs 20 = 1 := by simp [s1, preIs]
    have hs1_29 : s1.regs 29 = w[pos]'(by rw [hw_len]; exact hpos) := by
      simp [s1, preIs, hpres27, hr17', hwi_mem]
    have hs1_mem' : s1.mem = s.mem := rfl
    clear_value s1
    obtain ⟨s2, hrun_in_bd, hs2_pres, hs2_20, hs2_28_eq, hs2_mem⟩ :=
      hstep_inner pos hpos s hpres hr17' hr18' hr19' hr28' hseen hseen_le htbl_s h18_ltW
        s1 hs1_pres hs1_20 hs1_29 hs1_mem'
    have hs2_2 : s2.regs 2 = σ := (hs2_pres 2 (by omega)).trans hpres2
    have hs2_4 : s2.regs 4 = 1 := (hs2_pres 4 (by omega)).trans hpres4
    have hs2_16 : s2.regs 16 = seenBase := (hs2_pres 16 (by omega)).trans hpres16
    have hs2_18 : s2.regs 18 = (archScan σ (w.take pos)).1 := (hs2_pres 18 (by omega)).trans hr18'
    have hs2_19 : s2.regs 19 = (archScan σ (w.take pos)).2.card :=
      (hs2_pres 19 (by omega)).trans hr19'
    have hs2_18W : s2.regs 18 + 2 < W := by rw [hs2_18, ← hr18']; exact h18_ltW
    have hs2_20_mem : s2.regs 20 ∈ sigmaAlphabet σ := by rw [hs2_20]; exact hwi_mem_σ
    have hseen_s2 : ∀ b ∈ sigmaAlphabet σ,
        s2.mem (seenBase + b) = s2.regs 18 + 1 ↔ b ∈ (archScan σ (w.take pos)).2 := by
      intro b hb; rw [hs2_mem, hs2_18, ← hr18']; exact hseen b hb
    have hseen_le_s2 : ∀ b ∈ sigmaAlphabet σ, s2.mem (seenBase + b) ≤ s2.regs 18 + 1 := by
      intro b hb; rw [hs2_mem, hs2_18, ← hr18']; exact hseen_le b hb
    obtain ⟨s3, harch, hs3_pres, hs3_18, hs3_19, hs3_seen, hs3_seen_le, hs3_frm⟩ :=
      executes_archStep (W := W) (P := P) (by omega) hσ (lastBase := seenBase) (valReg := 20)
        (by decide) (by decide) hp_over (by omega) s2
        hs2_2 hs2_4 hs2_16 hs2_18 hs2_19 hs2_18W hs2_20_mem hseen_s2 hseen_le_s2
    have htake_succ : w.take pos ++ [s2.regs 20] = w.take (pos + 1) := by
      rw [hs2_20]; exact (List.take_succ_eq_append_getElem (by rw [hw_len]; exact hpos)).symm
    rw [htake_succ] at hs3_18 hs3_19 hs3_seen
    have hs3_17 : s3.regs 17 = pos :=
      (hs3_pres 17 (by decide)).trans ((hs2_pres 17 (by omega)).trans hr17')
    have hs3_4 : s3.regs 4 = 1 := (hs3_pres 4 (by decide)).trans hs2_4
    let s4 := execState [.add 17 17 4] s3
    have hinc : Executes W P (.block [.add 17 17 4]) 1 s3 s4 :=
      executes_block_of_guard [.add 17 17 4] s3 (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, hs3_17, hs3_4, and_true]
        repeat' constructor <;> omega)
    have hs4_r : ∀ r, r ≠ 17 → s4.regs r = s3.regs r := fun r hr ↦ by simp [s4, hr]
    have hs4_17 : s4.regs 17 = pos + 1 := by simp [s4, hs3_17, hs3_4]
    have hs4_mem : s4.mem = s3.mem := rfl
    clear_value s4
    refine ⟨s4, Executes.mono_steps (k₂ := 30 * σ + 17)
      (executes_seq hpre (executes_seq hrun_in_bd (executes_seq harch hinc))) (by omega),
      pos + 1, by omega, by omega, ?_, hs4_17,
      (hs4_r 18 (by decide)).trans hs3_18, (hs4_r 19 (by decide)).trans hs3_19,
      (hs4_r 28 (by decide)).trans ((hs3_pres 28 (by decide)).trans hs2_28_eq),
      ?_, ?_, ?_⟩
    · intro r hr
      exact (hs4_r r (by omega)).trans ((hs3_pres r (by omega)).trans
        ((hs2_pres r (by omega)).trans (hpres r hr)))
    · intro b hb; rw [hs4_mem, (hs4_r 18 (by decide))]; exact hs3_seen b hb
    · intro b hb; rw [hs4_mem, (hs4_r 18 (by decide))]; exact hs3_seen_le b hb
    · intro addr haddr; rw [hs4_mem, hs3_frm addr haddr, hs2_mem]; exact hfrm addr haddr
  have hinv0 : InvOut n st1.regs st1.mem :=
    ⟨0, Nat.zero_le n, by omega, fun r hr ↦ hs1_r r ⟨by omega, by omega, by omega, by omega⟩,
      hs1_17, by simpa [archScan_nil] using hs1_18, by simpa [archScan_nil] using hs1_19,
      by simpa using hs1_28,
      fun b hb ↦ by rw [hs1_mem, hseen0 b hb, hs1_18, List.take_zero, archScan_nil]; simp,
      fun b hb ↦ by rw [hs1_mem, hseen0 b hb, hs1_18]; simp,
      fun _ _ ↦ by rw [hs1_mem]⟩
  obtain ⟨stF, hinvF, hrunF⟩ := executes_whileLt (by omega) (by omega) InvOut
    (fun regs mem ⟨pos, hpos_le, hv, hpres, hr17', _⟩ ↦ by
      rw [hr17', (hpres 0 (by omega)).trans hr0]; omega)
    hstep_out n st1 hinv0
  rcases hinvF with ⟨posF, hposF_le, hvF, hpresF, _, _, _, hr28F, _, _, hfrmF⟩
  have hposF_eq : posF = n := by omega
  rw [hposF_eq] at hr28F
  refine ⟨stF, Executes.mono_steps (k₂ := n * (30 * σ + 19) + 6) (executes_seq hinit hrunF)
    (by simp only [show 30 * σ + 17 + 2 = 30 * σ + 19 by omega]; omega), hpresF, ?_, hfrmF⟩
  rw [hr28F, hrank_eq]

/-! ### 3. Standalone $O(n k \sigma)$ Ranking Word-RAM Program (Section 4 Theorem) -/

/-- Standalone Word-RAM program (Section 4 Theorem, lines 419–421) reading `[n, k, σ] ++ w`
from memory and writing the 1-based rank of `w` in $\mathcal{U}(n, k, \sigma)$ to `mem[3 + n]`.
Uses `tblBase = 4 + n`, `seenBase = 4 + n + (k + 1) * (n + 1) * (σ + 1)`, and `wordBase = 3`. -/
def rankingProgram : WordRAM.Program :=
  (Stmt.seq
    (.block [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
      .loadConst 10 2, .loadInd 2 10, .mul 11 1 2, .loadConst 3 4, .add 3 3 0])
    (.ifLt 0 11
      (.block [.loadConst 10 3, .add 10 10 0, .loadConst 11 1, .storeInd 10 11])
      (.seq countSuffixesTableStmt
        (.seq (.block [.mul 16 8 7, .add 16 16 3, .loadConst 27 3])
          (.seq rankingFromTableStmt
            (.block [.add 10 27 0, .storeInd 10 28])))))).toProgram 32

/-- **Theorem (Section 4, lines 419–421):** `rankingProgram` computes
`(universalWords n k σ).rankElem w` at `mem[3 + n]` for every `w : List ℕ` of length `n` over
`{1, ..., σ}` (`1 ≤ σ`) in `20 * (n + 1) * (k + 1) * (σ + 1) + n * (30 * σ + 19) + 32` Word-RAM
steps with word bound `fullWordBound (4 + n) n k σ`, which has $O(n \log \sigma)$ bit-width
whenever `1 ≤ n` and `k * σ ≤ n`. -/
theorem ranking_wordRAM (n k σ : ℕ) (hσ : 1 ≤ σ) {w : List ℕ}
    (hw_len : w.length = n) (hw : IsWordOver σ w) :
    ∃ outMem : ℕ → ℕ,
      rankingProgram.OutputsWithin (fullWordBound (4 + n) n k σ) ([n, k, σ] ++ w)
        (20 * (n + 1) * (k + 1) * (σ + 1) + n * (30 * σ + 19) + 32) outMem ∧
      outMem (3 + n) = (universalWords n k σ).rankElem w ∧
      (1 ≤ n → k * σ ≤ n →
        Nat.clog 2 (fullWordBound (4 + n) n k σ) ≤ 3 * n * Nat.clog 2 (σ + 1) + 9) := by
  let P := rankingProgram
  have hR : P.numRegs = 32 := rfl
  let W := fullWordBound (4 + n) n k σ
  have hW_tbl : (4 + n) + (k + 1) * (n + 1) * (σ + 1) + σ + 256 ≤ W := by
    rw [show W = fullWordBound (4 + n) n k σ by rfl, fullWordBound_def]
    exact le_max_left _ _
  have hW_word : wordSizeBound (n + k * σ) σ ≤ W := by
    rw [show W = fullWordBound (4 + n) n k σ by rfl, fullWordBound_def]
    exact le_max_right _ _
  have hW_pow_big : σ ^ (n + k * σ) < W := by
    have h1 : σ ^ (n + k * σ) < wordSizeBound (n + k * σ) σ := by
      rw [wordSizeBound_def]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_lt_of_le h1 hW_word
  have hW_pow : σ ^ n < W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hσ (Nat.le_add_right n (k * σ))) hW_pow_big
  have hW_nkσ : n + k * σ + σ + 4 ≤ W := by
    have h1 : n + k * σ + σ + 4 ≤ wordSizeBound (n + k * σ) σ := by
      rw [wordSizeBound_def]
      exact le_max_left _ _
    exact h1.trans hW_word
  have hW_n : n < W := by omega
  have hW_σ : σ < W := by omega
  have hW_k : k < W := by
    have : k + 1 ≤ (k + 1) * ((n + 1) * (σ + 1)) :=
      Nat.le_mul_of_pos_right (k + 1) (Nat.mul_pos (Nat.succ_pos n) (by omega))
    rw [← Nat.mul_assoc] at this
    omega
  have hW_kσ : k * σ < W := by omega
  have hin : ∀ x ∈ ([n, k, σ] ++ w), x < W := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hxw
    · exact hW_n
    · exact hW_k
    · exact hW_σ
    · have := (mem_sigmaAlphabet_iff.mp (hw x hxw)).2
      omega
  have hlen_in : ([n, k, σ] ++ w).length = n + 3 := by simp [hw_len]
  have hlen_le : ([n, k, σ] ++ w).length ≤ W := by omega
  have hm0 : (WordRAM.initState ([n, k, σ] ++ w)).mem 0 = n :=
    WordRAM.initState_mem_of_lt (by omega)
  have hm1 : (WordRAM.initState ([n, k, σ] ++ w)).mem 1 = k :=
    WordRAM.initState_mem_of_lt (by omega)
  have hm2 : (WordRAM.initState ([n, k, σ] ++ w)).mem 2 = σ :=
    WordRAM.initState_mem_of_lt (by omega)
  have hmw : ∀ (i : ℕ) (hi : i < n),
      (WordRAM.initState ([n, k, σ] ++ w)).mem (3 + i) =
        w[i]'(by rw [hw_len]; exact hi) := fun i hi ↦ by
    rw [WordRAM.initState_mem_of_lt (by omega)]
    simp [Nat.add_comm 3 i]
  let initIs : List WordRAM.Instr :=
    [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
     .loadConst 10 2, .loadInd 2 10, .mul 11 1 2, .loadConst 3 4, .add 3 3 0]
  let thenIs : List WordRAM.Instr :=
    [.loadConst 10 3, .add 10 10 0, .loadConst 11 1, .storeInd 10 11]
  let seenBase := 4 + n + (k + 1) * (n + 1) * (σ + 1)
  let setupStmt : Stmt := .block [.mul 16 8 7, .add 16 16 3, .loadConst 27 3]
  let storeStmt : Stmt := .block [.add 10 27 0, .storeInd 10 28]
  let elseStmt : Stmt :=
    .seq countSuffixesTableStmt (.seq setupStmt (.seq rankingFromTableStmt storeStmt))
  let bodyStmt : Stmt := .seq (.block initIs) (.ifLt 0 11 (.block thenIs) elseStmt)
  have hP_eq : rankingProgram = bodyStmt.toProgram 32 := rfl
  have hSize_lt : bodyStmt.size < W := by
    have hsz : bodyStmt.size = 151 := by
      simp [bodyStmt, initIs, thenIs, elseStmt, setupStmt, storeStmt,
        countSuffixesTableStmt_size, rankingFromTableStmt_size]
    omega
  let st1 := execState initIs (WordRAM.initState ([n, k, σ] ++ w))
  have hinit : Executes W P (.block initIs) 9 (WordRAM.initState ([n, k, σ] ++ w)) st1 :=
    executes_block_of_guard initIs _ (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hm0, hm1, hm2, and_true]
      repeat' constructor <;> omega)
  have hs1_0 : st1.regs 0 = n := by simp [st1, initIs]
  have hs1_1 : st1.regs 1 = k := by simp [st1, initIs]
  have hs1_2 : st1.regs 2 = σ := by simp [st1, initIs]
  have hs1_3 : st1.regs 3 = 4 + n := by simp [st1, initIs]
  have hs1_11 : st1.regs 11 = k * σ := by simp [st1, initIs]
  have hs1_mem : st1.mem = (WordRAM.initState ([n, k, σ] ++ w)).mem := rfl
  clear_value st1
  have hclog_bd : 1 ≤ n → k * σ ≤ n →
      Nat.clog 2 (fullWordBound (4 + n) n k σ) ≤ 3 * n * Nat.clog 2 (σ + 1) + 9 :=
    fun hn hk ↦ clog_fullWordBound_le hn hσ hk (by omega)
  by_cases hlt : n < k * σ
  · let stT := execState thenIs { st1 with pc := st1.pc + elseStmt.size + 2 }
    have hthen :
        Executes W P (.block thenIs) 4 { st1 with pc := st1.pc + elseStmt.size + 2 } stT :=
      executes_block_of_guard thenIs _ (by
        dsimp only [thenIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hs1_0, and_true]
        repeat' constructor <;> omega)
    have hstT_mem : stT.mem (3 + n) = 1 := by simp [stT, thenIs, hs1_0]
    clear_value stT
    have hif := executes_ifLt_true (W := W) (P := P) (r1 := 0) (r2 := 11)
      (sThen := .block thenIs) (sElse := elseStmt) (by omega) (by omega)
      (by rw [hs1_0, hs1_11]; exact hlt) hthen
    have hsteps_bd : 9 + (4 + 1) ≤ 20 * (n + 1) * (k + 1) * (σ + 1) + n * (30 * σ + 19) + 32 := by
      omega
    have hout := toProgram_outputsWithin hin hlen_le hSize_lt
      ((executes_seq hinit hif).mono_steps (k₂ := 20 * (n + 1) * (k + 1) * (σ + 1) +
        n * (30 * σ + 19) + 32) hsteps_bd)
    rw [← hP_eq] at hout
    refine ⟨stT.mem, hout, ?_, hclog_bd⟩
    have hemp : universalWords n k σ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hul, huu⟩ := mem_universalWords_iff.mp hu
      have hge := huu.length_ge
      omega
    rw [hstT_mem, hemp, Finset.rankElem_def, Finset.filter_empty, Finset.card_empty]
  · obtain ⟨stTbl, htbl, hsTbl_pres, hsTbl_4, _, hsTbl_6, hsTbl_7, hsTbl_8, hmemTbl, hfrmTbl⟩ :=
      executes_countSuffixesTable (W := W) (P := P) (by decide) hσ (M := n) (K := k)
        (base := 4 + n) (by omega) hW_pow_big { st1 with pc := st1.pc + 1 }
        hs1_0 hs1_1 hs1_2 hs1_3
    have hsTbl_0 : stTbl.regs 0 = n := (hsTbl_pres 0 (by omega)).trans hs1_0
    have hsTbl_1 : stTbl.regs 1 = k := (hsTbl_pres 1 (by omega)).trans hs1_1
    have hsTbl_2 : stTbl.regs 2 = σ := (hsTbl_pres 2 (by omega)).trans hs1_2
    have hsTbl_3 : stTbl.regs 3 = 4 + n := (hsTbl_pres 3 (by omega)).trans hs1_3
    have hmul_eq : (k + 1) * ((n + 1) * (σ + 1)) = (k + 1) * (n + 1) * (σ + 1) := by ring
    have hmul_ltW : (k + 1) * ((n + 1) * (σ + 1)) < W := by omega
    have hseen_ltW : (k + 1) * ((n + 1) * (σ + 1)) + (4 + n) < W := by omega
    let setupIs : List WordRAM.Instr := [.mul 16 8 7, .add 16 16 3, .loadConst 27 3]
    let stS := execState setupIs stTbl
    have hsetup : Executes W P (.block setupIs) 3 stTbl stS :=
      executes_block_of_guard setupIs stTbl (by
        dsimp only [setupIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hsTbl_8, hsTbl_7, hsTbl_3, and_true]
        repeat' constructor <;> omega)
    have hsS_r : ∀ r, r ≠ 16 ∧ r ≠ 27 → stS.regs r = stTbl.regs r := fun r hr ↦ by
      simp [stS, setupIs, hr.1, hr.2]
    have hsS_16 : stS.regs 16 = seenBase := by
      simp [stS, setupIs, hsTbl_8, hsTbl_7, hsTbl_3, seenBase, hmul_eq]; omega
    have hsS_27 : stS.regs 27 = 3 := by simp [stS, setupIs]
    have hsS_mem : stS.mem = stTbl.mem := rfl
    clear_value stS
    have hmw_S : ∀ (i : ℕ) (hi : i < n), stS.mem (3 + i) = w[i]'(by rw [hw_len]; exact hi) := by
      intro i hi
      rw [hsS_mem, hfrmTbl (3 + i) (Or.inl (by omega)), hs1_mem]
      exact hmw i hi
    have hseen0_S : ∀ b ∈ sigmaAlphabet σ, stS.mem (seenBase + b) = 0 := by
      intro b hb
      obtain ⟨hb1, _⟩ := mem_sigmaAlphabet_iff.mp hb
      rw [hsS_mem, hfrmTbl (seenBase + b) (Or.inr (by simp [seenBase])), hs1_mem]
      exact WordRAM.initState_mem_of_le (by omega)
    have htbl_S : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
        stS.mem (tableAddr σ n (4 + n) c m q) = countSuffixesDP σ q m c := by
      intro c hc m hm q hq; rw [hsS_mem]; exact hmemTbl c hc m hm q hq
    obtain ⟨stR, hrank_exec, hsR_pres, hsR_28, _⟩ :=
      rankingFromTable_executes (W := W) (P := P) (by decide) hσ hw_len hw
        (seenBase := seenBase) (tblBase := 4 + n) (wordBase := 3)
        (by simp [seenBase]; omega) (by omega) (by omega) hW_pow
        (Or.inl (by simp [seenBase]; omega)) (Or.inl (by simp [seenBase]))
        stS
        ((hsS_r 0 (by decide)).trans hsTbl_0) ((hsS_r 1 (by decide)).trans hsTbl_1)
        ((hsS_r 2 (by decide)).trans hsTbl_2) ((hsS_r 3 (by decide)).trans hsTbl_3)
        ((hsS_r 4 (by decide)).trans hsTbl_4) ((hsS_r 6 (by decide)).trans hsTbl_6)
        ((hsS_r 7 (by decide)).trans hsTbl_7) hsS_16 hsS_27 hmw_S htbl_S hseen0_S
    have hsR_0 : stR.regs 0 = n :=
      (hsR_pres 0 (by omega)).trans ((hsS_r 0 (by decide)).trans hsTbl_0)
    have hsR_27 : stR.regs 27 = 3 := (hsR_pres 27 (by omega)).trans hsS_27
    have hrank_ltW : stR.regs 28 < W := by
      rw [hsR_28]
      exact lt_of_le_of_lt (rankElem_universalWords_le_pow hw_len hw) hW_pow
    let storeIs : List WordRAM.Instr := [.add 10 27 0, .storeInd 10 28]
    let stEnd := execState storeIs stR
    have hstore : Executes W P (.block storeIs) 2 stR stEnd :=
      executes_block_of_guard storeIs stR (by
        dsimp only [storeIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hsR_27, hsR_0, and_true]
        repeat' constructor <;> omega)
    have hstEnd_mem : stEnd.mem (3 + n) = (universalWords n k σ).rankElem w := by
      simp [stEnd, storeIs, hsR_27, hsR_0, hsR_28]
    clear_value stEnd
    have hif := executes_ifLt_false (W := W) (P := P) (r1 := 0) (r2 := 11)
      (sThen := .block thenIs) (sElse := elseStmt) (by omega) (by omega)
      (by rw [hs1_0, hs1_11]; exact Nat.le_of_not_lt hlt)
      (executes_seq htbl (executes_seq hsetup (executes_seq hrank_exec hstore)))
    have hsteps_bd : 9 + (20 * (n + 1) * (k + 1) * (σ + 1) +
        (3 + ((n * (30 * σ + 19) + 6) + 2)) + 2) ≤
        20 * (n + 1) * (k + 1) * (σ + 1) + n * (30 * σ + 19) + 32 := by
      omega
    have hout := toProgram_outputsWithin hin hlen_le hSize_lt
      ((executes_seq hinit hif).mono_steps (k₂ := 20 * (n + 1) * (k + 1) * (σ + 1) +
        n * (30 * σ + 19) + 32) hsteps_bd)
    rw [← hP_eq] at hout
    exact ⟨_, hout, by simpa using hstEnd_mem, hclog_bd⟩

end Papers.arxiv_2304_04583
