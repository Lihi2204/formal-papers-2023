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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic Unranking and Enumeration of $k$-Subsequence Universal Words

Formalization of Section 5 (`\label{sec:unranking}`, lines 433–472) of Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`), on top of
`Papers.«arxiv-2304.04583».Lookup`, verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.04583».filter_lt_append_singleton_universalWords`,
  `Papers.«arxiv-2304.04583».prefix_cumCount_eq_card_filter_lt`,
  `Papers.«arxiv-2304.04583».prefix_cumCount_le_card`,
  `Papers.«arxiv-2304.04583».prefix_cumCount_lt_rankElem`,
  `Papers.«arxiv-2304.04583».rankElem_interval_at_getElem`:
  prefix-rank interval decomposition and cumulative prefix-count monotonicity in
  $\mathcal{U}(n, k, \sigma)$.
- `Papers.«arxiv-2304.04583».clearSeenStmt`,
  `Papers.«arxiv-2304.04583».clearSeen_executes`,
  `Papers.«arxiv-2304.04583».unrankingFromTableStmt`,
  `Papers.«arxiv-2304.04583».unrankingFromTable_executes`:
  reusable $O(n\sigma)$ Word-RAM unranking kernel reading a precomputed DP table.
- `Papers.«arxiv-2304.04583».unrankingProgram`,
  `Papers.«arxiv-2304.04583».unranking_wordRAM`:
  standalone $O(nk\sigma + n\sigma)$-step Word-RAM unranking program (`\label{thm:unranking}`)
  with $O(n \log \sigma)$ word bit-width (`fullWordBound`).
- `Papers.«arxiv-2304.04583».whileLt_trace`,
  `Papers.«arxiv-2304.04583».enumerationProgram`,
  `Papers.«arxiv-2304.04583».enumeration_wordRAM`:
  reusable loop-trace lemma and Word-RAM enumeration program outputting all words of
  $\mathcal{U}(n, k, \sigma)$ in lexicographic order with explicit $O(n\sigma)$ delay after
  $O(nk\sigma)$ preprocessing (Section 5 Corollary, lines 465–472).

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 5 (`\label{sec:unranking}`, lines 433–463, `\label{thm:unranking}`):
    `filter_lt_append_singleton_universalWords`, `unrankingFromTableStmt`, `unrankingProgram`,
    `unranking_wordRAM`.
  - Section 5 Corollary (lines 465–472):
    `whileLt_trace`, `enumerationProgram`, `enumeration_wordRAM`.
-/

public section

namespace Papers.arxiv_2304_04583

open PaperLib.Computability

/-! ### 1. Prefix-Rank Interval Decomposition in $\mathcal{U}(n, k, \sigma)$ -/

private lemma sum_Ico_succ_top_nat {f : ℕ → ℕ} {x : ℕ} (hx : 1 ≤ x) :
    ∑ y ∈ Finset.Ico 1 (x + 1), f y = (∑ y ∈ Finset.Ico 1 x, f y) + f x := by
  have hIco : Finset.Ico 1 (x + 1) = insert x (Finset.Ico 1 x) := by
    ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), Nat.add_comm (f x)]

private lemma lt_append_singleton_iff_of_universal {n k σ : ℕ} {p u : List ℕ}
    (hu : u ∈ universalWords n k σ) (hp : p.length < n) (x : ℕ) :
    u < p ++ [x] ↔ u < p ∨ ∃ y ∈ Finset.Ico 1 x, (p ++ [y]) <+: u := by
  classical
  obtain ⟨hu_len, hu_over, _⟩ := mem_universalWords_iff.mp hu
  have hnot_sp_px : ¬ List.StrictPrefix u (p ++ [x]) := fun hsp ↦ by
    have hlt := hsp.length_lt; simp only [List.length_append, List.length_singleton] at hlt; omega
  have hnot_sp_p : ¬ List.StrictPrefix u p := fun hsp ↦ by have := hsp.length_lt; omega
  rw [List.lt_iff_strictPrefix_or_exists, List.lt_iff_strictPrefix_or_exists]
  simp only [hnot_sp_px, hnot_sp_p, false_or]
  constructor
  · rintro ⟨m, hm, heq, hlt⟩
    have hm_le : m ≤ p.length := by
      simp only [List.length_append, List.length_singleton, hu_len] at hm; omega
    rcases lt_or_eq_of_le hm_le with hm_lt | rfl
    · refine Or.inl ⟨m, by omega, fun j hj ↦ ?_, by rwa [List.getElem_append_left hm_lt] at hlt⟩
      have h := heq j (by omega); rwa [List.getElem_append_left (by omega)] at h
    · refine Or.inr ⟨u[p.length]'(by omega), Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (mem_sigmaAlphabet_iff.mp (hu_over _ (List.getElem_mem (by omega)))).1
      · simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          using hlt
      · have htake : u.take p.length = p := List.ext_getElem (by simp [hu_len]; omega)
          fun j hj1 _ ↦ by
            have h := heq j (by simp at hj1; omega)
            rw [List.getElem_append_left (by omega)] at h; rw [List.getElem_take]; exact h
        rw [show p ++ [u[p.length]'(by omega)] = u.take (p.length + 1) by
          rw [List.take_succ_eq_append_getElem (by omega), htake]]
        exact List.take_prefix (p.length + 1) u
  · rintro (⟨m, hm, heq, hlt⟩ | ⟨y, hy, hpfx⟩)
    · refine ⟨m, by simp [hu_len]; omega,
        fun j hj ↦ by rw [List.getElem_append_left (by omega)]; exact heq j hj,
        by rw [List.getElem_append_left (by omega)]; exact hlt⟩
    · have hyx : y < x := (Finset.mem_Ico.mp hy).2
      refine ⟨p.length, by simp [hu_len]; omega, fun j hj ↦ ?_, ?_⟩
      · rw [List.getElem_append_left hj, ← hpfx.getElem (by simp; omega),
          List.getElem_append_left hj]
      · have h3 : u[p.length]'(by omega) = (p ++ [y])[p.length]'(by simp) :=
          (hpfx.getElem (by simp)).symm
        simpa [h3] using hyx

/-- Disjoint decomposition of `{u ∈ universalWords n k σ | u < p ++ [x]}` into words strictly
preceding `p` and words prefixed by `p ++ [y]` for `1 ≤ y < x` (Section 5, lines 457–462). -/
theorem filter_lt_append_singleton_universalWords (n k σ : ℕ) {p : List ℕ}
    (hp : p.length < n) (x : ℕ) :
    (universalWords n k σ).filter (· < p ++ [x]) =
      (universalWords n k σ).filter (· < p) ∪
        (Finset.Ico 1 x).biUnion fun y ↦ (universalWords n k σ).filter ((p ++ [y]) <+: ·) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨hu, hlt⟩
    rcases (lt_append_singleton_iff_of_universal hu hp x).mp hlt with h1 | ⟨y, hy, hpfx⟩
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨y, hy, hu, hpfx⟩
  · rintro (⟨hu, h1⟩ | ⟨y, hy, hu, hpfx⟩)
    · exact ⟨hu, (lt_append_singleton_iff_of_universal hu hp x).mpr (Or.inl h1)⟩
    · exact ⟨hu, (lt_append_singleton_iff_of_universal hu hp x).mpr (Or.inr ⟨y, hy, hpfx⟩)⟩

private lemma filter_lt_disjoint_biUnion_prefix (n k σ : ℕ) (p : List ℕ) (x : ℕ) :
    Disjoint ((universalWords n k σ).filter (· < p))
      ((Finset.Ico 1 x).biUnion fun y ↦ (universalWords n k σ).filter ((p ++ [y]) <+: ·)) := by
  classical
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_biUnion.mp hu2 with ⟨y, _, hyu⟩
  exact absurd (Finset.mem_filter.mp hu1).2 (not_lt_of_ge (List.le_of_isPrefix
    ((List.prefix_append p [y]).trans (Finset.mem_filter.mp hyu).2)))

private lemma filter_append_singleton_pairwiseDisjoint (n k σ : ℕ) (p : List ℕ) (x : ℕ) :
    (↑(Finset.Ico 1 x) : Set ℕ).PairwiseDisjoint
      (fun y ↦ (universalWords n k σ).filter ((p ++ [y]) <+: ·)) := by
  classical
  intro y₁ _ y₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu1 hu2
  have heq : (p ++ [y₁])[p.length]'(by simp) = (p ++ [y₂])[p.length]'(by simp) := by
    rw [(Finset.mem_filter.mp hu1).2.getElem (by simp),
      (Finset.mem_filter.mp hu2).2.getElem (by simp)]
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at heq
  exact hne heq

/-- Exact cumulative prefix-count identity: words strictly preceding `p ++ [x]` in
$\mathcal{U}(n, k, \sigma)$ count words strictly preceding `p` plus `∑_{1 ≤ y < x} prefixCount`. -/
theorem prefix_cumCount_eq_card_filter_lt (n k σ : ℕ) {p : List ℕ} (hp : p.length < n) (x : ℕ) :
    ((universalWords n k σ).filter (· < p)).card +
        ∑ y ∈ Finset.Ico 1 x, (universalWords n k σ).prefixCount (p ++ [y]) =
      ((universalWords n k σ).filter (· < p ++ [x])).card := by
  classical
  rw [filter_lt_append_singleton_universalWords n k σ hp x,
    Finset.card_union_of_disjoint (filter_lt_disjoint_biUnion_prefix n k σ p x),
    Finset.card_biUnion (filter_append_singleton_pairwiseDisjoint n k σ p x)]
  simp only [Finset.prefixCount_def]

/-- Every partial cumulative prefix sum is bounded by `|\mathcal{U}(n, k, \sigma)| ≤ \sigma^n`. -/
theorem prefix_cumCount_le_card (n k σ : ℕ) {p : List ℕ} (hp : p.length < n) (x : ℕ) :
    ((universalWords n k σ).filter (· < p)).card +
        ∑ y ∈ Finset.Ico 1 x, (universalWords n k σ).prefixCount (p ++ [y]) ≤
      (universalWords n k σ).card ∧
      (universalWords n k σ).card ≤ σ ^ n := by
  rw [prefix_cumCount_eq_card_filter_lt n k σ hp x]
  exact ⟨Finset.card_filter_le _ _, card_universalWords_le_pow n k σ⟩

/-- At `p = w.take pos` (`pos < n`), the cumulative count up to `w[pos]` equals
`((universalWords n k σ).filter (· < w.take (pos + 1))).card`. -/
theorem prefix_cumCount_at_getElem_eq {n k σ pos : ℕ} {w : List ℕ}
    (hw : w ∈ universalWords n k σ) (hpos : pos < n) :
    ((universalWords n k σ).filter (· < w.take pos)).card +
        ∑ y ∈ Finset.Ico 1 (w[pos]'(by rw [(mem_universalWords_iff.mp hw).1]; exact hpos)),
          (universalWords n k σ).prefixCount (w.take pos ++ [y]) =
      ((universalWords n k σ).filter (· < w.take (pos + 1))).card := by
  have hwlen : w.length = n := (mem_universalWords_iff.mp hw).1
  rw [prefix_cumCount_eq_card_filter_lt n k σ (by simp [hwlen]; omega),
    ← List.take_succ_eq_append_getElem (by omega)]

/-- For any `x < w[pos]`, the cumulative prefix count through `x` is strictly smaller than
`(universalWords n k σ).rankElem w`. -/
theorem prefix_cumCount_lt_rankElem {n k σ pos x : ℕ} {w : List ℕ}
    (hw : w ∈ universalWords n k σ) (hpos : pos < n)
    (hx : x < w[pos]'(by rw [(mem_universalWords_iff.mp hw).1]; exact hpos)) :
    ((universalWords n k σ).filter (· < w.take pos)).card +
        ∑ y ∈ Finset.Ico 1 (x + 1), (universalWords n k σ).prefixCount (w.take pos ++ [y]) <
      (universalWords n k σ).rankElem w := by
  have hwlen : w.length = n := (mem_universalWords_iff.mp hw).1
  have hsum_le : ∑ y ∈ Finset.Ico 1 (x + 1),
        (universalWords n k σ).prefixCount (w.take pos ++ [y]) ≤
      ∑ y ∈ Finset.Ico 1 (w[pos]'(by rw [hwlen]; exact hpos)),
        (universalWords n k σ).prefixCount (w.take pos ++ [y]) :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hx))
  have hcum_le := (Nat.add_le_add_left hsum_le _).trans_eq
    (prefix_cumCount_eq_card_filter_lt n k σ (by simp [hwlen]; omega : (w.take pos).length < n) _)
  rw [← List.take_succ_eq_append_getElem (by omega)] at hcum_le
  exact lt_of_le_of_lt hcum_le ((Finset.mem_filter_isPrefix_iff_rankElem (w.take (pos + 1)) hw).mp
    (List.take_prefix (pos + 1) w)).1

/-- At `x = w[pos]`, `(universalWords n k σ).rankElem w` lies in the half-open interval
`(cum(w[pos]), cum(w[pos] + 1)]`. -/
theorem rankElem_interval_at_getElem {n k σ pos : ℕ} {w : List ℕ}
    (hw : w ∈ universalWords n k σ) (hpos : pos < n) :
    ((universalWords n k σ).filter (· < w.take pos)).card +
        ∑ y ∈ Finset.Ico 1 (w[pos]'(by rw [(mem_universalWords_iff.mp hw).1]; exact hpos)),
          (universalWords n k σ).prefixCount (w.take pos ++ [y]) <
      (universalWords n k σ).rankElem w ∧
    (universalWords n k σ).rankElem w ≤
      ((universalWords n k σ).filter (· < w.take pos)).card +
        ∑ y ∈ Finset.Ico 1 (w[pos]'(by rw [(mem_universalWords_iff.mp hw).1]; exact hpos) + 1),
          (universalWords n k σ).prefixCount (w.take pos ++ [y]) := by
  have hw_mem := mem_universalWords_iff.mp hw
  have hwlen : w.length = n := hw_mem.1
  have hw1 : 1 ≤ w[pos]'(by rw [hwlen]; exact hpos) :=
    (mem_sigmaAlphabet_iff.mp (hw_mem.2.1 _ (List.getElem_mem (by rw [hwlen]; exact hpos)))).1
  have hmem := (Finset.mem_filter_isPrefix_iff_rankElem (w.take (pos + 1)) hw).mp
    (List.take_prefix (pos + 1) w)
  rw [← prefix_cumCount_at_getElem_eq hw hpos] at hmem
  rw [sum_Ico_succ_top_nat hw1, ← Nat.add_assoc, ← List.take_succ_eq_append_getElem (by omega)]
  exact hmem

/-! ### 2. `clearSeenStmt` and `unrankingFromTableStmt` -/

/-- Word-RAM subroutine clearing the active-arch timestamp array `mem[seenBase + 1 .. seenBase + σ]`
to `0` (`r16 = seenBase`, `r4 = 1`, `r6 = σ + 1`). Preserves `r0..7`, `r16..19`, `r27..32`, and
memory outside `[seenBase + 1, seenBase + σ]`. -/
def clearSeenStmt : Stmt :=
  .seq (.block [.loadConst 20 1, .loadConst 22 0])
    (.whileLt 20 6 (.block [.add 21 16 20, .storeInd 21 22, .add 20 20 4]))

/-- Compiled instruction count of `clearSeenStmt`. -/
@[simp] theorem clearSeenStmt_size : clearSeenStmt.size = 8 := by
  simp only [clearSeenStmt, Stmt.size_seq, Stmt.size_block, Stmt.size_whileLt,
    List.length_cons, List.length_nil]

/-- Correctness and `5 * σ + 4`-step bound for `clearSeenStmt`. -/
theorem clearSeen_executes {W : ℕ} {P : WordRAM.Program} (hR : 23 ≤ P.numRegs)
    {σ seenBase : ℕ} (hseenW : seenBase + σ < W) (hσW : σ + 1 < W)
    (st : WordRAM.State)
    (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1) (hr16 : st.regs 16 = seenBase) :
    ∃ st', Executes W P clearSeenStmt (5 * σ + 4) st st' ∧
      (∀ r, r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 → st'.regs r = st.regs r) ∧
      (∀ b ∈ sigmaAlphabet σ, st'.mem (seenBase + b) = 0) ∧
      (∀ addr, addr < seenBase + 1 ∨ seenBase + σ < addr → st'.mem addr = st.mem addr) := by
  let initIs : List WordRAM.Instr := [.loadConst 20 1, .loadConst 22 0]
  let st1 := execState initIs st
  have hinit : Executes W P (.block initIs) 2 st st1 :=
    executes_block_of_guard initIs st (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 20 ∧ r ≠ 22 → st1.regs r = st.regs r := fun r h ↦ by
    simp [st1, initIs, h.1, h.2]
  have hs1_20 : st1.regs 20 = 1 := by simp [st1, initIs]
  have hs1_22 : st1.regs 22 = 0 := by simp [st1, initIs]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ q, 1 ≤ q ∧ q ≤ σ + 1 ∧ (σ + 1) - q = v ∧ regs 20 = q ∧ regs 22 = 0 ∧
      (∀ r, r ≠ 20 ∧ r ≠ 21 ∧ r ≠ 22 → regs r = st.regs r) ∧
      (∀ b, 1 ≤ b → b < q → mem (seenBase + b) = 0) ∧
      (∀ addr, addr < seenBase + 1 ∨ seenBase + σ < addr → mem addr = st.mem addr)
  have hstep : ∀ v (s : WordRAM.State), Inv (v + 1) s.regs s.mem →
      s.regs 20 < s.regs 6 ∧
      ∃ s', Executes W P (.block [.add 21 16 20, .storeInd 21 22, .add 20 20 4]) 3
        { s with pc := s.pc + 2 } s' ∧ Inv v s'.regs s'.mem := by
    rintro v s ⟨q, hq1, hqσ, hv, sr20, sr22, spres, sclr, sfrm⟩
    have sr4 : s.regs 4 = 1 := (spres 4 (by omega)).trans hr4
    have sr6 : s.regs 6 = σ + 1 := (spres 6 (by omega)).trans hr6
    have sr16 : s.regs 16 = seenBase := (spres 16 (by omega)).trans hr16
    have hq_le : q ≤ σ := by omega
    let stepIs : List WordRAM.Instr := [.add 21 16 20, .storeInd 21 22, .add 20 20 4]
    let s' := execState stepIs { s with pc := s.pc + 2 }
    have hb : Executes W P (.block stepIs) 3 { s with pc := s.pc + 2 } s' :=
      executes_block_of_guard stepIs _ (by
        dsimp only [stepIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, sr16, sr20, sr22, sr4, and_true]
        repeat' constructor <;> omega)
    have hs'_mem : s'.mem = Function.update s.mem (seenBase + q) 0 := by
      simp [s', stepIs, sr16, sr20, sr22]
    refine ⟨by omega, s', hb, q + 1, by omega, by omega, by omega,
      by simp [s', stepIs, sr20, sr4], by simp [s', stepIs, sr22],
      fun r hr ↦ (by simp [s', stepIs, hr.1, hr.2.1] : s'.regs r = s.regs r).trans (spres r hr),
      fun b hb1 hbq ↦ ?_, fun addr haddr ↦ ?_⟩
    · rw [hs'_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hbq with hlt | rfl
      · rw [Function.update_of_ne (by omega)]; exact sclr b hb1 hlt
      · rw [Function.update_self]
    · rw [hs'_mem, Function.update_of_ne (by omega)]; exact sfrm addr haddr
  have hinv0 : Inv σ st1.regs st1.mem :=
    ⟨1, le_rfl, by omega, by omega, hs1_20, hs1_22,
      fun r hr ↦ hs1_r r ⟨hr.1, hr.2.2⟩, fun _ _ _ ↦ by omega, fun _ _ ↦ by rw [hs1_mem]⟩
  obtain ⟨st', hinv', hloop⟩ := executes_whileLt (W := W) (P := P) (r1 := 20) (r2 := 6)
    (by omega) (by omega) Inv (fun regs mem ⟨q, _, hqσ, hv, sr20, _, spres, _⟩ ↦ by
      have sr6 : regs 6 = σ + 1 := (spres 6 (by omega)).trans hr6; omega)
    hstep σ st1 hinv0
  rcases hinv' with ⟨q', _, _, hv', _, _, hpres', hclr', hfrm'⟩
  have hq'_eq : q' = σ + 1 := by omega
  subst hq'_eq
  refine ⟨st', (executes_seq hinit hloop).mono_steps (k₂ := 5 * σ + 4) (by omega), hpres',
    fun b hb ↦ hclr' b (mem_sigmaAlphabet_iff.mp hb).1
      (by have := (mem_sigmaAlphabet_iff.mp hb).2; omega),
    hfrm'⟩

/-- Word-RAM unranking kernel (`Section 5`) writing the `targetRank`-th word of
$\mathcal{U}(n, k, \sigma)$ to `mem[outBase .. outBase + n - 1]`. Expects `r0 = n`, `r1 = k`,
`r2 = σ`, `r3 = tblBase`, `r4 = 1`, `r6 = σ + 1`, `r7 = (n + 1) * (σ + 1)`, `r16 = seenBase`,
`r27 = outBase`, `r28 = targetRank`, and DP table at `mem[tableAddr σ n tblBase c m q]`. -/
def unrankingFromTableStmt : Stmt :=
  .seq (.block [.loadConst 17 0, .loadConst 18 0, .loadConst 19 0, .loadConst 29 0])
    (.seq clearSeenStmt
      (.whileLt 17 0
        (.seq (.block [.loadConst 20 1, .loadConst 30 0, .loadConst 31 0])
          (.seq
            (.whileLt 20 6
              (.seq
                (.ifLt 30 4
                  (.seq evalNextSuffixCountStmt
                    (.seq (.block [.add 25 29 21])
                      (.ifLt 25 28 (.block [.move 29 25])
                        (.block [.move 31 20, .loadConst 30 1]))))
                  (.block []))
                (.block [.add 20 20 4])))
            (.seq (.block [.move 20 31, .add 25 27 17, .storeInd 25 20])
              (.seq (archStepStmt 20)
                (.block [.add 17 17 4])))))))

/-- Compiled instruction count of `unrankingFromTableStmt`. -/
@[simp] theorem unrankingFromTableStmt_size : unrankingFromTableStmt.size = 82 := by
  simp only [unrankingFromTableStmt, clearSeenStmt_size, evalNextSuffixCountStmt_size,
    archStepStmt_size, Stmt.size_seq, Stmt.size_block, Stmt.size_whileLt, Stmt.size_ifLt,
    List.length_cons, List.length_nil]

private lemma unranking_innerLoop_executes {W : ℕ} {P : WordRAM.Program}
    (hR : 33 ≤ P.numRegs) {n k σ tblBase seenBase outBase targetRank pos : ℕ}
    (hσ : 1 ≤ σ) (hpos : pos < n)
    (hEndW : tblBase + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W)
    (hseenW : seenBase + σ < W) (hPowW : σ ^ n < W)
    (h1 : 1 ≤ targetRank) (hle : targetRank ≤ (universalWords n k σ).card)
    (st : WordRAM.State)
    (hr0 : st.regs 0 = n) (hr1 : st.regs 1 = k) (hr2 : st.regs 2 = σ) (hr3 : st.regs 3 = tblBase)
    (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1) (hr7 : st.regs 7 = (n + 1) * (σ + 1))
    (hr16 : st.regs 16 = seenBase) (hr17 : st.regs 17 = pos)
    (hr18 : st.regs 18 = (archScan σ ((universalWords n k σ).unrankElem targetRank h1 hle |>.take
      pos)).1)
    (hr19 : st.regs 19 = (archScan σ ((universalWords n k σ).unrankElem targetRank h1 hle |>.take
      pos)).2.card)
    (hr20 : st.regs 20 = 1) (_hr27 : st.regs 27 = outBase) (hr28 : st.regs 28 = targetRank)
    (hr29 : st.regs 29 = ((universalWords n k σ).filter
      (· < ((universalWords n k σ).unrankElem targetRank h1 hle).take pos)).card)
    (hr30 : st.regs 30 = 0) (_hr31 : st.regs 31 = 0)
    (h18W : st.regs 18 + 2 < W)
    (hseen : ∀ b ∈ sigmaAlphabet σ,
      st.mem (seenBase + b) = st.regs 18 + 1 ↔
        b ∈ (archScan σ (((universalWords n k σ).unrankElem targetRank h1 hle).take pos)).2)
    (hseen_le : ∀ b ∈ sigmaAlphabet σ, st.mem (seenBase + b) ≤ st.regs 18 + 1)
    (htbl : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
      st.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c) :
    ∃ st', Executes W P
        (.whileLt 20 6
          (.seq
            (.ifLt 30 4
              (.seq evalNextSuffixCountStmt
                (.seq (.block [.add 25 29 21])
                  (.ifLt 25 28 (.block [.move 29 25])
                    (.block [.move 31 20, .loadConst 30 1]))))
              (.block []))
            (.block [.add 20 20 4])))
        (35 * σ + 2) st st' ∧
      (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 19) ∨ r = 27 ∨ r = 28 ∨ r = 32) → st'.regs r = st.regs r) ∧
      st'.regs 31 =
        ((universalWords n k σ).unrankElem targetRank h1 hle)[pos]'(by
          rw [(mem_universalWords_iff.mp (Finset.unrankElem_mem _ targetRank h1 hle)).1]
          exact hpos) ∧
      st'.regs 29 =
        ((universalWords n k σ).filter
          (· < ((universalWords n k σ).unrankElem targetRank h1 hle).take (pos + 1))).card ∧
      st'.mem = st.mem := by
  let C := universalWords n k σ
  let w := C.unrankElem targetRank h1 hle
  have hw : w ∈ C := Finset.unrankElem_mem C targetRank h1 hle
  have hrank : C.rankElem w = targetRank := Finset.rankElem_unrankElem C targetRank h1 hle
  obtain ⟨hwlen, hw_over, _⟩ := mem_universalWords_iff.mp hw
  have hwpos_mem : w[pos]'(by rw [hwlen]; exact hpos) ∈ sigmaAlphabet σ :=
    hw_over _ (List.getElem_mem (by rw [hwlen]; exact hpos))
  obtain ⟨hwpos1, hwposσ⟩ := mem_sigmaAlphabet_iff.mp hwpos_mem
  let p := w.take pos
  have hp_len : p.length = pos := by simp [p, hwlen]; omega
  have hp_over : IsWordOver σ p := fun a ha ↦ hw_over a (List.mem_of_mem_take ha)
  have hσ1W : σ + 1 < W := by
    have : σ + 1 ≤ (k + 1) * (n + 1) * (σ + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    omega
  have htrW : targetRank < W := lt_of_le_of_lt (hle.trans (card_universalWords_le_pow n k σ)) hPowW
  let cum (x : ℕ) : ℕ :=
    (C.filter (· < p)).card + ∑ y ∈ Finset.Ico 1 x, C.prefixCount (p ++ [y])
  let innerThen : Stmt :=
    .seq evalNextSuffixCountStmt
      (.seq (.block [.add 25 29 21])
        (.ifLt 25 28 (.block [.move 29 25]) (.block [.move 31 20, .loadConst 30 1])))
  let innerIf : Stmt := .ifLt 30 4 innerThen (.block [])
  let Inv (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ x, 1 ≤ x ∧ x ≤ σ + 1 ∧ (σ + 1) - x = v ∧ regs 20 = x ∧
      (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 19) ∨ r = 27 ∨ r = 28 ∨ r = 32) → regs r = st.regs r) ∧
      mem = st.mem ∧
      (if x ≤ w[pos]'(by rw [hwlen]; exact hpos) then regs 30 = 0 ∧ regs 29 = cum x
       else regs 30 = 1 ∧ regs 31 = w[pos]'(by rw [hwlen]; exact hpos) ∧
         regs 29 = cum (w[pos]'(by rw [hwlen]; exact hpos)))
  have hstep : ∀ v (s : WordRAM.State), Inv (v + 1) s.regs s.mem →
      s.regs 20 < s.regs 6 ∧
      ∃ s', Executes W P (.seq innerIf (.block [.add 20 20 4])) 33 { s with pc := s.pc + 2 } s' ∧
        Inv v s'.regs s'.mem := by
    rintro v s ⟨x, hx1, hxσ, hv, sr20, spres, smem, hregime⟩
    have sr4 : s.regs 4 = 1 := (spres 4 (by omega)).trans hr4
    have sr6 : s.regs 6 = σ + 1 := (spres 6 (by omega)).trans hr6
    have sr18 : s.regs 18 = (archScan σ p).1 := (spres 18 (by omega)).trans hr18
    have sr28 : s.regs 28 = targetRank := (spres 28 (by omega)).trans hr28
    have hx_le : x ≤ σ := by omega
    have hx_mem : x ∈ sigmaAlphabet σ := mem_sigmaAlphabet_iff.mpr ⟨hx1, hx_le⟩
    have hxW : x < W := by omega
    have h18W' : s.regs 18 + 2 < W := by rw [sr18, ← hr18]; exact h18W
    have hseen' : ∀ b ∈ sigmaAlphabet σ, s.mem (seenBase + b) = s.regs 18 + 1 ↔
        b ∈ (archScan σ p).2 := fun b hb ↦ by rw [smem, sr18, ← hr18]; exact hseen b hb
    have hseen_le' : ∀ b ∈ sigmaAlphabet σ, s.mem (seenBase + b) ≤ s.regs 18 + 1 :=
      fun b hb ↦ by rw [smem, sr18, ← hr18]; exact hseen_le b hb
    have htbl' : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
        s.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c :=
      fun c hc m hm q hq ↦ by rw [smem]; exact htbl c hc m hm q hq
    refine ⟨by omega, ?_⟩
    let stStart := { s with pc := s.pc + 2 }
    obtain ⟨sIf, hIf, hsIf_keep, hsIf_mem, hsIf_reg⟩ : ∃ sIf,
        Executes W P innerIf 32 stStart sIf ∧
        (∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 20) ∨ r = 27 ∨ r = 28 ∨ r = 32) →
          sIf.regs r = s.regs r) ∧
        sIf.mem = s.mem ∧
        (if x + 1 ≤ w[pos]'(by rw [hwlen]; exact hpos) then
           sIf.regs 30 = 0 ∧ sIf.regs 29 = cum (x + 1)
         else sIf.regs 30 = 1 ∧ sIf.regs 31 = w[pos]'(by rw [hwlen]; exact hpos) ∧
           sIf.regs 29 = cum (w[pos]'(by rw [hwlen]; exact hpos))) := by
      by_cases hxle : x ≤ w[pos]'(by rw [hwlen]; exact hpos)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxle h)] at hregime
        rcases hregime with ⟨sr30, sr29⟩
        obtain ⟨sEv, hEv, hsEv_keep, hsEv_21, hsEv_mem⟩ :=
          executes_evalNextSuffixCount (W := W) (P := P) (by omega) hσ hpos hx_mem hp_over
            hseenW hEndW hPowW { stStart with pc := stStart.pc + (Stmt.block []).size + 2 }
            ((spres 0 (by omega)).trans hr0) ((spres 1 (by omega)).trans hr1)
            ((spres 2 (by omega)).trans hr2) ((spres 3 (by omega)).trans hr3)
            sr4 sr6 ((spres 7 (by omega)).trans hr7) ((spres 16 (by omega)).trans hr16)
            ((spres 17 (by omega)).trans hr17) sr18 ((spres 19 (by omega)).trans hr19) sr20
            h18W' hseen' hseen_le' htbl'
        have hpx_over : IsWordOver σ (p ++ [x]) :=
          isWordOver_append.mpr ⟨hp_over, by simpa using hx_mem⟩
        have hpx_len' : (p ++ [x]).length = pos + 1 := by simp [hp_len]
        have hpx_len : (p ++ [x]).length + (n - (pos + 1)) = n := by omega
        have hsEv_21_eq : sEv.regs 21 = C.prefixCount (p ++ [x]) := by
          have hpc := prefixCount_universalWords_eq (k := k) hσ (n - (pos + 1)) hpx_len hpx_over
          rw [hpx_len'] at hpc; rw [hsEv_21, ← hpc]
        have hcum_succ : cum x + C.prefixCount (p ++ [x]) = cum (x + 1) := by
          dsimp only [cum]; rw [sum_Ico_succ_top_nat hx1, Nat.add_assoc]
        have hcum_le_W : cum x + C.prefixCount (p ++ [x]) < W := by
          rw [hcum_succ]
          have hbd := prefix_cumCount_le_card n k σ (by omega : p.length < n) (x + 1)
          exact lt_of_le_of_lt (hbd.1.trans hbd.2) hPowW
        have hsEv_29 : sEv.regs 29 = cum x := (hsEv_keep 29 (by omega)).trans sr29
        have hsEv_28 : sEv.regs 28 = targetRank := (hsEv_keep 28 (by omega)).trans sr28
        have hsEv_20 : sEv.regs 20 = x := (hsEv_keep 20 (by omega)).trans sr20
        let sAdd := execState [.add 25 29 21] sEv
        have hAdd : Executes W P (.block [.add 25 29 21]) 1 sEv sAdd :=
          executes_block_of_guard _ _ (by
            simp only [execGuard_cons, execGuard_nil, stepGuard_def, hsEv_29, hsEv_21_eq, and_true]
            repeat' constructor <;> omega)
        have hsAdd_25 : sAdd.regs 25 = cum (x + 1) := by simp [sAdd, hsEv_29, hsEv_21_eq, hcum_succ]
        have hsAdd_r : ∀ r, r ≠ 25 → sAdd.regs r = sEv.regs r := fun r hr ↦ by simp [sAdd, hr]
        have hsAdd_mem : sAdd.mem = s.mem := hsEv_mem
        clear_value sAdd
        by_cases hxlt : x < w[pos]'(by rw [hwlen]; exact hpos)
        · have hcum_lt : cum (x + 1) < targetRank := by
            rw [← hrank]; exact prefix_cumCount_lt_rankElem hw hpos hxlt
          let sThen := execState [.move 29 25]
            { sAdd with pc := sAdd.pc + (Stmt.block [.move 31 20, .loadConst 30 1]).size + 2 }
          have hThen : Executes W P (.block [.move 29 25]) 1
              { sAdd with pc := sAdd.pc + (Stmt.block [.move 31 20, .loadConst 30 1]).size + 2 }
              sThen := executes_block_of_guard _ _ (by
            simp only [execGuard_cons, execGuard_nil, stepGuard_def, hsAdd_25, and_true]
            repeat' constructor <;> omega)
          have hIf2 := (executes_ifLt_true (W := W) (P := P) (r1 := 25) (r2 := 28) (st := sAdd)
            (sThen := .block [.move 29 25]) (sElse := .block [.move 31 20, .loadConst 30 1])
            (by omega) (by omega)
            (by rw [hsAdd_25, hsAdd_r 28 (by decide), hsEv_28]; exact hcum_lt) hThen).mono_steps
            (k₂ := 4) (by omega)
          have hIf1 := (executes_ifLt_true (W := W) (P := P) (r1 := 30) (r2 := 4) (st := stStart)
            (sThen := innerThen) (sElse := .block []) (by omega) (by omega)
            (by dsimp only [stStart]; rw [sr30, sr4]; exact Nat.zero_lt_one)
            (executes_seq hEv (executes_seq hAdd hIf2))).mono_steps (k₂ := 32) (by omega)
          refine ⟨sThen, hIf1, fun r hr ↦ ?_, hsAdd_mem, ?_⟩
          · dsimp only [sThen]; simp only [execState_cons, execState_nil, stepState_def,
              Function.update_of_ne (by omega : r ≠ 29)]
            exact (hsAdd_r r (by omega)).trans (hsEv_keep r (by omega))
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_of_lt hxlt) h)]
            have hr30' : sThen.regs 30 = 0 := by
              rw [show sThen.regs 30 = sAdd.regs 30 by simp [sThen],
                hsAdd_r 30 (by decide), hsEv_keep 30 (by omega), sr30]
            exact ⟨hr30', by simp [sThen, hsAdd_25]⟩
        · have hx_eq : x = w[pos]'(by rw [hwlen]; exact hpos) := by omega
          have hle_cum : targetRank ≤ cum (x + 1) := by
            rw [← hrank, hx_eq]; exact (rankElem_interval_at_getElem hw hpos).2
          let else2 : List WordRAM.Instr := [.move 31 20, .loadConst 30 1]
          let sElse := execState else2 { sAdd with pc := sAdd.pc + 1 }
          have hElse : Executes W P (.block else2) 2 { sAdd with pc := sAdd.pc + 1 } sElse :=
            executes_block_of_guard else2 _ (by
              dsimp only [else2]; simp only [execGuard_cons, execGuard_nil, stepGuard_def,
                stepState_def, hsAdd_r 20 (by decide), hsEv_20, and_true]
              repeat' constructor <;> omega)
          have hIf2 := executes_ifLt_false (W := W) (P := P) (r1 := 25) (r2 := 28) (st := sAdd)
            (sThen := .block [.move 29 25]) (sElse := .block else2) (by omega) (by omega)
            (by rw [hsAdd_25, hsAdd_r 28 (by decide), hsEv_28]; exact hle_cum) hElse
          have hIf1 := (executes_ifLt_true (W := W) (P := P) (r1 := 30) (r2 := 4) (st := stStart)
            (sThen := innerThen) (sElse := .block []) (by omega) (by omega)
            (by dsimp only [stStart]; rw [sr30, sr4]; exact Nat.zero_lt_one)
            (executes_seq hEv (executes_seq hAdd hIf2))).mono_steps (k₂ := 32) (by omega)
          refine ⟨_, hIf1, fun r hr ↦ ?_, hsAdd_mem, ?_⟩
          · dsimp only [sElse, else2]; simp only [execState_cons, execState_nil, stepState_def,
              Function.update_of_ne (by omega : r ≠ 30), Function.update_of_ne (by omega : r ≠ 31)]
            exact (hsAdd_r r (by omega)).trans (hsEv_keep r (by omega))
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
            have hr29' : sElse.regs 29 = cum (w[pos]'(by rw [hwlen]; exact hpos)) := by
              rw [show sElse.regs 29 = sAdd.regs 29 by simp [sElse, else2],
                hsAdd_r 29 (by decide), hsEv_29, hx_eq]
            exact ⟨by simp [sElse, else2],
              by simp [sElse, else2, hsAdd_r 20 (by decide), hsEv_20, hx_eq], hr29'⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxle)] at hregime
        rcases hregime with ⟨sr30, sr31, sr29⟩
        have hIf1 := (executes_ifLt_false (W := W) (P := P) (r1 := 30) (r2 := 4) (st := stStart)
          (sThen := innerThen) (sElse := .block []) (by omega) (by omega)
          (by dsimp only [stStart]; rw [sr30, sr4]) (executes_block_nil W P _)).mono_steps
          (k₂ := 32) (by omega)
        refine ⟨_, hIf1, fun r _ ↦ rfl, rfl, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        exact ⟨sr30, sr31, sr29⟩
    have hsIf_4 : sIf.regs 4 = 1 := (hsIf_keep 4 (by omega)).trans sr4
    have hsIf_20 : sIf.regs 20 = x := (hsIf_keep 20 (by omega)).trans sr20
    let sInc := execState [.add 20 20 4] sIf
    have hInc : Executes W P (.block [.add 20 20 4]) 1 sIf sInc :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, hsIf_20, hsIf_4, and_true]
        repeat' constructor <;> omega)
    have hsInc_r : ∀ r, r ≠ 20 → sInc.regs r = sIf.regs r := fun r hr ↦ by simp [sInc, hr]
    refine ⟨sInc, (executes_seq hIf hInc).mono_steps (k₂ := 33) (by omega),
      x + 1, by omega, by omega, by omega, by simp [sInc, hsIf_20, hsIf_4],
      fun r hr ↦ (hsInc_r r (by omega)).trans ((hsIf_keep r (by omega)).trans (spres r hr)),
      hsIf_mem.trans smem, ?_⟩
    by_cases hlt' : x + 1 ≤ w[pos]'(by rw [hwlen]; exact hpos)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt' h)] at hsIf_reg ⊢
      rw [hsInc_r 30 (by decide), hsInc_r 29 (by decide)]; exact hsIf_reg
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt')] at hsIf_reg ⊢
      rw [hsInc_r 30 (by decide), hsInc_r 31 (by decide), hsInc_r 29 (by decide)]; exact hsIf_reg
  have hinv0 : Inv σ st.regs st.mem := by
    refine ⟨1, le_rfl, by omega, by omega, hr20, fun _ _ ↦ rfl, rfl, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwpos1 h)]
    refine ⟨hr30, ?_⟩
    dsimp only [cum]; simpa [Finset.Ico_self] using hr29
  obtain ⟨st', hinvF, hrun⟩ := executes_whileLt (W := W) (P := P) (r1 := 20) (r2 := 6)
    (by omega) (by omega) Inv
    (fun regs mem ⟨x, _, hxσ, hv, sr20, spres, _⟩ ↦ by
      have sr6 : regs 6 = σ + 1 := (spres 6 (by omega)).trans hr6; omega)
    hstep σ st hinv0
  rcases hinvF with ⟨xF, _, _, hvF, _, hpresF, hmemF, hregF⟩
  have hxF_eq : xF = σ + 1 := by omega
  subst hxF_eq
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hregF
  refine ⟨st', hrun.mono_steps (k₂ := 35 * σ + 2) (by omega), hpresF, hregF.2.1, ?_, hmemF⟩
  rw [hregF.2.2]
  exact prefix_cumCount_at_getElem_eq hw hpos

/-- Correctness and `40 * (n + 1) * (σ + 1)`-step bound for `unrankingFromTableStmt`. -/
theorem unrankingFromTable_executes {W : ℕ} {P : WordRAM.Program} (hR : 33 ≤ P.numRegs)
    {n k σ tblBase seenBase outBase targetRank : ℕ} (hσ : 1 ≤ σ)
    (h1 : 1 ≤ targetRank) (hle : targetRank ≤ (universalWords n k σ).card)
    (hEndW : tblBase + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W)
    (hseenW : seenBase + σ < W) (houtW : outBase + n < W) (hPowW : σ ^ n < W)
    (hout_tbl : outBase + n ≤ tblBase ∨ tblBase + (k + 1) * (n + 1) * (σ + 1) ≤ outBase)
    (hout_seen : outBase + n ≤ seenBase + 1 ∨ seenBase + σ < outBase)
    (htbl_seen : tblBase + (k + 1) * (n + 1) * (σ + 1) ≤ seenBase + 1 ∨ seenBase + σ < tblBase)
    (st : WordRAM.State)
    (hr0 : st.regs 0 = n) (hr1 : st.regs 1 = k) (hr2 : st.regs 2 = σ) (hr3 : st.regs 3 = tblBase)
    (hr4 : st.regs 4 = 1) (hr6 : st.regs 6 = σ + 1) (hr7 : st.regs 7 = (n + 1) * (σ + 1))
    (hr16 : st.regs 16 = seenBase) (hr27 : st.regs 27 = outBase) (hr28 : st.regs 28 = targetRank)
    (htbl : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
      st.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c) :
    ∃ st', Executes W P unrankingFromTableStmt (40 * (n + 1) * (σ + 1)) st st' ∧
      (∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ r = 28 ∨ r = 32) → st'.regs r = st.regs r) ∧
      (∀ pos (hpos : pos < n),
        st'.mem (outBase + pos) =
          ((universalWords n k σ).unrankElem targetRank h1 hle)[pos]'(by
            rw [(mem_universalWords_iff.mp
              (Finset.unrankElem_mem _ targetRank h1 hle)).1]
            exact hpos)) ∧
      (∀ addr, (addr < outBase ∨ outBase + n ≤ addr) →
        (addr < seenBase + 1 ∨ seenBase + σ < addr) → st'.mem addr = st.mem addr) := by
  let C := universalWords n k σ
  let w := C.unrankElem targetRank h1 hle
  have hw : w ∈ C := Finset.unrankElem_mem C targetRank h1 hle
  obtain ⟨hwlen, hw_over, _⟩ := mem_universalWords_iff.mp hw
  have hσ1W : σ + 1 < W := by
    have : σ + 1 ≤ (k + 1) * (n + 1) * (σ + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    omega
  have hn2W : n + 2 < W := by
    have : (n + 1) * 2 ≤ (k + 1) * (n + 1) * (σ + 1) := by
      calc (n + 1) * 2 ≤ (n + 1) * (σ + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (k + 1) * ((n + 1) * (σ + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        _ = (k + 1) * (n + 1) * (σ + 1) := by ring
    omega
  let initIs : List WordRAM.Instr :=
    [.loadConst 17 0, .loadConst 18 0, .loadConst 19 0, .loadConst 29 0]
  let st1 := execState initIs st
  have hinit : Executes W P (.block initIs) 4 st st1 :=
    executes_block_of_guard initIs st (by
      dsimp only [initIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def, and_true]
      repeat' constructor <;> omega)
  have hs1_r : ∀ r, r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 29 → st1.regs r = st.regs r := fun r h ↦ by
    simp [st1, initIs, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hs1_0s : st1.regs 17 = 0 ∧ st1.regs 18 = 0 ∧ st1.regs 19 = 0 ∧ st1.regs 29 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [st1, initIs]
  have hs1_mem : st1.mem = st.mem := rfl
  clear_value st1
  obtain ⟨st2, hclr, hs2_r, hs2_seen, hs2_frm⟩ :=
    clearSeen_executes (W := W) (P := P) (by omega) hseenW hσ1W st1
      ((hs1_r 4 (by decide)).trans hr4) ((hs1_r 6 (by decide)).trans hr6)
      ((hs1_r 16 (by decide)).trans hr16)
  have hs2_keep : ∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 19) ∨ 27 ≤ r) → st2.regs r = st1.regs r :=
    fun r hr ↦ hs2_r r (by omega)
  let outerBody : Stmt :=
    .seq (.block [.loadConst 20 1, .loadConst 30 0, .loadConst 31 0])
      (.seq (.whileLt 20 6 (.seq (.ifLt 30 4 (.seq evalNextSuffixCountStmt
        (.seq (.block [.add 25 29 21]) (.ifLt 25 28 (.block [.move 29 25])
          (.block [.move 31 20, .loadConst 30 1])))) (.block []))
        (.block [.add 20 20 4])))
        (.seq (.block [.move 20 31, .add 25 27 17, .storeInd 25 20])
          (.seq (archStepStmt 20) (.block [.add 17 17 4]))))
  let InvOut (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
    ∃ (pos : ℕ) (hpos : pos ≤ n), n - pos = v ∧
      regs 17 = pos ∧ regs 18 = (archScan σ (w.take pos)).1 ∧
      regs 19 = (archScan σ (w.take pos)).2.card ∧
      regs 29 = (C.filter (· < w.take pos)).card ∧
      (∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ r = 28 ∨ r = 32) → regs r = st.regs r) ∧
      (∀ b ∈ sigmaAlphabet σ,
        mem (seenBase + b) = regs 18 + 1 ↔ b ∈ (archScan σ (w.take pos)).2) ∧
      (∀ b ∈ sigmaAlphabet σ, mem (seenBase + b) ≤ regs 18 + 1) ∧
      (∀ (i : ℕ) (hi : i < pos),
        mem (outBase + i) = w[i]'(by rw [hwlen]; exact hi.trans_le hpos)) ∧
      (∀ addr, (addr < outBase ∨ outBase + n ≤ addr) →
        (addr < seenBase + 1 ∨ seenBase + σ < addr) → mem addr = st.mem addr)
  have hstep : ∀ v (s : WordRAM.State), InvOut (v + 1) s.regs s.mem →
      s.regs 17 < s.regs 0 ∧
      ∃ s', Executes W P outerBody (35 * σ + 20) { s with pc := s.pc + 2 } s' ∧
        InvOut v s'.regs s'.mem := by
    rintro v s ⟨pos, hpos_le, hv, sr17, sr18, sr19, sr29, spres, sseen, sseen_le, sout, sfrm⟩
    have sr2 : s.regs 2 = σ := (spres 2 (by omega)).trans hr2
    have sr4 : s.regs 4 = 1 := (spres 4 (by omega)).trans hr4
    have sr16 : s.regs 16 = seenBase := (spres 16 (by omega)).trans hr16
    have sr27 : s.regs 27 = outBase := (spres 27 (by omega)).trans hr27
    have hpos_lt : pos < n := by omega
    have h18_lt : (archScan σ (w.take pos)).1 ≤ pos :=
      (archScan_fst_le_length σ _).trans (by simp)
    have h18W : s.regs 18 + 2 < W := by rw [sr18]; omega
    have stbl : ∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
        s.mem (tableAddr σ n tblBase c m q) = countSuffixesDP σ q m c := fun c hc m hm q hq ↦ by
      have hlo : tblBase ≤ tableAddr σ n tblBase c m q := by rw [tableAddr_def]; omega
      have hhi : tableAddr σ n tblBase c m q < tblBase + (k + 1) * (n + 1) * (σ + 1) :=
        tableAddr_lt_end hc hm hq
      rw [sfrm _ (by omega) (by omega)]; exact htbl c hc m hm q hq
    refine ⟨by rw [(spres 0 (by omega)).trans hr0]; omega, ?_⟩
    let preIs : List WordRAM.Instr := [.loadConst 20 1, .loadConst 30 0, .loadConst 31 0]
    let s1 := execState preIs { s with pc := s.pc + 2 }
    have hpre : Executes W P (.block preIs) 3 { s with pc := s.pc + 2 } s1 :=
      executes_block_of_guard preIs _ (by
        dsimp only [preIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def, and_true]
        repeat' constructor <;> omega)
    have hs1_r' : ∀ r, r ≠ 20 ∧ r ≠ 30 ∧ r ≠ 31 → s1.regs r = s.regs r := fun r h ↦ by
      simp [s1, preIs, h.1, h.2.1, h.2.2]
    have hs1_p' : s1.regs 20 = 1 ∧ s1.regs 30 = 0 ∧ s1.regs 31 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [s1, preIs]
    have hs1_mem' : s1.mem = s.mem := rfl
    clear_value s1
    obtain ⟨s2, hinner, hs2_keep', hs2_31', hs2_29', hs2_mem'⟩ :=
      unranking_innerLoop_executes (W := W) (P := P) hR hσ hpos_lt hEndW hseenW hPowW h1 hle s1
        ((hs1_r' 0 (by decide)).trans ((spres 0 (by omega)).trans hr0))
        ((hs1_r' 1 (by decide)).trans ((spres 1 (by omega)).trans hr1))
        ((hs1_r' 2 (by decide)).trans sr2)
        ((hs1_r' 3 (by decide)).trans ((spres 3 (by omega)).trans hr3))
        ((hs1_r' 4 (by decide)).trans sr4)
        ((hs1_r' 6 (by decide)).trans ((spres 6 (by omega)).trans hr6))
        ((hs1_r' 7 (by decide)).trans ((spres 7 (by omega)).trans hr7))
        ((hs1_r' 16 (by decide)).trans sr16) ((hs1_r' 17 (by decide)).trans sr17)
        ((hs1_r' 18 (by decide)).trans sr18) ((hs1_r' 19 (by decide)).trans sr19)
        hs1_p'.1 ((hs1_r' 27 (by decide)).trans sr27)
        ((hs1_r' 28 (by decide)).trans ((spres 28 (by omega)).trans hr28))
        ((hs1_r' 29 (by decide)).trans sr29) hs1_p'.2.1 hs1_p'.2.2
        (by rw [hs1_r' 18 (by decide)]; exact h18W)
        (fun b hb ↦ by rw [hs1_mem', hs1_r' 18 (by decide)]; exact sseen b hb)
        (fun b hb ↦ by rw [hs1_mem', hs1_r' 18 (by decide)]; exact sseen_le b hb)
        (fun c hc m hm q hq ↦ by rw [hs1_mem']; exact stbl c hc m hm q hq)
    have hs2_keep : ∀ r, (r ≤ 7 ∨ (16 ≤ r ∧ r ≤ 19) ∨ r = 27 ∨ r = 28 ∨ r = 32) →
        s2.regs r = s.regs r := fun r hr ↦ (hs2_keep' r hr).trans (hs1_r' r (by omega))
    have hwpos_mem : w[pos]'(by rw [hwlen]; exact hpos_lt) ∈ sigmaAlphabet σ :=
      hw_over _ (List.getElem_mem (by rw [hwlen]; exact hpos_lt))
    obtain ⟨hwpos1, hwposσ⟩ := mem_sigmaAlphabet_iff.mp hwpos_mem
    have hs2_31 : s2.regs 31 = w[pos]'(by rw [hwlen]; exact hpos_lt) := hs2_31'
    have hs2_17 : s2.regs 17 = pos := (hs2_keep 17 (by omega)).trans sr17
    have hs2_18 : s2.regs 18 = (archScan σ (w.take pos)).1 := (hs2_keep 18 (by omega)).trans sr18
    have hs2_27 : s2.regs 27 = outBase := (hs2_keep 27 (by omega)).trans sr27
    have hs2_mem : s2.mem = s.mem := hs2_mem'.trans hs1_mem'
    let storeIs : List WordRAM.Instr := [.move 20 31, .add 25 27 17, .storeInd 25 20]
    let s3 := execState storeIs s2
    have hstore : Executes W P (.block storeIs) 3 s2 s3 :=
      executes_block_of_guard storeIs s2 (by
        dsimp only [storeIs]
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
          Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
          not_false_eq_true, hs2_31, hs2_27, hs2_17, and_true]
        repeat' constructor <;> omega)
    have hs3_r : ∀ r, r ≠ 20 ∧ r ≠ 25 → s3.regs r = s2.regs r := fun r hr ↦ by
      simp [s3, storeIs, hr.1, hr.2]
    have hs3_20 : s3.regs 20 = w[pos]'(by rw [hwlen]; exact hpos_lt) := by
      simp [s3, storeIs, hs2_31]
    have hs3_mem : s3.mem =
        Function.update s.mem (outBase + pos) (w[pos]'(by rw [hwlen]; exact hpos_lt)) := by
      rw [← hs2_mem]; simp [s3, storeIs, hs2_27, hs2_17, hs2_31]
    clear_value s3
    have htake_over : IsWordOver σ (w.take pos) :=
      fun a ha ↦ hw_over a (List.mem_of_mem_take ha)
    have htake_succ : w.take (pos + 1) = w.take pos ++ [w[pos]'(by rw [hwlen]; exact hpos_lt)] :=
      List.take_succ_eq_append_getElem (by omega)
    obtain ⟨s4, harch, hs4_r, hs4_18, hs4_19, hs4_seen, hs4_seen_le, hs4_frm⟩ :=
      executes_archStep (W := W) (P := P) (by omega) hσ (lastBase := seenBase) (valReg := 20)
        (by decide) (by decide) htake_over hseenW s3
        ((hs3_r 2 (by decide)).trans ((hs2_keep 2 (by omega)).trans sr2))
        ((hs3_r 4 (by decide)).trans ((hs2_keep 4 (by omega)).trans sr4))
        ((hs3_r 16 (by decide)).trans ((hs2_keep 16 (by omega)).trans sr16))
        ((hs3_r 18 (by decide)).trans hs2_18)
        ((hs3_r 19 (by decide)).trans ((hs2_keep 19 (by omega)).trans sr19))
        (by
          rw [hs3_r 18 (by decide), hs2_18]
          exact (by omega : (archScan σ (w.take pos)).1 + 2 < W))
        (by rw [hs3_20]; exact hwpos_mem)
        (fun b hb ↦ by
          obtain ⟨_, _⟩ := mem_sigmaAlphabet_iff.mp hb
          rw [hs3_mem, Function.update_of_ne (by omega), hs3_r 18 (by decide), hs2_18, ← sr18]
          exact sseen b hb)
        (fun b hb ↦ by
          obtain ⟨_, _⟩ := mem_sigmaAlphabet_iff.mp hb
          rw [hs3_mem, Function.update_of_ne (by omega), hs3_r 18 (by decide), hs2_18, ← sr18]
          exact sseen_le b hb)
    rw [hs3_20, ← htake_succ] at hs4_18 hs4_19 hs4_seen
    have hs4_keep : ∀ r, (r ≤ 7 ∨ r = 16 ∨ r = 17 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 32) →
        s4.regs r = s2.regs r := fun r hr ↦ (hs4_r r (by omega)).trans (hs3_r r (by omega))
    let s5 := execState [.add 17 17 4] s4
    have hs4_17 : s4.regs 17 = pos := (hs4_keep 17 (by omega)).trans hs2_17
    have hs4_4 : s4.regs 4 = 1 := (hs4_keep 4 (by omega)).trans ((hs2_keep 4 (by omega)).trans sr4)
    have hinc : Executes W P (.block [.add 17 17 4]) 1 s4 s5 :=
      executes_block_of_guard _ _ (by
        simp only [execGuard_cons, execGuard_nil, stepGuard_def, hs4_17, hs4_4, and_true]
        repeat' constructor <;> omega)
    have hs5_r : ∀ r, r ≠ 17 → s5.regs r = s4.regs r := fun r hr ↦ by simp [s5, hr]
    have hs5_mem : s5.mem = s4.mem := rfl
    refine ⟨s5, (executes_seq hpre (executes_seq hinner
      (executes_seq hstore (executes_seq harch hinc)))).mono_steps (k₂ := 35 * σ + 20) (by omega),
      pos + 1, by omega, by omega, by simp [s5, hs4_17, hs4_4],
      (hs5_r 18 (by decide)).trans hs4_18, (hs5_r 19 (by decide)).trans hs4_19,
      (hs5_r 29 (by decide)).trans ((hs4_keep 29 (by omega)).trans hs2_29'),
      fun r hr ↦ (hs5_r r (by omega)).trans ((hs4_keep r (by omega)).trans
        ((hs2_keep r (by omega)).trans (spres r hr))),
      fun b hb ↦ by rw [hs5_mem, hs5_r 18 (by decide)]; exact hs4_seen b hb,
      fun b hb ↦ by rw [hs5_mem, hs5_r 18 (by decide)]; exact hs4_seen_le b hb,
      fun i hi ↦ ?_, fun addr hout_a hseen_a ↦ ?_⟩
    · rw [hs5_mem, hs4_frm (outBase + i) (by omega), hs3_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [Function.update_of_ne (by omega)]; exact sout i hlt
      · rw [Function.update_self]
    · rw [hs5_mem, hs4_frm addr hseen_a, hs3_mem, Function.update_of_ne (by omega)]
      exact sfrm addr hout_a hseen_a
  have hnil_lt : (C.filter (· < [])).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [List.lt_iff_strictPrefix_or_exists]
    rintro (hsp | ⟨_, hk, _⟩)
    · exact absurd hsp.length_lt (by simp)
    · simp only [List.length_nil, Nat.min_zero] at hk; omega
  have hinv0 : InvOut n st2.regs st2.mem := by
    refine ⟨0, Nat.zero_le n, by omega, (hs2_keep 17 (by omega)).trans hs1_0s.1,
      by rw [hs2_keep 18 (by omega), hs1_0s.2.1, List.take_zero, archScan_nil],
      by rw [hs2_keep 19 (by omega), hs1_0s.2.2.1, List.take_zero, archScan_nil, Finset.card_empty],
      by rw [(hs2_r 29 (by decide)).trans hs1_0s.2.2.2, List.take_zero, hnil_lt],
      fun r hr ↦ (hs2_r r (by omega)).trans (hs1_r r (by omega)),
      fun b hb ↦ by
        rw [hs2_seen b hb, List.take_zero, archScan_nil, hs2_keep 18 (by omega), hs1_0s.2.1]; simp,
      fun b hb ↦ by rw [hs2_seen b hb]; omega, fun i hi ↦ by omega,
      fun addr _ hseen_a ↦ by rw [hs2_frm addr hseen_a, hs1_mem]⟩
  obtain ⟨stF, hinvF, hloop⟩ := executes_whileLt (W := W) (P := P) (r1 := 17) (r2 := 0)
    (by omega) (by omega) InvOut
    (fun regs mem ⟨pos, _, hv, sr17, _, _, _, spres, _⟩ ↦ by
      have sr0 : regs 0 = n := (spres 0 (by omega)).trans hr0; omega)
    hstep n st2 hinv0
  rcases hinvF with ⟨posF, _, hvF, _, _, _, _, hpresF, _, _, houtF, hfrmF⟩
  have hsteps_bd :
      4 + ((5 * σ + 4) + (n * (35 * σ + 20 + 2) + 2)) ≤ 40 * (n + 1) * (σ + 1) := by
    have h1 := Nat.mul_le_mul_left n (by omega : 35 * σ + 20 + 2 ≤ 40 * (σ + 1))
    have h2 : n * (40 * (σ + 1)) + 40 * (σ + 1) = 40 * (n + 1) * (σ + 1) := by ring
    omega
  exact ⟨stF, (executes_seq hinit (executes_seq hclr hloop)).mono_steps
    (k₂ := 40 * (n + 1) * (σ + 1)) hsteps_bd, hpresF, fun pos hpos ↦ houtF pos (by omega), hfrmF⟩

/-! ### 3. Standalone Word-RAM Unranking Program (`\label{thm:unranking}`) -/

private lemma fullWordBound_props {n k σ : ℕ} (hσ : 1 ≤ σ) :
    let W := fullWordBound (4 + n) n k σ
    4 + n + (k + 1) * (n + 1) * (σ + 1) + σ + 256 ≤ W ∧
    σ ^ (n + k * σ) < W ∧ σ ^ n < W ∧
    4 + n + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W ∧
    4 + n + (k + 1) * (n + 1) * (σ + 1) + σ < W ∧
    4 + n < W ∧ n < W ∧ k < W ∧ σ < W ∧ k * σ < W := by
  intro W
  have hW_left : 4 + n + (k + 1) * (n + 1) * (σ + 1) + σ + 256 ≤ W := by
    dsimp only [W]; rw [fullWordBound_def]; exact le_max_left _ _
  have hW_word : wordSizeBound (n + k * σ) σ ≤ W := by
    dsimp only [W]; rw [fullWordBound_def]; exact le_max_right _ _
  have hW_pow_nk : σ ^ (n + k * σ) < W := by
    have hpow : σ ^ (n + k * σ) < wordSizeBound (n + k * σ) σ := by
      rw [wordSizeBound_def]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_lt_of_le hpow hW_word
  have hW_pow : σ ^ n < W :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hσ (Nat.le_add_right n (k * σ))) hW_pow_nk
  have hknσ : k * σ ≤ (k + 1) * (n + 1) * (σ + 1) := by
    calc k * σ ≤ (k + 1) * (σ + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ σ)
      _ = (k + 1) * 1 * (σ + 1) := by ring
      _ ≤ (k + 1) * (n + 1) * (σ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hn1 : n + 1 ≤ (k + 1) * (n + 1) * (σ + 1) := by
    calc n + 1 ≤ (n + 1) * (σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (k + 1) * ((n + 1) * (σ + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      _ = (k + 1) * (n + 1) * (σ + 1) := by ring
  have hk1 : k + 1 ≤ (k + 1) * (n + 1) * (σ + 1) := by
    have h := Nat.le_mul_of_pos_right (k + 1) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos σ))
    rwa [← Nat.mul_assoc] at h
  exact ⟨hW_left, hW_pow_nk, hW_pow, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

private def unrankInitIs : List WordRAM.Instr :=
  [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
   .loadConst 10 2, .loadInd 2 10, .loadConst 10 3, .loadInd 28 10,
   .loadConst 27 4, .add 3 27 0]

private def unrankBodyStmt : Stmt :=
  .seq (.block unrankInitIs)
    (.seq countSuffixesTableStmt
      (.seq (.block [.mul 16 8 7, .add 16 16 3]) unrankingFromTableStmt))

/-- Standalone Word-RAM unranking program (`\label{thm:unranking}`) reading `[n, k, σ, targetRank]`
from `mem[0..3]` and writing the `targetRank`-th word of $\mathcal{U}(n, k, \sigma)$ to
`mem[4 .. 4 + n - 1]`. -/
def unrankingProgram : WordRAM.Program :=
  unrankBodyStmt.toProgram 33

/-- **Theorem (`\label{thm:unranking}`):** `unrankingProgram` computes the `targetRank`-th
$k$-subsequence universal word of length `n` over `{1, ..., σ}` at `mem[4 .. 4 + n - 1]` in
`20 * (n + 1) * (k + 1) * (σ + 1) + 40 * (n + 1) * (σ + 1) + 32` Word-RAM steps with word bound
`fullWordBound (4 + n) n k σ` of $O(n \log \sigma)$ bit-width (`1 ≤ n`). -/
theorem unranking_wordRAM (n k σ targetRank : ℕ) (hσ : 1 ≤ σ)
    (h1 : 1 ≤ targetRank) (hle : targetRank ≤ (universalWords n k σ).card) :
    ∃ outMem : ℕ → ℕ,
      unrankingProgram.OutputsWithin (fullWordBound (4 + n) n k σ) [n, k, σ, targetRank]
        (20 * (n + 1) * (k + 1) * (σ + 1) + 40 * (n + 1) * (σ + 1) + 32) outMem ∧
      (∀ pos (hpos : pos < n),
        outMem (4 + pos) =
          ((universalWords n k σ).unrankElem targetRank h1 hle)[pos]'(by
            rw [(mem_universalWords_iff.mp
              (Finset.unrankElem_mem _ targetRank h1 hle)).1]
            exact hpos)) ∧
      (1 ≤ n → Nat.clog 2 (fullWordBound (4 + n) n k σ) ≤ 3 * n * Nat.clog 2 (σ + 1) + 9) := by
  let P := unrankingProgram
  let W := fullWordBound (4 + n) n k σ
  have hR : P.numRegs = 33 := rfl
  have hw_mem :=
    mem_universalWords_iff.mp (Finset.unrankElem_mem (universalWords n k σ) targetRank h1 hle)
  have hkσ : k * σ ≤ n := by have := hw_mem.2.length_ge; rw [hw_mem.1] at this; exact this
  obtain ⟨hW_left, hW_pow_nk, hW_pow, hW_tbl, hseenW, houtW, hn_ltW, hk_ltW, hσ_ltW, _⟩ :=
    fullWordBound_props (n := n) (k := k) hσ
  have htrW : targetRank < W := lt_of_le_of_lt (hle.trans (card_universalWords_le_pow n k σ)) hW_pow
  have hin : ∀ x ∈ ([n, k, σ, targetRank] : List ℕ), x < W := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let st0 := WordRAM.initState [n, k, σ, targetRank]
  have hm0 : st0.mem 0 = n := WordRAM.initState_mem_of_lt (by simp)
  have hm1 : st0.mem 1 = k := WordRAM.initState_mem_of_lt (by simp)
  have hm2 : st0.mem 2 = σ := WordRAM.initState_mem_of_lt (by simp)
  have hm3 : st0.mem 3 = targetRank := WordRAM.initState_mem_of_lt (by simp)
  let st1 := execState unrankInitIs st0
  have hinit : Executes W P (.block unrankInitIs) 10 st0 st1 :=
    executes_block_of_guard unrankInitIs _ (by
      dsimp only [unrankInitIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hm0, hm1, hm2, hm3, and_true]
      repeat' constructor <;> omega)
  have hs1 : st1.regs 0 = n ∧ st1.regs 1 = k ∧ st1.regs 2 = σ ∧ st1.regs 3 = 4 + n ∧
      st1.regs 27 = 4 ∧ st1.regs 28 = targetRank := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [st1, unrankInitIs, hm0, hm1, hm2, hm3]
  clear_value st1
  obtain ⟨st2, htbl, hs2_r, hs2_4, _, hs2_6, hs2_7, hs2_8, hmem2, _⟩ :=
    executes_countSuffixesTable (W := W) (P := P) (by decide) hσ hW_tbl hW_pow_nk st1
      hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1
  have hs2_3 : st2.regs 3 = 4 + n := (hs2_r 3 (by omega)).trans hs1.2.2.2.1
  let seenIs : List WordRAM.Instr := [.mul 16 8 7, .add 16 16 3]
  let st3 := execState seenIs st2
  have hmul_ltW : (k + 1) * ((n + 1) * (σ + 1)) < W := by rw [← Nat.mul_assoc]; omega
  have hseen_eq : (k + 1) * ((n + 1) * (σ + 1)) + (4 + n) =
      4 + n + (k + 1) * (n + 1) * (σ + 1) := by ring
  have hseen : Executes W P (.block seenIs) 2 st2 st3 :=
    executes_block_of_guard seenIs st2 (by
      dsimp only [seenIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hs2_8, hs2_7, hs2_3, and_true]
      repeat' constructor <;> omega)
  have hs3_r : ∀ r, r ≠ 16 → st3.regs r = st2.regs r := fun r hr ↦ by simp [st3, seenIs, hr]
  have hs3_16 : st3.regs 16 = 4 + n + (k + 1) * (n + 1) * (σ + 1) := by
    simp [st3, seenIs, hs2_8, hs2_7, hs2_3, hseen_eq]
  have hs3_mem : st3.mem = st2.mem := rfl
  clear_value st3
  obtain ⟨st4, hunrank, _, hout4, _⟩ :=
    unrankingFromTable_executes (W := W) (P := P) (by decide) hσ h1 hle hW_tbl hseenW houtW hW_pow
      (Or.inl le_rfl) (Or.inl (by omega)) (Or.inl (by omega)) st3
      ((hs3_r 0 (by decide)).trans ((hs2_r 0 (by omega)).trans hs1.1))
      ((hs3_r 1 (by decide)).trans ((hs2_r 1 (by omega)).trans hs1.2.1))
      ((hs3_r 2 (by decide)).trans ((hs2_r 2 (by omega)).trans hs1.2.2.1))
      ((hs3_r 3 (by decide)).trans hs2_3) ((hs3_r 4 (by decide)).trans hs2_4)
      ((hs3_r 6 (by decide)).trans hs2_6) ((hs3_r 7 (by decide)).trans hs2_7) hs3_16
      ((hs3_r 27 (by decide)).trans ((hs2_r 27 (by omega)).trans hs1.2.2.2.2.1))
      ((hs3_r 28 (by decide)).trans ((hs2_r 28 (by omega)).trans hs1.2.2.2.2.2))
      (fun c hc m hm q hq ↦ by rw [hs3_mem]; exact hmem2 c hc m hm q hq)
  have hSize_lt : unrankBodyStmt.size < W := by
    have hsz : unrankBodyStmt.size = 161 := by
      simp [unrankBodyStmt, unrankInitIs, countSuffixesTableStmt_size, unrankingFromTableStmt_size]
    omega
  have hlen_le : ([n, k, σ, targetRank] : List ℕ).length ≤ W := by
    simp only [List.length_cons, List.length_nil]; omega
  refine ⟨st4.mem, toProgram_outputsWithin hin hlen_le hSize_lt
    ((executes_seq hinit (executes_seq htbl (executes_seq hseen hunrank))).mono_steps
      (k₂ := 20 * (n + 1) * (k + 1) * (σ + 1) + 40 * (n + 1) * (σ + 1) + 32) (by omega)),
    hout4, fun hn ↦ clog_fullWordBound_le hn hσ hkσ (by omega)⟩

/-! ### 4. Loop-Trace Combinator and Enumeration Algorithm (Section 5 Corollary) -/

private lemma step?_eq_match (W : ℕ) (P : WordRAM.Program) (st : WordRAM.State) :
    WordRAM.step? W P st =
      match P.code[st.pc]? with
      | none => none
      | some instr =>
        let R := P.numRegs; let r := st.regs
        let regOk (d v : ℕ) :=
          if d < R ∧ v < W then some { st with pc := st.pc + 1, regs := Function.update r d v }
          else none
        let jumpOk (tgt : ℕ) := if tgt < W then some { st with pc := tgt } else none
        match instr with
        | .loadConst d val => regOk d val
        | .move d src => if src < R then regOk d (r src) else none
        | .add d r1 r2 => if r1 < R ∧ r2 < R then regOk d (r r1 + r r2) else none
        | .sub d r1 r2 => if r1 < R ∧ r2 < R ∧ r r2 ≤ r r1 then regOk d (r r1 - r r2) else none
        | .mul d r1 r2 => if r1 < R ∧ r2 < R then regOk d (r r1 * r r2) else none
        | .div d r1 r2 => if r1 < R ∧ r2 < R ∧ 0 < r r2 then regOk d (r r1 / r r2) else none
        | .mod d r1 r2 => if r1 < R ∧ r2 < R ∧ 0 < r r2 then regOk d (r r1 % r r2) else none
        | .bitAnd d r1 r2 => if r1 < R ∧ r2 < R then regOk d (r r1 &&& r r2) else none
        | .bitOr d r1 r2 => if r1 < R ∧ r2 < R then regOk d (r r1 ||| r r2) else none
        | .bitXor d r1 r2 => if r1 < R ∧ r2 < R then regOk d (r r1 ^^^ r r2) else none
        | .shl d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 W) then regOk d (r r1 <<< r r2) else none
        | .shr d r1 r2 =>
          if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 W) then regOk d (r r1 >>> r r2) else none
        | .loadInd d a => if a < R ∧ r a < W then regOk d (st.mem (r a)) else none
        | .storeInd a v => if a < R ∧ v < R ∧ r a < W ∧ r v < W then
            some { st with pc := st.pc + 1, mem := Function.update st.mem (r a) (r v) } else none
        | .jump tgt => jumpOk tgt
        | .jumpIfZero c tgt =>
          if c < R then (if r c = 0 then jumpOk tgt else some { st with pc := st.pc + 1 }) else none
        | .jumpIfLt r1 r2 tgt =>
          if r1 < R ∧ r2 < R then
            (if r r1 < r r2 then jumpOk tgt else some { st with pc := st.pc + 1 }) else none
        | .halt => some st := rfl

private lemma runSteps_add (W : ℕ) (P : WordRAM.Program) (t₁ t₂ : ℕ)
    (st : WordRAM.State) :
    WordRAM.runSteps W P (t₁ + t₂) st =
      (WordRAM.runSteps W P t₁ st).bind (WordRAM.runSteps W P t₂) := by
  induction t₁ generalizing st with
  | zero => simp
  | succ t₁ ih =>
    by_cases hs : P.IsHalted st
    · simp [WordRAM.runSteps_of_isHalted hs]
    · rw [Nat.succ_add, WordRAM.runSteps_succ_of_not_isHalted hs,
        WordRAM.runSteps_succ_of_not_isHalted hs, Option.bind_assoc]
      congr 1; funext st₁; exact ih st₁

private lemma toProgram_code_eq (R : ℕ) (s : Stmt) :
    (s.toProgram R).code = s.compile 0 ++ [.halt] := rfl

private lemma compile_seq_eq (base : ℕ) (s₁ s₂ : Stmt) :
    (Stmt.seq s₁ s₂).compile base = s₁.compile base ++ s₂.compile (base + s₁.size) := rfl

private lemma compile_ifLt_eq (base r1 r2 : ℕ) (sThen sElse : Stmt) :
    (Stmt.ifLt r1 r2 sThen sElse).compile base =
      ([.jumpIfLt r1 r2 (base + sElse.size + 2)] ++ sElse.compile (base + 1)) ++
        ([.jump (base + sElse.size + 2 + sThen.size)] ++
          sThen.compile (base + sElse.size + 2)) := rfl

private lemma compile_whileLt_eq (base r1 r2 : ℕ) (body : Stmt) :
    (Stmt.whileLt r1 r2 body).compile base =
      ([.jumpIfLt r1 r2 (base + 2), .jump (base + 2 + body.size + 1)] ++
        body.compile (base + 2)) ++ [.jump base] := rfl

private lemma codeSlice_sub {P : WordRAM.Program} {base off : ℕ} {s s' : Stmt}
    (h : CodeSlice P base s) (hoff : off + s'.size ≤ s.size)
    (heq : ∀ i < s'.size, (s.compile base)[off + i]? = (s'.compile (base + off))[i]?) :
    CodeSlice P (base + off) s' := fun i hi ↦ by
  have h1 := h (off + i) (by omega); rwa [← Nat.add_assoc, heq i hi] at h1

private lemma codeSlice_toProgram (numRegs : ℕ) (s : Stmt) : CodeSlice (s.toProgram numRegs) 0 s :=
  fun i hi ↦ by
    rw [toProgram_code_eq, Nat.zero_add,
      List.getElem?_append_left (by rw [length_compile]; exact hi)]

private lemma whileLt_trace_step {W : ℕ} {P : WordRAM.Program} {r1 r2 : ℕ}
    {body : Stmt} {B N : ℕ} (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs)
    (Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hstep : ∀ j < N, ∀ st : WordRAM.State, Inv j st.regs st.mem →
      st.regs r1 < st.regs r2 ∧
      ∃ st', Executes W P body B { st with pc := st.pc + 2 } st' ∧
        Inv (j + 1) st'.regs st'.mem)
    {loopPC j : ℕ} (hj : j < N)
    (hsl : CodeSlice P loopPC (.whileLt r1 r2 body))
    (hW : loopPC + (Stmt.whileLt r1 r2 body).size < W)
    {st : WordRAM.State} (hpc : st.pc = loopPC) (hinv : Inv j st.regs st.mem) :
    ∃ (δ : ℕ) (stNext : WordRAM.State),
      δ ≤ B + 2 ∧ stNext.pc = loopPC ∧ Inv (j + 1) stNext.regs stNext.mem ∧
      WordRAM.runSteps W P δ st = some stNext := by
  subst hpc
  obtain ⟨hlt, stMid, hbody, hinv'⟩ := hstep j hj st hinv
  have hcode0 : P.code[st.pc]? = some (.jumpIfLt r1 r2 (st.pc + 2)) := by
    have h := hsl 0 (by simp only [Stmt.size_whileLt]; omega)
    rw [compile_whileLt_eq] at h; simpa using h
  have hnh0 : ¬ P.IsHalted st := by simp [WordRAM.Program.isHalted_iff, hcode0]
  have htgt2 : st.pc + 2 < W := by simp only [Stmt.size_whileLt] at hW; omega
  have hslBody : CodeSlice P (st.pc + 2) body :=
    codeSlice_sub hsl (off := 2) (by simp only [Stmt.size_whileLt]; omega) fun k hk ↦ by
      rw [compile_whileLt_eq, List.getElem?_append_left (by
        simp only [List.length_append, List.length_cons, List.length_nil, length_compile]; omega),
        List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]; rw [show 2 + k - (0 + 1 + 1) = k by omega]
  obtain ⟨tb, htb, hrb⟩ := hbody.2 hslBody (by simp only [Stmt.size_whileLt] at hW ⊢; omega)
  have hcodeBack : P.code[stMid.pc]? = some (.jump st.pc) := by
    have h1 := hsl (body.size + 2) (by simp only [Stmt.size_whileLt]; omega)
    have hpcb := hbody.1; dsimp at hpcb
    rw [show st.pc + (body.size + 2) = stMid.pc by omega, compile_whileLt_eq,
      List.getElem?_append_right (by simp only [List.length_append, List.length_cons,
        List.length_nil, length_compile]; omega)] at h1
    simp only [List.length_cons, List.length_append, length_compile, List.length_nil] at h1
    rw [show body.size + 2 - (0 + 1 + 1 + body.size) = 0 by omega] at h1; exact h1
  have hnhMid : ¬ P.IsHalted stMid := by simp [WordRAM.Program.isHalted_iff, hcodeBack]
  refine ⟨1 + tb + 1, { stMid with pc := st.pc }, by omega, rfl, hinv', ?_⟩
  rw [runSteps_add, runSteps_add, WordRAM.runSteps_succ_of_not_isHalted hnh0,
    show WordRAM.step? W P st = some { st with pc := st.pc + 2 } by
      rw [step?_eq_match, hcode0]; simp [hr1, hr2, hlt, htgt2]]
  simp only [WordRAM.runSteps_zero, Option.bind_some, hrb]
  rw [WordRAM.runSteps_succ_of_not_isHalted hnhMid,
    show WordRAM.step? W P stMid = some { stMid with pc := st.pc } by
      rw [step?_eq_match, hcodeBack]; simp [(by omega : st.pc < W)]]
  simp only [WordRAM.runSteps_zero, Option.bind_some]

/-- Reusable trace lemma for `Stmt.whileLt`: produces exact iteration boundary timestamps
`dt : ℕ → ℕ` and states `sts : ℕ → WordRAM.State` with per-iteration delay `≤ B + 2`. -/
theorem whileLt_trace {W : ℕ} {P : WordRAM.Program} {r1 r2 : ℕ}
    {body : Stmt} {B N : ℕ} (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs)
    (Inv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (hstep : ∀ j < N, ∀ st : WordRAM.State, Inv j st.regs st.mem →
      st.regs r1 < st.regs r2 ∧
      ∃ st', Executes W P body B { st with pc := st.pc + 2 } st' ∧
        Inv (j + 1) st'.regs st'.mem)
    (st₀ : WordRAM.State)
    (hsl : CodeSlice P st₀.pc (.whileLt r1 r2 body))
    (hW : st₀.pc + (Stmt.whileLt r1 r2 body).size < W)
    (hinv₀ : Inv 0 st₀.regs st₀.mem) :
    ∃ (dt : ℕ → ℕ) (sts : ℕ → WordRAM.State),
      dt 0 = 0 ∧ sts 0 = st₀ ∧
      (∀ j ≤ N, (sts j).pc = st₀.pc ∧ Inv j (sts j).regs (sts j).mem ∧
        WordRAM.runSteps W P (dt j) st₀ = some (sts j)) ∧
      (∀ j < N, dt j ≤ dt (j + 1) ∧ dt (j + 1) - dt j ≤ B + 2) := by
  classical
  let nextPair (j : ℕ) (cur : ℕ × WordRAM.State) : ℕ × WordRAM.State :=
    if h : j < N ∧ cur.2.pc = st₀.pc ∧ Inv j cur.2.regs cur.2.mem then
      let ex := whileLt_trace_step hr1 hr2 Inv hstep h.1 hsl hW h.2.1 h.2.2
      (cur.1 + Classical.choose ex, Classical.choose (Classical.choose_spec ex))
    else cur
  let seqPair : ℕ → ℕ × WordRAM.State := Nat.rec (0, st₀) nextPair
  have hmain : ∀ j ≤ N, (seqPair j).2.pc = st₀.pc ∧
      Inv j (seqPair j).2.regs (seqPair j).2.mem ∧
      WordRAM.runSteps W P (seqPair j).1 st₀ = some (seqPair j).2 := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, hinv₀, rfl⟩
    | succ j ih =>
      obtain ⟨hpc_j, hinv_j, hrun_j⟩ := ih (by omega)
      change (nextPair j (seqPair j)).2.pc = st₀.pc ∧
        Inv (j + 1) (nextPair j (seqPair j)).2.regs (nextPair j (seqPair j)).2.mem ∧
        WordRAM.runSteps W P (nextPair j (seqPair j)).1 st₀ =
          some (nextPair j (seqPair j)).2
      dsimp only [nextPair]; split_ifs with h'
      · set ex := whileLt_trace_step hr1 hr2 Inv hstep h'.1 hsl hW h'.2.1 h'.2.2
        obtain ⟨_, hpc', hinv', hrun'⟩ := Classical.choose_spec (Classical.choose_spec ex)
        exact ⟨hpc', hinv', by rw [runSteps_add, hrun_j, Option.bind_some]; exact hrun'⟩
      · exact absurd ⟨by omega, hpc_j, hinv_j⟩ h'
  refine ⟨fun j ↦ (seqPair j).1, fun j ↦ (seqPair j).2, rfl, rfl, hmain, fun j hj ↦ ?_⟩
  obtain ⟨hpc_j, hinv_j, _⟩ := hmain j hj.le
  change (seqPair j).1 ≤ (nextPair j (seqPair j)).1 ∧
    (nextPair j (seqPair j)).1 - (seqPair j).1 ≤ B + 2
  dsimp only [nextPair]; split_ifs with h'
  · set ex := whileLt_trace_step hr1 hr2 Inv hstep h'.1 hsl hW h'.2.1 h'.2.2
    obtain ⟨hδ, _⟩ := Classical.choose_spec (Classical.choose_spec ex)
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · exact absurd ⟨hj, hpc_j, hinv_j⟩ h'

private def enumInitIs : List WordRAM.Instr :=
  [.loadConst 10 0, .loadInd 0 10, .loadConst 10 1, .loadInd 1 10,
   .loadConst 10 2, .loadInd 2 10, .mul 11 1 2, .loadConst 27 4, .add 3 27 0]

private def enumThenIs : List WordRAM.Instr :=
  [.loadConst 10 3, .loadConst 11 0, .storeInd 10 11]

private def enumPrepPostIs : List WordRAM.Instr :=
  [.mul 11 1 2, .sub 10 0 11, .mul 12 1 7, .mul 13 10 6,
   .add 12 12 13, .add 12 3 12, .loadInd 32 12,
   .loadConst 10 3, .storeInd 10 32,
   .mul 16 8 7, .add 16 16 3, .loadConst 28 0]

private def enumPreStmt : Stmt := .seq countSuffixesTableStmt (.block enumPrepPostIs)
private def enumLoopBody : Stmt := .seq (.block [.add 28 28 4]) unrankingFromTableStmt
private def enumLoopStmt : Stmt := .whileLt 28 32 enumLoopBody
private def enumElseStmt : Stmt := .seq enumPreStmt enumLoopStmt
private def enumBodyStmt : Stmt :=
  .seq (.block enumInitIs) (.ifLt 0 11 (.block enumThenIs) enumElseStmt)

/-- Standalone Word-RAM enumeration program (Section 5 Corollary, lines 465–472) reading
`[n, k, σ]` from `mem[0..2]`, writing `|\mathcal{U}(n, k, \sigma)|` to `mem[3]`, and sequentially
outputting every word of $\mathcal{U}(n, k, \sigma)$ into `mem[4 .. 4 + n - 1]` with
$O(n\sigma)$ delay after $O(nk\sigma)$ preprocessing. -/
def enumerationProgram : WordRAM.Program :=
  enumBodyStmt.toProgram 33

private def enumInv (n k σ j : ℕ) (regs mem : ℕ → ℕ) : Prop :=
  j ≤ (universalWords n k σ).card ∧
  regs 0 = n ∧ regs 1 = k ∧ regs 2 = σ ∧ regs 3 = 4 + n ∧
  regs 4 = 1 ∧ regs 6 = σ + 1 ∧ regs 7 = (n + 1) * (σ + 1) ∧
  regs 16 = 4 + n + (k + 1) * (n + 1) * (σ + 1) ∧
  regs 27 = 4 ∧ regs 28 = j ∧ regs 32 = (universalWords n k σ).card ∧
  mem 3 = (universalWords n k σ).card ∧
  (∀ c ≤ k, ∀ m ≤ n, ∀ q ≤ σ,
    mem (tableAddr σ n (4 + n) c m q) = countSuffixesDP σ q m c) ∧
  (∀ (hj1 : 1 ≤ j) (hjle : j ≤ (universalWords n k σ).card) (pos : ℕ) (hpos : pos < n),
    mem (4 + pos) =
      ((universalWords n k σ).unrankElem j hj1 hjle)[pos]'(by
        rw [(mem_universalWords_iff.mp (Finset.unrankElem_mem _ j hj1 hjle)).1]; exact hpos))

private lemma enumPrep_executes {W : ℕ} {P : WordRAM.Program} (hR : 33 ≤ P.numRegs)
    {n k σ : ℕ} (hσ : 1 ≤ σ) (hkσ : k * σ ≤ n)
    (hW_tbl : 4 + n + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W)
    (hW_pow_nk : σ ^ (n + k * σ) < W) (hW_pow : σ ^ n < W) (hkσ_ltW : k * σ < W)
    (st : WordRAM.State)
    (hr0 : st.regs 0 = n) (hr1 : st.regs 1 = k) (hr2 : st.regs 2 = σ)
    (hr3 : st.regs 3 = 4 + n) (hr27 : st.regs 27 = 4) :
    ∃ stLoop0, Executes W P enumPreStmt (20 * (n + 1) * (k + 1) * (σ + 1) + 12) st stLoop0 ∧
      enumInv n k σ 0 stLoop0.regs stLoop0.mem := by
  let C := universalWords n k σ
  let seenBase := 4 + n + (k + 1) * (n + 1) * (σ + 1)
  have hcard_eq : C.card = countSuffixesDP σ 0 (n - k * σ) k := by
    rw [card_universalWords_eq hσ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hcard_ltW : C.card < W := lt_of_le_of_lt (card_universalWords_le_pow n k σ) hW_pow
  obtain ⟨stTbl, htbl, hsTbl_r, hsTbl_4, _, hsTbl_6, hsTbl_7, hsTbl_8, hmemTbl, _⟩ :=
    executes_countSuffixesTable (W := W) (P := P) (by omega) hσ hW_tbl hW_pow_nk
      st hr0 hr1 hr2 hr3
  have hsTbl_0 : stTbl.regs 0 = n := (hsTbl_r 0 (by omega)).trans hr0
  have hsTbl_1 : stTbl.regs 1 = k := (hsTbl_r 1 (by omega)).trans hr1
  have hsTbl_2 : stTbl.regs 2 = σ := (hsTbl_r 2 (by omega)).trans hr2
  have hsTbl_3 : stTbl.regs 3 = 4 + n := (hsTbl_r 3 (by omega)).trans hr3
  have hsTbl_27 : stTbl.regs 27 = 4 := (hsTbl_r 27 (by omega)).trans hr27
  have haddr_eq : 4 + n + (k * ((n + 1) * (σ + 1)) + (n - k * σ) * (σ + 1)) =
      tableAddr σ n (4 + n) k (n - k * σ) 0 := by rw [tableAddr_def, Nat.add_zero]; ring
  have haddr_lt_tbl : 4 + n + (k * ((n + 1) * (σ + 1)) + (n - k * σ) * (σ + 1)) < W := by
    have hlt : tableAddr σ n (4 + n) k (n - k * σ) 0 < seenBase :=
      tableAddr_lt_end le_rfl (Nat.sub_le n (k * σ)) (Nat.zero_le σ)
    rw [haddr_eq]; dsimp only [seenBase] at hlt; omega
  have haddr_val_raw :
      stTbl.mem (4 + n + (k * ((n + 1) * (σ + 1)) + (n - k * σ) * (σ + 1))) = C.card := by
    rw [haddr_eq, hmemTbl k le_rfl (n - k * σ) (Nat.sub_le n (k * σ)) 0 (Nat.zero_le σ), hcard_eq]
  have hseen_mul_ltW : (k + 1) * ((n + 1) * (σ + 1)) < W := by rw [← Nat.mul_assoc]; omega
  have hseen_eq : (k + 1) * ((n + 1) * (σ + 1)) + (4 + n) = seenBase := by
    dsimp only [seenBase]; ring
  let stLoop0 := execState enumPrepPostIs stTbl
  have hpost : Executes W P (.block enumPrepPostIs) 12 stTbl stLoop0 :=
    executes_block_of_guard enumPrepPostIs stTbl (by
      dsimp only [enumPrepPostIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hsTbl_0, hsTbl_1, hsTbl_2, hsTbl_3, hsTbl_6, hsTbl_7, hsTbl_8,
        haddr_val_raw, and_true]
      repeat' constructor <;> omega)
  have hsL_r : ∀ r, (r ≤ 8 ∨ r = 27) → stLoop0.regs r = stTbl.regs r := fun r hr ↦ by
    simp only [stLoop0, enumPrepPostIs, execState_cons, execState_nil, stepState_def,
      Function.update_of_ne (by omega : r ≠ 28), Function.update_of_ne (by omega : r ≠ 16),
      Function.update_of_ne (by omega : r ≠ 32), Function.update_of_ne (by omega : r ≠ 13),
      Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 10),
      Function.update_of_ne (by omega : r ≠ 11)]
  have hmem_eq : stLoop0.mem = Function.update stTbl.mem 3 C.card := by
    simp [stLoop0, enumPrepPostIs, hsTbl_1, hsTbl_2, hsTbl_7, hsTbl_0, hsTbl_6, hsTbl_3,
      haddr_val_raw, C]
  refine ⟨stLoop0, executes_seq htbl hpost, Nat.zero_le _,
    (hsL_r 0 (by omega)).trans hsTbl_0, (hsL_r 1 (by omega)).trans hsTbl_1,
    (hsL_r 2 (by omega)).trans hsTbl_2, (hsL_r 3 (by omega)).trans hsTbl_3,
    (hsL_r 4 (by omega)).trans hsTbl_4, (hsL_r 6 (by omega)).trans hsTbl_6,
    (hsL_r 7 (by omega)).trans hsTbl_7,
    by simp [stLoop0, enumPrepPostIs, hsTbl_8, hsTbl_7, hsTbl_3, hseen_eq, seenBase],
    (hsL_r 27 (by omega)).trans hsTbl_27, by simp [stLoop0, enumPrepPostIs],
    by simp [stLoop0, enumPrepPostIs, hsTbl_1, hsTbl_2, hsTbl_7, hsTbl_0, hsTbl_6, hsTbl_3,
      haddr_val_raw, C],
    by rw [hmem_eq, Function.update_self], fun c hc m hm q hq ↦ ?_, fun h0 _ ↦ by omega⟩
  have hlo : 4 + n ≤ tableAddr σ n (4 + n) c m q := by rw [tableAddr_def]; omega
  rw [hmem_eq, Function.update_of_ne (by omega)]; exact hmemTbl c hc m hm q hq

private lemma enumLoopBody_step_ok {W : ℕ} {P : WordRAM.Program} (hR : 33 ≤ P.numRegs)
    {n k σ : ℕ} (hσ : 1 ≤ σ)
    (hW_tbl : 4 + n + (k + 1) * (n + 1) * (σ + 1) + 4 ≤ W)
    (hseenW : 4 + n + (k + 1) * (n + 1) * (σ + 1) + σ < W)
    (houtW : 4 + n < W) (hW_pow : σ ^ n < W)
    {j : ℕ} (hj : j < (universalWords n k σ).card)
    (st : WordRAM.State) (hinv : enumInv n k σ j st.regs st.mem) :
    ∃ st', Executes W P enumLoopBody (40 * (n + 1) * (σ + 1) + 1) st st' ∧
      enumInv n k σ (j + 1) st'.regs st'.mem := by
  rcases hinv with ⟨_, hr0, hr1, hr2, hr3, hr4, hr6, hr7, hr16, hr27, hr28, hr32, hm3, stbl, _⟩
  have hj1W : j + 1 < W := lt_of_le_of_lt ((Nat.succ_le_of_lt hj).trans
    (card_universalWords_le_pow n k σ)) hW_pow
  let stInc := execState [.add 28 28 4] st
  have hinc : Executes W P (.block [.add 28 28 4]) 1 st stInc :=
    executes_block_of_guard _ _ (by
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, hr28, hr4, and_true]
      repeat' constructor <;> omega)
  have hinc_r : ∀ r, r ≠ 28 → stInc.regs r = st.regs r := fun r hr ↦ by simp [stInc, hr]
  have hinc_28 : stInc.regs 28 = j + 1 := by simp [stInc, hr28, hr4]
  have hinc_mem : stInc.mem = st.mem := rfl
  clear_value stInc
  obtain ⟨stU, hunrank, hsU_r, hsU_out, hsU_frm⟩ :=
    unrankingFromTable_executes (W := W) (P := P) hR hσ (Nat.succ_pos j) hj
      hW_tbl hseenW houtW hW_pow (Or.inl le_rfl) (Or.inl (by omega)) (Or.inl (by omega))
      stInc ((hinc_r 0 (by decide)).trans hr0) ((hinc_r 1 (by decide)).trans hr1)
      ((hinc_r 2 (by decide)).trans hr2) ((hinc_r 3 (by decide)).trans hr3)
      ((hinc_r 4 (by decide)).trans hr4) ((hinc_r 6 (by decide)).trans hr6)
      ((hinc_r 7 (by decide)).trans hr7) ((hinc_r 16 (by decide)).trans hr16)
      ((hinc_r 27 (by decide)).trans hr27) hinc_28
      (fun c hc m hm q hq ↦ by rw [hinc_mem]; exact stbl c hc m hm q hq)
  have hkeep (r) (hr : r ≤ 7 ∨ r = 16 ∨ r = 27 ∨ r = 32) : stU.regs r = st.regs r :=
    (hsU_r r (by omega)).trans (hinc_r r (by omega))
  refine ⟨stU, (executes_seq hinc hunrank).mono_steps (k₂ := 40 * (n + 1) * (σ + 1) + 1)
    (by omega), hj, (hkeep 0 (by decide)).trans hr0, (hkeep 1 (by decide)).trans hr1,
    (hkeep 2 (by decide)).trans hr2, (hkeep 3 (by decide)).trans hr3,
    (hkeep 4 (by decide)).trans hr4, (hkeep 6 (by decide)).trans hr6,
    (hkeep 7 (by decide)).trans hr7, (hkeep 16 (by decide)).trans hr16,
    (hkeep 27 (by decide)).trans hr27, (hsU_r 28 (by omega)).trans hinc_28,
    (hkeep 32 (by decide)).trans hr32,
    by rw [hsU_frm 3 (Or.inl (by omega)) (Or.inl (by omega)), hinc_mem, hm3],
    fun c hc m hm q hq ↦ by
      have hlo : 4 + n ≤ tableAddr σ n (4 + n) c m q := by rw [tableAddr_def]; omega
      have hhi : tableAddr σ n (4 + n) c m q < 4 + n + (k + 1) * (n + 1) * (σ + 1) :=
        tableAddr_lt_end hc hm hq
      rw [hsU_frm _ (Or.inr hlo) (Or.inl (by omega)), hinc_mem]; exact stbl c hc m hm q hq,
    fun _ _ pos hpos ↦ hsU_out pos hpos⟩

/-- **Corollary (Section 5, lines 465–472):** `enumerationProgram` halts within
`20 * (n + 1) * (k + 1) * (σ + 1) + |U| * (42 * (n + 1) * (σ + 1)) + 32` Word-RAM steps with
`mem[3] = |U|`, and when `k * σ ≤ n`, produces timestamps `t : ℕ → ℕ` with preprocessing
`t 0 ≤ 20 * (n + 1) * (k + 1) * (σ + 1) + 28`, inter-word delay `≤ 42 * (n + 1) * (σ + 1)`, and
`mem[4 .. 4 + n - 1]` matching the `(j + 1)`-th lexicographic word of $\mathcal{U}(n, k, \sigma)$
at step `t (j + 1)` (`j < |U|`). -/
theorem enumeration_wordRAM (n k σ : ℕ) (hσ : 1 ≤ σ) :
    (∃ finalMem : ℕ → ℕ,
      enumerationProgram.OutputsWithin (fullWordBound (4 + n) n k σ) [n, k, σ]
        (20 * (n + 1) * (k + 1) * (σ + 1) +
          (universalWords n k σ).card * (42 * (n + 1) * (σ + 1)) + 32) finalMem ∧
      finalMem 3 = (universalWords n k σ).card) ∧
    (k * σ ≤ n →
      ∃ t : ℕ → ℕ,
        t 0 ≤ 20 * (n + 1) * (k + 1) * (σ + 1) + 28 ∧
        (∀ j < (universalWords n k σ).card,
          t j ≤ t (j + 1) ∧ t (j + 1) - t j ≤ 42 * (n + 1) * (σ + 1)) ∧
        ∀ j (hj : j < (universalWords n k σ).card),
          ∃ st, WordRAM.runSteps (fullWordBound (4 + n) n k σ) enumerationProgram
              (t (j + 1)) (WordRAM.initState [n, k, σ]) = some st ∧
            st.mem 3 = (universalWords n k σ).card ∧
            ∀ pos (hpos : pos < n),
              st.mem (4 + pos) =
                ((universalWords n k σ).unrankElem (j + 1) (Nat.succ_pos j) hj)[pos]'(by
                  rw [(mem_universalWords_iff.mp
                    (Finset.unrankElem_mem _ (j + 1) (Nat.succ_pos j) hj)).1]
                  exact hpos)) := by
  let P := enumerationProgram
  let W := fullWordBound (4 + n) n k σ
  let C := universalWords n k σ
  have hR : P.numRegs = 33 := rfl
  obtain ⟨hW_left, hW_pow_nk, hW_pow, hW_tbl, hseenW, houtW, hn_ltW, hk_ltW, hσ_ltW, hkσ_ltW⟩ :=
    fullWordBound_props (n := n) (k := k) hσ
  have hin : ∀ x ∈ ([n, k, σ] : List ℕ), x < W := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  let stInit := WordRAM.initState [n, k, σ]
  have hm : stInit.mem 0 = n ∧ stInit.mem 1 = k ∧ stInit.mem 2 = σ := by
    refine ⟨?_, ?_, ?_⟩ <;> exact WordRAM.initState_mem_of_lt (by simp)
  have hsz_pre : enumPreStmt.size = 79 := by
    simp [enumPreStmt, enumPrepPostIs, countSuffixesTableStmt_size]
  have hSize_lt : enumBodyStmt.size < W := by
    have : enumBodyStmt.size = 179 := by
      simp [enumBodyStmt, enumInitIs, enumThenIs, enumElseStmt, hsz_pre, enumLoopStmt,
        enumLoopBody, unrankingFromTableStmt_size]
    omega
  have hlen_le : ([n, k, σ] : List ℕ).length ≤ W := by
    simp only [List.length_cons, List.length_nil]; omega
  let st1 := execState enumInitIs stInit
  have hinit : Executes W P (.block enumInitIs) 9 stInit st1 :=
    executes_block_of_guard enumInitIs stInit (by
      dsimp only [enumInitIs]
      simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
        Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, hm.1, hm.2.1, hm.2.2, and_true]
      repeat' constructor <;> omega)
  have hs1 : st1.regs 0 = n ∧ st1.regs 1 = k ∧ st1.regs 2 = σ ∧ st1.regs 3 = 4 + n ∧
      st1.regs 11 = k * σ ∧ st1.regs 27 = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [st1, enumInitIs, hm.1, hm.2.1, hm.2.2]
  have hs1_pc : st1.pc = 9 := hinit.1
  clear_value st1
  have hiter_le : 40 * (n + 1) * (σ + 1) + 1 + 2 ≤ 42 * (n + 1) * (σ + 1) := by
    have h1 : 2 ≤ (n + 1) * (σ + 1) :=
      (Nat.le_mul_of_pos_left (σ + 1) (Nat.succ_pos n)).trans' (by omega)
    nlinarith
  have hloopStep : ∀ j < C.card, ∀ st : WordRAM.State, enumInv n k σ j st.regs st.mem →
      st.regs 28 < st.regs 32 ∧
      ∃ st', Executes W P enumLoopBody (40 * (n + 1) * (σ + 1) + 1)
        { st with pc := st.pc + 2 } st' ∧ enumInv n k σ (j + 1) st'.regs st'.mem := by
    intro j hj st hinv
    refine ⟨by
        rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hr28, hr32, _⟩
        rw [hr28, hr32]; exact hj,
      enumLoopBody_step_ok (P := P) (by decide) hσ hW_tbl hseenW houtW hW_pow hj
        { st with pc := st.pc + 2 } hinv⟩
  have hprep_fn (hkσ : k * σ ≤ n) :=
    enumPrep_executes (P := P) (by decide) hσ hkσ hW_tbl hW_pow_nk hW_pow hkσ_ltW
      { st1 with pc := st1.pc + 1 } hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.2
  constructor
  · by_cases hlt : n < k * σ
    · let stT := execState enumThenIs { st1 with pc := st1.pc + enumElseStmt.size + 2 }
      have hthen : Executes W P (.block enumThenIs) 3
          { st1 with pc := st1.pc + enumElseStmt.size + 2 } stT :=
        executes_block_of_guard enumThenIs _ (by
          dsimp only [enumThenIs]
          simp only [execGuard_cons, execGuard_nil, stepGuard_def, stepState_def,
            Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff,
            not_false_eq_true, and_true]
          repeat' constructor <;> omega)
      have hstT_mem : stT.mem 3 = 0 := by simp [stT, enumThenIs]
      clear_value stT
      have hif := executes_ifLt_true (W := W) (P := P) (r1 := 0) (r2 := 11) (st := st1)
        (sThen := .block enumThenIs) (sElse := enumElseStmt) (by omega) (by omega)
        (by rw [hs1.1, hs1.2.2.2.2.1]; exact hlt) hthen
      refine ⟨stT.mem, toProgram_outputsWithin hin hlen_le hSize_lt
        ((executes_seq hinit hif).mono_steps
          (k₂ := 20 * (n + 1) * (k + 1) * (σ + 1) + C.card * (42 * (n + 1) * (σ + 1)) + 32)
          (by omega)), ?_⟩
      rw [show C.card = 0 by
        rw [card_universalWords_eq hσ, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]]
      exact hstT_mem
    · have hkσ : k * σ ≤ n := Nat.le_of_not_lt hlt
      obtain ⟨stLoop0, hpre, hinv_init⟩ := hprep_fn hkσ
      let InvRev (v : ℕ) (regs mem : ℕ → ℕ) : Prop :=
        v ≤ C.card ∧ enumInv n k σ (C.card - v) regs mem
      obtain ⟨stEnd, hinvEnd, hloop⟩ := executes_whileLt (W := W) (P := P) (r1 := 28) (r2 := 32)
        (by decide) (by decide) InvRev
        (fun regs mem ⟨_, hinv⟩ ↦ by
          rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hr28, hr32, _⟩
          rw [hr28, hr32]; dsimp only [C]; omega)
        (fun v s ⟨hv, hinv⟩ ↦ by
          obtain ⟨hlt', s', hrun', hinv'⟩ := hloopStep (C.card - (v + 1)) (by omega) s hinv
          rw [show C.card - (v + 1) + 1 = C.card - v by omega] at hinv'
          exact ⟨hlt', s', hrun', by omega, hinv'⟩)
        C.card stLoop0 ⟨le_rfl, by simpa using hinv_init⟩
      have hif := executes_ifLt_false (W := W) (P := P) (r1 := 0) (r2 := 11) (st := st1)
        (sThen := .block enumThenIs) (sElse := enumElseStmt) (by omega) (by omega)
        (by rw [hs1.1, hs1.2.2.2.2.1]; exact hkσ) (executes_seq hpre hloop)
      have hsteps_bd : 9 + ((20 * (n + 1) * (k + 1) * (σ + 1) + 12) +
          (C.card * (40 * (n + 1) * (σ + 1) + 1 + 2) + 2) + 2) ≤
          20 * (n + 1) * (k + 1) * (σ + 1) + C.card * (42 * (n + 1) * (σ + 1)) + 32 := by
        have hmul := Nat.mul_le_mul_left C.card hiter_le; omega
      refine ⟨_, toProgram_outputsWithin hin hlen_le hSize_lt
        ((executes_seq hinit hif).mono_steps
          (k₂ := 20 * (n + 1) * (k + 1) * (σ + 1) + C.card * (42 * (n + 1) * (σ + 1)) + 32)
          hsteps_bd), hinvEnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro hkσ
    obtain ⟨stLoop0, hpre, hinv_init⟩ := hprep_fn hkσ
    have hslBody : CodeSlice P 0 enumBodyStmt := codeSlice_toProgram 33 enumBodyStmt
    have hslInit : CodeSlice P 0 (.block enumInitIs) :=
      codeSlice_sub hslBody (off := 0) (by simp [enumBodyStmt]) fun i hi ↦ by
        dsimp only [enumBodyStmt]; rw [Nat.zero_add, compile_seq_eq,
          List.getElem?_append_left (by rw [length_compile]; exact hi)]
    have hslIf : CodeSlice P 9 (.ifLt 0 11 (.block enumThenIs) enumElseStmt) :=
      codeSlice_sub hslBody (off := 9) (by simp [enumBodyStmt, enumInitIs]) fun i hi ↦ by
        dsimp only [enumBodyStmt]; rw [compile_seq_eq,
          show (Stmt.block enumInitIs).size = 9 by simp [enumInitIs],
          List.getElem?_append_right (by rw [length_compile]; simp [enumInitIs]),
          length_compile, Nat.zero_add]; simp [enumInitIs]
    have hslElse : CodeSlice P 10 enumElseStmt :=
      codeSlice_sub hslIf (off := 1) (by simp only [Stmt.size_ifLt]; omega) fun i hi ↦ by
        rw [compile_ifLt_eq, Nat.add_comm 1 i, List.getElem?_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, length_compile]; omega),
          List.getElem?_append_right (by simp)]
        simp only [List.length_cons, List.length_nil]; rw [show i + 1 - (0 + 1) = i by omega]
    have hslPre : CodeSlice P 10 enumPreStmt :=
      codeSlice_sub hslElse (off := 0) (by simp [enumElseStmt]) fun i hi ↦ by
        rw [Nat.zero_add, Nat.add_zero, enumElseStmt, compile_seq_eq,
          List.getElem?_append_left (by rw [length_compile]; exact hi)]
    have hslLoop : CodeSlice P (10 + enumPreStmt.size) enumLoopStmt :=
      codeSlice_sub hslElse (off := enumPreStmt.size) (by simp [enumElseStmt]) fun i hi ↦ by
        rw [enumElseStmt, compile_seq_eq,
          List.getElem?_append_right (by rw [length_compile]; omega),
          length_compile, Nat.add_sub_cancel_left]
    obtain ⟨t1, ht1, hrun1⟩ := hinit.2 hslInit
      (by rw [WordRAM.initState_pc]; simp [enumInitIs]; omega)
    have hcodeIf : P.code[st1.pc]? = some (.jumpIfLt 0 11 (st1.pc + enumElseStmt.size + 2)) := by
      have h := hslIf 0 (by simp only [Stmt.size_ifLt]; omega)
      rw [compile_ifLt_eq] at h; simpa [hs1_pc] using h
    have hnh1 : ¬ P.IsHalted st1 := by simp [WordRAM.Program.isHalted_iff, hcodeIf]
    have hstep1 : WordRAM.runSteps W P 1 st1 = some { st1 with pc := st1.pc + 1 } := by
      rw [WordRAM.runSteps_succ_of_not_isHalted hnh1, step?_eq_match, hcodeIf]
      simp [hR, hs1.1, hs1.2.2.2.2.1, Nat.not_lt_of_ge hkσ]
    obtain ⟨t2, ht2, hrun2⟩ := hpre.2 (by simpa [hs1_pc] using hslPre)
      (by simp [hs1_pc, hsz_pre]; omega)
    have hpc_L : stLoop0.pc = 10 + enumPreStmt.size := by
      have h1 := hpre.1; dsimp only at h1; rw [hs1_pc] at h1; exact h1
    let t0 := t1 + 1 + t2
    have hrun_t0 : WordRAM.runSteps W P t0 stInit = some stLoop0 := by
      rw [runSteps_add, runSteps_add, hrun1, Option.bind_some, hstep1, Option.bind_some, hrun2]
    obtain ⟨dt, sts, hdt0, _, hmain, hdelay⟩ :=
      whileLt_trace (W := W) (P := P) (r1 := 28) (r2 := 32) (by decide) (by decide)
        (enumInv n k σ) hloopStep stLoop0 (by rw [hpc_L]; exact hslLoop)
        (by have : (Stmt.whileLt 28 32 enumLoopBody).size = 86 := by
              change enumLoopStmt.size = 86
              simp [enumLoopStmt, enumLoopBody, unrankingFromTableStmt_size]
            omega) hinv_init
    refine ⟨fun j ↦ t0 + dt j, by dsimp only [t0]; rw [hdt0]; omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨hle_dt, hsub_dt⟩ := hdelay j hj; dsimp only; exact ⟨by omega, by omega⟩
    · obtain ⟨_, hinv_j, hrun_j⟩ := hmain (j + 1) (Nat.succ_le_of_lt hj)
      exact ⟨sts (j + 1), by rw [runSteps_add, hrun_t0, Option.bind_some, hrun_j],
        hinv_j.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun pos hpos ↦ hinv_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.succ_pos j) hj pos hpos⟩

end Papers.arxiv_2304_04583
