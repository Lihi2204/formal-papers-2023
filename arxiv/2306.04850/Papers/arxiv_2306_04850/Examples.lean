module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarno N. Alanko, Elena Biagi, Simon J.
   Puglisi, "Longest Common Prefix Arrays for Succinct k-Spectra", arXiv:2306.04850,
   https://arxiv.org/abs/2306.04850. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04850.BasicAlgo
public import Papers.arxiv_2306_04850.SuperAlphabet
public import Papers.arxiv_2306_04850.LinearAlgo
public import Papers.arxiv_2306_04850.LinearEndpoints
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Running Example (Figure 1) and Non-Vacuity / Disproof Witnesses

This module instantiates the formalization on the exact DNA running example of Figure 1
(`fig:lcs-sbwt-example`, `main.tex:197-236`) over `Fin 4` (`0 = A, 1 = C, 2 = G, 3 = T`, `k = 4`,
`{AGGTAAA, ACAGGTAGGAAAGGAAAGT}`, `n = 18`), providing kernel-checked witnesses for:

* the exact $k$-spectrum, $k$-source set, extended $k$-spectrum, and colexicographic order;
* the exact LCS array `[0, 0, 1, 3, 2, 2, 1, 1, 1, 0, 0, 2, 2, 1, 3, 3, 0, 2]`;
* agreement of Algorithm 1 (`basicLCSAlgo`), the $c = 2$ super-alphabet algorithm
  (`superAlphabetLCSAlgo`), repaired Algorithm 2 (`linearLCSAlgo`), and the endpoint-only variant
  (`linearLCSEndpointsAlgo`);
* non-degenerate joint witnesses of `IsLInterval`, Lemma 1, and Lemma 2 (`[2, 3]_{AAA}` and its
  parent `[2, 5]_{AA}`);
* concrete witnesses of the two boundary/termination omissions in literal Algorithm 2 (unset
  index `1` on Figure 1, and `sbwtSize = 2` vs. `k = 100` outer rounds on `A^{100}`).

## Main results

* `fig1_sortedSpectrum`, `fig1_sbwtSize`, `fig1_lcsArray`: exact verification of Figure 1.
* `fig1_all_algos_agree`: all four formalized algorithms produce Figure 1's exact LCS array.
* `fig1_lemma1_lemma2_witness`: non-degenerate L-interval parent/child witness on Figure 1.
* `fig1_linearLCSLiteral_fails`: concrete disproof showing literal Algorithm 2 leaves `LCS[1]`
  unset on Figure 1.
* `replicate_counterexample_witness`: concrete disproof showing `sbwtSize = 2` while literal
  Algorithm 2 runs `100` outer rounds (and repaired Algorithm 2 runs in `≤ 15` steps).
-/

public section

namespace Papers.arxiv_2306_04850

section RunningExample

private abbrev dA : Fin 4 := 0
private abbrev dC : Fin 4 := 1
private abbrev dG : Fin 4 := 2
private abbrev dT : Fin 4 := 3

private abbrev bB : WithBot (Fin 4) := ⊥
private abbrev bA : WithBot (Fin 4) := (dA : WithBot (Fin 4))
private abbrev bC : WithBot (Fin 4) := (dC : WithBot (Fin 4))
private abbrev bG : WithBot (Fin 4) := (dG : WithBot (Fin 4))
private abbrev bT : WithBot (Fin 4) := (dT : WithBot (Fin 4))

/-- First text `AGGTAAA` of Figure 1 (`main.tex:234`) over `Fin 4` (`A=0, C=1, G=2, T=3`). -/
def fig1T1 : List (Fin 4) := [dA, dG, dG, dT, dA, dA, dA]

/-- Second text `ACAGGTAGGAAAGGAAAGT` of Figure 1 (`main.tex:234`). -/
def fig1T2 : List (Fin 4) :=
  [dA, dC, dA, dG, dG, dT, dA, dG, dG, dA, dA, dA, dG, dG, dA, dA, dA, dG, dT]

/-- Input text set `{AGGTAAA, ACAGGTAGGAAAGGAAAGT}` of Figure 1 (`main.tex:234`). -/
def fig1Texts : Finset (List (Fin 4)) := {fig1T1, fig1T2}

/-- The 14 distinct 4-mers of `fig1Texts`. -/
def fig1Spectrum : Finset (List (Fin 4)) :=
  { [dG, dA, dA, dA], [dT, dA, dA, dA], [dG, dG, dA, dA], [dG, dT, dA, dA],
    [dA, dG, dG, dA], [dG, dG, dT, dA], [dA, dA, dA, dG], [dA, dC, dA, dG],
    [dG, dT, dA, dG], [dA, dA, dG, dG], [dC, dA, dG, dG], [dT, dA, dG, dG],
    [dA, dA, dG, dT], [dA, dG, dG, dT] }

/-- The 18 colexicographically sorted extended 4-mers of Figure 1 (`main.tex:212-229`). -/
def fig1Sorted : List (List (WithBot (Fin 4))) :=
  [ [bB, bB, bB, bB],
    [bB, bB, bB, bA],
    [bG, bA, bA, bA],
    [bT, bA, bA, bA],
    [bG, bG, bA, bA],
    [bG, bT, bA, bA],
    [bB, bA, bC, bA],
    [bA, bG, bG, bA],
    [bG, bG, bT, bA],
    [bB, bB, bA, bC],
    [bA, bA, bA, bG],
    [bA, bC, bA, bG],
    [bG, bT, bA, bG],
    [bA, bA, bG, bG],
    [bC, bA, bG, bG],
    [bT, bA, bG, bG],
    [bA, bA, bG, bT],
    [bA, bG, bG, bT] ]

/-- Expected LCS array of Figure 1 (`main.tex:212-229`, with `LCS[0] = 0`). -/
def fig1ExpectedLCS : List ℕ :=
  [0, 0, 1, 3, 2, 2, 1, 1, 1, 0, 0, 2, 2, 1, 3, 3, 0, 2]

private theorem infix_eq_drop_take {β : Type*} {w T : List β} {k : ℕ}
    (hw : w.length = k) (hinf : w <:+: T) :
    ∃ i, i + k ≤ T.length ∧ (T.drop i).take k = w := by
  rcases hinf with ⟨s, t, hst⟩
  refine ⟨s.length, ?_, ?_⟩
  · have hlen := congrArg List.length hst
    simp only [List.length_append, hw] at hlen
    omega
  · rw [← hst, List.append_assoc, List.drop_left, List.take_left' hw]

/-- Exact 4-spectrum of Figure 1's input set (`14` distinct 4-mers). -/
theorem fig1_kSpectrumMulti : kSpectrumMulti 4 fig1Texts = fig1Spectrum := by
  ext w
  rw [mem_kSpectrumMulti_iff]
  constructor
  · rintro ⟨T, hT, hwlen, hinf⟩
    obtain ⟨i, hi, hdrop⟩ := infix_eq_drop_take hwlen hinf
    subst hdrop
    simp only [fig1Texts, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · have hi' : i < 4 := by simp only [fig1T1, List.length_cons, List.length_nil] at hi; omega
      interval_cases i <;> decide
    · have hi' : i < 16 := by simp only [fig1T2, List.length_cons, List.length_nil] at hi; omega
      interval_cases i <;> decide
  · intro hw
    simp only [fig1Spectrum, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T1, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T1, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T1, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T2, by decide, rfl, by decide⟩
    · exact ⟨fig1T1, by decide, rfl, by decide⟩

/-- Exact 4-source set of Figure 1: the unique source 4-mer is `ACAG` (`[0, 1, 0, 2]`). -/
theorem fig1_kSourceSet :
    kSourceSet 4 (kSpectrumMulti 4 fig1Texts) = {[(0 : Fin 4), 1, 0, 2]} := by
  rw [fig1_kSpectrumMulti]
  ext x
  rw [mem_kSourceSet_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hno⟩
    simp only [fig1Spectrum, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact absurd ⟨[dG, dG, dA, dA], by decide, rfl⟩ hno
    · exact absurd ⟨[dG, dT, dA, dA], by decide, rfl⟩ hno
    · exact absurd ⟨[dA, dG, dG, dA], by decide, rfl⟩ hno
    · exact absurd ⟨[dG, dG, dT, dA], by decide, rfl⟩ hno
    · exact absurd ⟨[dT, dA, dG, dG], by decide, rfl⟩ hno
    · exact absurd ⟨[dA, dG, dG, dT], by decide, rfl⟩ hno
    · exact absurd ⟨[dG, dA, dA, dA], by decide, rfl⟩ hno
    · rfl
    · exact absurd ⟨[dG, dG, dT, dA], by decide, rfl⟩ hno
    · exact absurd ⟨[dA, dA, dA, dG], by decide, rfl⟩ hno
    · exact absurd ⟨[dA, dC, dA, dG], by decide, rfl⟩ hno
    · exact absurd ⟨[dG, dT, dA, dG], by decide, rfl⟩ hno
    · exact absurd ⟨[dA, dA, dA, dG], by decide, rfl⟩ hno
    · exact absurd ⟨[dC, dA, dG, dG], by decide, rfl⟩ hno
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rintro ⟨y, hy, hdrop⟩
    simp only [fig1Spectrum, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact absurd hdrop (by decide)

/-- Exact colexicographically sorted extended 4-spectrum of Figure 1 (`main.tex:212-229`). -/
theorem fig1_sortedSpectrum : sortedSpectrum 4 fig1Texts = fig1Sorted := by
  apply sortedSpectrum_eq_of_pairwise_colexLt
  · have h : fig1Sorted.Pairwise (fun u v ↦ u.reverse < v.reverse) := by decide
    exact h.imp fun huv ↦ colexLt_iff.mpr huv
  · intro x
    rw [mem_extendedKSpectrum_iff, fig1_kSourceSet, fig1_kSpectrumMulti, mem_kPrefixSetMulti_iff]
    simp only [Finset.mem_singleton, exists_eq_left, mem_kPrefixSet_iff,
      padPrefix_eq_replicate_append]
    constructor
    · intro hx
      simp only [fig1Sorted, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨1, by decide, by decide, rfl⟩)
      · exact Or.inl ⟨[dG, dA, dA, dA], by decide, rfl⟩
      · exact Or.inl ⟨[dT, dA, dA, dA], by decide, rfl⟩
      · exact Or.inl ⟨[dG, dG, dA, dA], by decide, rfl⟩
      · exact Or.inl ⟨[dG, dT, dA, dA], by decide, rfl⟩
      · exact Or.inr (Or.inl ⟨3, by decide, by decide, rfl⟩)
      · exact Or.inl ⟨[dA, dG, dG, dA], by decide, rfl⟩
      · exact Or.inl ⟨[dG, dG, dT, dA], by decide, rfl⟩
      · exact Or.inr (Or.inl ⟨2, by decide, by decide, rfl⟩)
      · exact Or.inl ⟨[dA, dA, dA, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dA, dC, dA, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dG, dT, dA, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dA, dA, dG, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dC, dA, dG, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dT, dA, dG, dG], by decide, rfl⟩
      · exact Or.inl ⟨[dA, dA, dG, dT], by decide, rfl⟩
      · exact Or.inl ⟨[dA, dG, dG, dT], by decide, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨i, hi1, _, rfl⟩ | rfl)
      · simp only [fig1Spectrum, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> decide
      · interval_cases i <;> decide
      · decide

/-- Exact SBWT size of Figure 1: `sbwtSize 4 fig1Texts = 18`. -/
theorem fig1_sbwtSize : sbwtSize 4 fig1Texts = 18 := by
  have h := length_sortedSpectrum 4 fig1Texts
  rw [fig1_sortedSpectrum] at h
  exact h.symm

/-- Exact LCS array of Figure 1 (`main.tex:212-229`):
`[0, 0, 1, 3, 2, 2, 1, 1, 1, 0, 0, 2, 2, 1, 3, 3, 0, 2]`. -/
theorem fig1_lcsArray : lcsArray 4 fig1Texts = fig1ExpectedLCS := by
  apply List.ext_getElem
  · rw [length_lcsArray, fig1_sbwtSize]; rfl
  · intro i hi1 _
    rw [length_lcsArray] at hi1
    rw [getElem_lcsArray 4 fig1Texts hi1]
    have hi18 : i < 18 := by rwa [fig1_sbwtSize] at hi1
    by_cases hi0 : i = 0
    · subst hi0
      rw [lcsVal_zero]; rfl
    · have hipos : 1 ≤ i := by omega
      rw [lcsVal_of_pos 4 fig1Texts (show 0 < i by omega)]
      rw [← getElem_sortedSpectrum 4 fig1Texts (by omega),
        ← getElem_sortedSpectrum 4 fig1Texts hi1]
      simp only [fig1_sortedSpectrum, lcsLen_eq_lcpLen_reverse]
      interval_cases i <;>
        (simp only [Nat.reduceSub, fig1Sorted, fig1ExpectedLCS, List.getElem_cons_succ,
          List.getElem_cons_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.lcpLen_cons_cons, List.lcpLen_nil_right];
         decide)

/-- All four formalized LCS construction algorithms produce Figure 1's exact LCS array. -/
theorem fig1_all_algos_agree :
    basicLCSAlgo (plainMatrixSBWT 4 fig1Texts) (cArray 4 fig1Texts) 4 = fig1ExpectedLCS ∧
    superAlphabetLCSAlgo 4 2 fig1Texts = fig1ExpectedLCS ∧
    linearLCSAlgo 4 fig1Texts = fig1ExpectedLCS.map some ∧
    linearLCSEndpointsAlgo 4 fig1Texts = fig1ExpectedLCS.map some := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [basicLCSAlgo_correct (by omega), fig1_lcsArray]
  · rw [superAlphabetLCSAlgo_two_correct (by omega), fig1_lcsArray]
  · rw [linearLCSAlgo_correct (by omega), fig1_lcsArray]
  · rw [linearLCSEndpointsAlgo_correct (by omega), fig1_lcsArray]

/-- Concrete non-degenerate joint witness of `IsLInterval`, Lemma 1, and Lemma 2 on Figure 1:
`[2, 3]_{AAA}` is a non-singleton L-interval (`2 < 3`, string length `3`) with `LCS[4] = 2`,
and its Lemma-2 parent `[2, 5]_{AA}` is a non-singleton L-interval (`2 < 5`, string length `2`)
with `LCS[6] = 1`. -/
theorem fig1_lemma1_lemma2_witness :
    IsLInterval 4 fig1Texts 2 3 ([(0 : Fin 4), 0, 0].map (↑)) ∧
    IsLInterval 4 fig1Texts 2 5 ([(0 : Fin 4), 0].map (↑)) ∧
    (∃ h4 : 4 < sbwtSize 4 fig1Texts, lcsVal 4 fig1Texts ⟨4, h4⟩ = 2) ∧
    (∃ h6 : 6 < sbwtSize 4 fig1Texts, lcsVal 4 fig1Texts ⟨6, h6⟩ = 1) := by
  have hint_aaa : IsColexInterval 4 fig1Texts 2 3 ([(0 : Fin 4), 0, 0].map (↑)) := by
    rw [isColexInterval_iff]
    refine ⟨by omega, by rw [fig1_sbwtSize]; omega, fun j ↦ ?_⟩
    obtain ⟨m, hm⟩ := j
    have hm18 : m < 18 := by rwa [fig1_sbwtSize] at hm
    rw [← getElem_sortedSpectrum 4 fig1Texts hm]
    simp only [fig1_sortedSpectrum]
    interval_cases m <;>
      (simp only [fig1Sorted, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
  have hint_aa : IsColexInterval 4 fig1Texts 2 5 ([(0 : Fin 4), 0].map (↑)) := by
    rw [isColexInterval_iff]
    refine ⟨by omega, by rw [fig1_sbwtSize]; omega, fun j ↦ ?_⟩
    obtain ⟨m, hm⟩ := j
    have hm18 : m < 18 := by rwa [fig1_sbwtSize] at hm
    rw [← getElem_sortedSpectrum 4 fig1Texts hm]
    simp only [fig1_sortedSpectrum]
    interval_cases m <;>
      (simp only [fig1Sorted, List.getElem_cons_succ, List.getElem_cons_zero]; decide)
  have h4_lt : 4 < sbwtSize 4 fig1Texts := by rw [fig1_sbwtSize]; omega
  have hlcs4 : lcsVal 4 fig1Texts ⟨4, h4_lt⟩ = 2 := by
    have hget := getElem_lcsArray 4 fig1Texts h4_lt
    rw [← hget]
    simp only [fig1_lcsArray, fig1ExpectedLCS]
    rfl
  have hL_aaa : IsLInterval 4 fig1Texts 2 3 ([(0 : Fin 4), 0, 0].map (↑)) :=
    (isLInterval_of_ge_lcsVal hint_aaa h4_lt (by decide) (by rw [hlcs4]; decide)).1
  have hL_aa : IsLInterval 4 fig1Texts 2 5 ([(0 : Fin 4), 0].map (↑)) := by
    have happ : ([(0 : Fin 4), 0] ++ [(0 : Fin 4)]).map WithBot.some =
        ([(0 : Fin 4), 0, 0].map WithBot.some) := rfl
    rw [← happ] at hL_aaa
    obtain ⟨ℓ', r', hL'⟩ := lemma_L_interval_tree (by omega) hL_aaa
    obtain ⟨rfl, rfl⟩ := isColexInterval_unique hL'.colex hint_aa
    exact hL'
  obtain ⟨h6_lt, hlcs6⟩ := lemma_L_interval_to_lcs (c := (0 : Fin 4)) (s := [(0 : Fin 4)]) hL_aa
  exact ⟨hL_aaa, hL_aa, ⟨h4_lt, hlcs4⟩, ⟨h6_lt, hlcs6⟩⟩

/-- Concrete witness of the missing `LCS[2]` initialization on Figure 1 (`main.tex:388-391`):
literal Algorithm 2 leaves entry `1` (1-indexed `LCS[2]`) unset (`none`), disagreeing with
`fig1ExpectedLCS`. -/
theorem fig1_linearLCSLiteral_fails :
    (linearLCSLiteral 4 fig1Texts)[1]'(by
        rw [length_linearLCSLiteral, fig1_sbwtSize]; omega) = none ∧
    linearLCSLiteral 4 fig1Texts ≠ fig1ExpectedLCS.map some := by
  have hn : 2 ≤ sbwtSize 4 fig1Texts := by rw [fig1_sbwtSize]; omega
  refine ⟨linearLCSLiteral_entry_one_none hn, ?_⟩
  rw [← fig1_lcsArray]
  exact linearLCSLiteral_ne_lcsArray hn

/-- Concrete witness of the unbounded `for i = 1..k` loop when `k > n` (`main.tex:392`,
Theorem 1 `main.tex:437`): on `T = A^{100}` (`k = 100`), `sbwtSize = 2`, literal Algorithm 2
executes `100` outer rounds, while repaired Algorithm 2 finishes in at most `15` elementary
steps. -/
theorem replicate_counterexample_witness :
    let Ts : Finset (List (Fin 4)) := {List.replicate 100 (0 : Fin 4)}
    sbwtSize 100 Ts = 2 ∧
    linearLCSLiteralOuterRounds 100 Ts = 100 ∧
    linearLCSSteps 100 Ts ≤ 15 := by
  dsimp only
  refine ⟨sbwtSize_singleton_replicate (by omega) (0 : Fin 4),
    linearLCSLiteralOuterRounds_eq 100 _, ?_⟩
  have hle := linearLCSSteps_le 100 ({List.replicate 100 (0 : Fin 4)} : Finset (List (Fin 4)))
  rw [sbwtSize_singleton_replicate (by omega) (0 : Fin 4), Fintype.card_fin] at hle
  omega

end RunningExample

end Papers.arxiv_2306_04850
