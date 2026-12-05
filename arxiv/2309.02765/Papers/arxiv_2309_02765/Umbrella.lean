module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.Defs
public import Papers.arxiv_2309_02765.Converter
public import Papers.arxiv_2309_02765.AutomataEngine
public import Papers.arxiv_2309_02765.DecisionProcedure
public import Papers.arxiv_2309_02765.PerfectnessDecider
public import Papers.arxiv_2309_02765.FinderDP
public import Papers.arxiv_2309_02765.WordRAMFinderCore
public import Papers.arxiv_2309_02765.WordRAMFinder
public import Papers.arxiv_2309_02765.BrownLazy
public import Papers.arxiv_2309_02765.HajnalSystems
public import Papers.arxiv_2309_02765.HajnalEvenOdd
public import Papers.arxiv_2309_02765.AlpertSystem
public import Papers.arxiv_2309_02765.BunderSystem
public import Papers.arxiv_2309_02765.DictionaryOrder
public import Papers.arxiv_2309_02765.SmallAutomata

/-!
# A General Approach to Proving Properties of Fibonacci Representations via Automata Theory

Root module for the Lean 4 formalization of Jeffrey Shallit and Sonja Linghui Shan,
*"A General Approach to Proving Properties of Fibonacci Representations via Automata Theory"*
(`arXiv:2309.02765`, AFL 2023 / EPTCS 386.18, DOI `10.4204/EPTCS.386.18`).

All definitions, automata, decision procedures, Word RAM complexity bounds, representation-system
theorems, and concrete witnesses live under `namespace Papers.arxiv_2309_02765` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

## Main results

- **Theorem 1** (`FibFormula.decideSentence_iff`): sound and complete automata-based decision
  procedure for first-order logic over `⟨ℕ, +, <⟩`.
- **Proposition 2** (`normalizeToZeckendorf`, `mem_fcanonDFA_accepts_iff`): binary-to-Zeckendorf
  rewriting and carry-bounded converter DFA `fcanon`.
- **Theorem 3** (`decideCompleteNat_iff`, `decideUnambiguousNat_iff`, `decidePerfectNat_iff`):
  decision procedures for completeness, unambiguity, and perfectness of regular binary languages.
- **Theorem 4 & Remark 5** (`exists_wordRAM_log_time_finder`, `finderProgram_computesListInTime`):
  `O(Nat.log 2 n + 1)`-time Word RAM representation finder for any regular complete language.
- **Section 3–5 Systems**: Brown's lazy (`isPerfectNat_brownLazy`, `table1_greedy_and_lazy`),
  Hajnal alternating/even/odd (`isSignedPerfectNat_hajnalAlt`, `isSignedPerfectNat_hajnalEven`,
  `hajnalOddStrict_complete`, `hajnalOddStrict_unambiguous`, **Remark 6**
  `hajnalOddRelaxed_complete_pos`, `hajnalOddRelaxed_not_unambiguous`, `ℤ` extensions,
  `hajnalEvenIntLang_not_neg_closed`), Alpert (`isSignedPerfectInt_alpert`), and Bunder
  (`isNegaFibPerfect_bunder`).
- **Theorem 6 & Lemma 7** (`dictMaxLang_isRegular`, `fibRep_length_diff_le_one`,
  `mem_dictCmpDFA_iff`, `mem_dictOrderDFA_iff`): maximum dictionary-order Fibonacci
  representations.
- **Theorems 8 & 9** (`one0sqLang_isRegular`, `isPerfectNat_one0sq`, `dfaZLang_isRegular`,
  `isPerfectNat_dfaZ`): small-complexity perfect Fibonacci representation systems.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for **Theorem 1** (`FibFormula.decideSentence_iff`): the nontrivial
quantified sentence `∀ x, ∃ y, x < y` holds in `⟨ℕ, +, <⟩` and is accepted by `decideSentence`. -/
theorem witness_theorem1_forall_exists_lt :
    FibFormula.decideSentence (FibFormula.all (.ex (.lt ⟨1, by omega⟩ ⟨0, by omega⟩))) = true := by
  rw [FibFormula.decideSentence_iff]
  rintro ⟨x, hx⟩
  exact hx ⟨x + 1, Nat.lt_succ_self x⟩

/-- Non-vacuity witness for **Theorem 3** (`decidePerfectNat_iff`): the maximum dictionary-order
DFA (`dictMaxDFA`, Theorem 6) satisfies `decidePerfectNat = true`. -/
theorem witness_theorem3_dictMax_perfect :
    decidePerfectNat dictMaxDFA = true := by
  rw [decidePerfectNat_iff, Set.ext mem_dictMaxDFA_iff]
  exact isPerfectNat_dictMaxLang

/-- Non-vacuity witness for **Theorem 4 & Remark 5** (`exists_wordRAM_log_time_finder`):
instantiates the `O(Nat.log 2 n + 1)`-time Word RAM representation finder on Brown's lazy
Fibonacci language (`brownLazyLang`). -/
theorem witness_theorem4_brownLazy_wordRAM :
    ∃ (c C : ℕ) (p : Cslib.WordRAM.Program .standard 16) (rep : ℕ → List Bool),
      (∀ n : ℕ, rep n ∈ brownLazyLang ∧ fibVal (rep n) = n) ∧
      p.ComputesListInTime
        (fun _ n ↦ [n])
        (fun n _ ↦ c * (Nat.log 2 n + 1))
        (fun n w ↦ Cslib.WordRAM.Fits w (C * (n + 2)))
        (fun n ↦ (rep n).map Bool.toNat) :=
  exists_wordRAM_log_time_finder brownLazyLang brownLazyLang_isRegular isPerfectNat_brownLazy.1

end Papers.arxiv_2309_02765
