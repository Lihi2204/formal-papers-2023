# Formalization of *A General Approach to Proving Properties of Fibonacci Representations via Automata Theory*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jeffrey Shallit and Sonja Linghui Shan, *"A General Approach to Proving Properties of Fibonacci Representations via Automata Theory"* (`arXiv:2309.02765`, AFL 2023 / EPTCS 386.18, DOI `10.4204/EPTCS.386.18`).

All definitions, automata, decision procedures, Word RAM complexity bounds, representation-system theorems, and concrete witnesses are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A General Approach to Proving Properties of Fibonacci Representations via Automata Theory*
- **Author(s)**: Jeffrey Shallit, Sonja Linghui Shan
- **Copyright**: Copyright © 2023 Jeffrey Shallit, Sonja Linghui Shan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.02765 (`arXiv:2309.02765v1`); DOI: https://doi.org/10.4204/EPTCS.386.18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2309_02765` and are exported through [arxiv_2309_02765.lean](Papers/arxiv_2309_02765/Umbrella.lean):

- [Defs.lean](Papers/arxiv_2309_02765/Defs.lean) — Core Fibonacci, signed Fibonacci, and negaFibonacci evaluation functions, leading-zero normalization, completeness/unambiguity/perfectness predicates, and Zeckendorf representation bridged to Mathlib's `Nat.zeckendorfEquiv`.
- [Converter.lean](Papers/arxiv_2309_02765/Converter.lean) — Local `011 → 100` rewriting (**Proposition 2**), bounded carry automaton `fibZeroSumDFA`, and converter DFAs (`fcanonDFA`, `fibAddDFA`, `fcanon2DFA`, `fcanon2NegDFA`).
- [AutomataEngine.lean](Papers/arxiv_2309_02765/AutomataEngine.lean) — Computable finite automata (`CompDFA`, `CompNFA`), Boolean closure, left-padding closure, subset construction, and BFS nonemptiness decision procedure.
- [DecisionProcedure.lean](Papers/arxiv_2309_02765/DecisionProcedure.lean) — First-order logic over `⟨ℕ, +, <⟩` with Zeckendorf automata and sound/complete sentence decision procedure (**Theorem 1**).
- [PerfectnessDecider.lean](Papers/arxiv_2309_02765/PerfectnessDecider.lean) — Algorithmic decision procedures for completeness, unambiguity, and perfectness of any regular binary representation language (**Theorem 3**).
- [FinderDP.lean](Papers/arxiv_2309_02765/FinderDP.lean) — Pigeonhole length bound, greedy Fibonacci extraction, and layered-DAG dynamic program computing a representation in `L` for any complete regular language `L`.
- [WordRAMFinderCore.lean](Papers/arxiv_2309_02765/WordRAMFinderCore.lean) — Register layout, structured `Cslib.WordRAM` subprograms, and execution proofs for Phases 0–2 (table initialization, Fibonacci generation, greedy extraction, and forward DP).
- [WordRAMFinder.lean](Papers/arxiv_2309_02765/WordRAMFinder.lean) — Phases 3–4 (accepting-state scan, backtracking, and output reversal) and the `O(log n)`-time `Cslib.WordRAM.Program .standard 16` finder (**Theorem 4** and **Remark 5**).
- [BrownLazy.lean](Papers/arxiv_2309_02765/BrownLazy.lean) — Brown's lazy Fibonacci representation, 4-state DFA, perfectness, and Table 1 examples.
- [HajnalSystems.lean](Papers/arxiv_2309_02765/HajnalSystems.lean) — Signed term-sequence infrastructure and Hajnal's alternating representation (`ℕ` and `ℤ`), exact 12-non-dead-state DFA, and perfectness.
- [HajnalEvenOdd.lean](Papers/arxiv_2309_02765/HajnalEvenOdd.lean) — Hajnal's even and odd representations (`ℕ` and `ℤ`), exact 5-non-dead-state DFAs, **Remark 6**, and the relaxed-odd ambiguity witness and negation-closure witness.
- [AlpertSystem.lean](Papers/arxiv_2309_02765/AlpertSystem.lean) — Alpert's far-difference representation for all `ℤ`, digitwise negation symmetry, exact 7-non-dead-state DFA, and perfectness.
- [BunderSystem.lean](Papers/arxiv_2309_02765/BunderSystem.lean) — Bunder's negaFibonacci representation for all `ℤ`, exact 5-non-dead-state DFA, shifter/last-bit DFAs, `fcanon3`/`fcanon3n` relations, and perfectness.
- [DictionaryOrder.lean](Papers/arxiv_2309_02765/DictionaryOrder.lean) — Maximum dictionary-order Fibonacci representations, Table 2, **Lemma 8**, 9-state comparator `C_D`, **Theorem 7**, and converter `D`.
- [SmallAutomata.lean](Papers/arxiv_2309_02765/SmallAutomata.lean) — Small-complexity perfect systems: **Theorem 9** (`one0sqLang` via `Cslib.Language.IsRegular.regex`) and **Theorem 10** (6-state minimal DFA `Z`).

## Formalized Results

| Source section / claim (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2309_02765` | Notes |
| :--- | :--- | :--- |
| §1 Zeckendorf uniqueness & completeness (`main.tex:120-165`) | `IsZeckendorfWord`, `zeckendorfWord`, `isPerfectNat_zeckendorf` | Bridged to Mathlib `Nat.zeckendorfEquiv` |
| §2 **Theorem 1** (`main.tex:210-216`) | `FibFormula`, `FibFormula.eval`, `FibFormula.toDFA`, `FibFormula.mem_toDFA_iff`, `FibFormula.decideSentence`, `FibFormula.decideSentence_iff` | First-order `⟨ℕ, +, <⟩` decision procedure via Zeckendorf automata |
| §3 **Proposition 2** (`main.tex:262-274`) & `fcanon` (`main.tex:275-296`) | `rewrite011Step`, `normalizeToZeckendorf`, `fibVal_normalizeToZeckendorf`, `isZeckendorfWord_normalizeToZeckendorf`, `fcanonDFA`, `mem_fcanonDFA_accepts_iff`, `fcanonDFA_paper_example` | Rewriting proof + carry-bounded converter DFA |
| §3 **Theorem 3** (`main.tex:301-323`) | `decideCompleteNat`, `decideCompleteNat_iff`, `decideUnambiguousNat`, `decideUnambiguousNat_iff`, `decidePerfectNat`, `decidePerfectNat_iff` | Decides completeness, unambiguity, and perfectness for any `CompDFA Bool` |
| §3 **Theorem 4 & Remark 5** (`main.tex:332-341`) | `dpFindRep`, `dpFindRep_spec`, `finderCode`, `finderProgram`, `finderProgram_computesListInTime`, `exists_wordRAM_log_time_finder` | `O(Nat.log 2 n + 1)`-time `Cslib.WordRAM.Program .standard 16` |
| §3 Brown's lazy representation & Table 1 (`main.tex:343-374`) | `brownLazyLang`, `brownLazyDFA`, `brownLazyDFA_accepts`, `brownLazyLang_isRegular`, `brownLazyRep`, `isPerfectNat_brownLazy`, `table1_greedy_and_lazy` | Regularity, completeness, unambiguity, Table 1 (`n = 0..10`) |
| §4 Converters `fcanon2`, `fcanon2n` (`main.tex:391-409`, `490-502`) | `fcanon2DFA`, `mem_fcanon2DFA_accepts_iff`, `fcanon2NegDFA`, `mem_fcanon2NegDFA_accepts_iff` | Signed `{-1, 0, 1}` to Zeckendorf converters |
| §4 Hajnal alternating (`main.tex:411-438`, `503-511`) | `hajnalAltLang`, `hajnalAltDFA`, `hajnalAltDFA_accepts`, `hajnalAltLang_isRegular`, `isSignedPerfectNat_hajnalAlt`, `hajnalAlt_example_9` | 12 non-dead states; complete & unambiguous on `ℕ` |
| §4 Hajnal even (`main.tex:439-461`, `513-519`) | `hajnalEvenLang`, `hajnalEvenDFA`, `hajnalEvenDFA_accepts`, `hajnalEvenLang_isRegular`, `isSignedPerfectNat_hajnalEven`, `hajnalEven_example_14` | 5 non-dead states; complete & unambiguous on `ℕ` |
| §4 Hajnal odd & **Remark 6** (`main.tex:462-537`) | `IsHajnalOddStrict`, `hajnalOddStrict_complete`, `hajnalOddStrict_unambiguous`, `hajnalOddStrict_example_14`, `hajnalOddStrictDFA`, `hajnalOddStrictLang_isRegular`, `hajnalOddCoreDFA`, `hajnalOddCore_unambiguous`, `hajnalOddRelaxed_complete_neg`, `hajnalOddRelaxed_complete_pos`, `hajnalOddRelaxed_not_unambiguous` | Strict system + Walnut core + Remark 6 (`ε ∈ {1, 0}`) + ambiguity witness (see Formalization Notes) |
| §5 Footnote: Hajnal systems for `ℤ` (`main.tex:564`) | `hajnalAltIntLang`, `hajnalAltIntLang_neg_mem`, `isSignedPerfectInt_hajnalAltInt`, `hajnalEvenIntLang`, `isSignedPerfectInt_hajnalEvenInt`, `hajnalEvenIntLang_not_neg_closed`, `IsHajnalOddIntStrict`, `hajnalOddIntStrict_complete`, `hajnalOddIntStrict_unambiguous` | All three extend to `ℤ`; negation closure note (see Formalization Notes) |
| §5 Alpert far-difference (`main.tex:547-595`) | `alpertLang`, `alpertLang_neg_mem`, `isSignedPerfectInt_alpert`, `alpert_example_neg38`, `alpertDFA`, `alpertDFA_accepts`, `alpertLang_isRegular` | 7 non-dead states; complete & unambiguous on `ℤ` |
| §5 Bunder negaFibonacci (`main.tex:597-671`) | `negaFibVal`, `negaFibValBin`, `negaFibValBin_eq_negaFibVal`, `bunderLang`, `isNegaFibPerfect_bunder`, `bunderDFA`, `bunderDFA_accepts`, `bunderLang_isRegular`, `rshiftFibDFA`, `lastBitDFA`, `fcanon3Rel`, `fcanon3NegRel`, `fcanon3Rel_sound`, `fcanon3NegRel_sound` | 5 non-dead states; complete & unambiguous on `ℤ` |
| §6 Table 2, **Theorem 7**, **Lemma 8**, `C_D`, `D` (`main.tex:672-797`) | `dictLt`, `dictMaxRep`, `dictMaxRep_table2`, `fibRep_length_diff_le_one`, `dictCmpDFA`, `mem_dictCmpDFA_iff`, `dictMaxDFA`, `mem_dictMaxDFA_iff`, `dictMaxLang_isRegular`, `dictMaxLangNoZero_isRegular`, `isPerfectNat_dictMaxLang`, `isPerfectNat_dictMaxLangNoZero`, `dictOrderDFA`, `mem_dictOrderDFA_iff` | Length difference `≤ 1`, 9-state comparator, regularity, perfectness, converter |
| §7 **Theorem 9** (`main.tex:816-830`) | `one0sqRegex`, `one0sqLang`, `one0sqLang_isRegular`, `isPerfectNat_one0sq` | Regularity via `Cslib.Language.IsRegular.regex`, completeness, unambiguity |
| §7 **Theorem 10** (`main.tex:839-847`) | `dfaZ`, `dfaZLang`, `dfaZLang_isRegular`, `isPerfectNat_dfaZ`, `mem_dfaZLang_iff` | 6-state DFA `Z`; regularity, completeness, unambiguity |

## Formalization Notes

1. **Hajnal's odd representation and the final bit `ε` (`main.tex:473, 520-526`, `arXiv:2309.02765`)**:
   In `main.tex:473`, Condition 3 ("two adjacent nonzero terms cannot both be `-1`") is relaxed to apply only to the string `e_t ⋯ e_2` without the trailing bit `ε ∈ {-1, 0}`, and `main.tex:523-525` (`oddRep2`) checks unambiguity only on the core language `odd` rather than on pairs `(s, ε)`. Under that relaxed condition omitting `ε`, pairs `(s, ε)` are ambiguous at `n = 2`: both `([1, 0], 0)` (value `F_3 + 0 = 2`) and `([1, 0, -1, 0], -1)` (value `F_5 - F_3 - 1 = 2`) satisfy the relaxed rules, proved in `Papers.arxiv_2309_02765.hajnalOddRelaxed_not_unambiguous`. Applying Condition 3 to the full sequence `e_t ⋯ e_2 ε` (as in Hajnal's original definition) restores completeness and unambiguity on both `ℕ` (`hajnalOddStrict_complete`, `hajnalOddStrict_unambiguous`) and `ℤ` (`hajnalOddIntStrict_complete`, `hajnalOddIntStrict_unambiguous`), while all three Walnut checks from the paper (`oddRep2` → `hajnalOddCore_unambiguous`, `oddRep1` → `hajnalOddRelaxed_complete_neg`, and Remark 6's `oddRep3` → `hajnalOddRelaxed_complete_pos`) hold as stated and are proved directly.

2. **Digitwise negation of Hajnal's systems over `ℤ` (footnote, `main.tex:564`, `arXiv:2309.02765`)**:
   Dropping Condition 1 ("the most significant nonzero term is positive") extends all three of Hajnal's systems (alternating, even, and strict odd) to complete and unambiguous representations of all `ℤ`, proved in `isSignedPerfectInt_hajnalAltInt`, `isSignedPerfectInt_hajnalEvenInt`, `hajnalOddIntStrict_complete`, and `hajnalOddIntStrict_unambiguous`. However, while Alpert's system (`alpertLang_neg_mem`) and Hajnal's alternating system (`hajnalAltIntLang_neg_mem`) are closed under digitwise sign-flipping `x ↦ -x`, Hajnal's even system is not closed under digitwise negation: negating `[4]_E = [1, 0, 1]` yields `[-1, 0, -1]`, which violates Condition 3 (two adjacent nonzero terms both `-1`), proved in `Papers.arxiv_2309_02765.hajnalEvenIntLang_not_neg_closed`.

3. **Omitted figure files in the arXiv source archive**:
   The LaTeX source (`main.tex`) references 11 external figure files (`bfsc.png`, `lazy.pdf`, `alt.pdf`, `even.pdf`, `odd.pdf`, `alpert.pdf`, `bunder.pdf`, `rshiftf.pdf`, `dict1st.png`, `dictaut.pdf`, `state6rep7.png`) that are not bundled in the source directory. All DFAs defined by prose rules and Walnut expressions are reconstructed directly from those specifications (and match the reported non-dead state counts). For **Theorem 10** (`main.tex:839-847`), where the 6-state DFA `Z` was specified only by the omitted figure `state6rep7.png`, `dfaZ` provides an explicit 6-state minimal DFA recognizing a complete, unambiguous Fibonacci representation language (`isPerfectNat_dfaZ`, `mem_dfaZLang_iff`).
