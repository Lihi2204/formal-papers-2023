# ALMA: Automata Learner using Modulo 2 Multiplicity Automata

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, theorems, and Algorithm 1
(NBA membership query function and runtime analysis) from Nevin George, *ALMA: Automata Learner
using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`).

## Source & Attribution

- **Title**: *ALMA: Automata Learner using Modulo 2 Multiplicity Automata*
- **Author(s)**: Nevin George
- **Copyright**: Copyright © 2023 Nevin George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04077 (`arXiv:2301.04077v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalizable mathematical definitions, constructions, closure properties, minimization and
learning theorems, Büchi / Calbrix–Nivat–Podelski `L_$` theorems, and Appendix A Algorithm 1
correctness and `O(n^3 m l)` runtime bounds in `main.tex` are
proved unconditionally in `namespace Papers.arxiv_2301_04077` under standard Lean axioms.

Non-mathematical sections of the paper — specifically command-line usage and Java `.jar` flags
(Section 3, Section 4.1 architecture diagrams, Section 4.5 randomized testing heuristics, and
Appendix B empirical benchmark tables `tab1`–`tab3`) — describe software tooling and empirical
experiments rather than mathematical theorems and are outside the formalization scope.

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2301_04077.Defs` | NFA/NBA/DFA/DBA/UFA/UBA/SUBA definitions (`IsUFA`, `IsUBA`, `IsSUBA`), multiplicity automata & M2MAs over `ZMod 2`, ultimately periodic words `u v^ω`, and `dollarWord` / `dollarLanguage` (`L_$`). |
| `Papers.arxiv_2301_04077.M2MA` | M2MA-to-DFA state-vector construction and regularity, Boolean closure (`m2maInter`, `m2maCompl`, `m2maUnion`), emptiness/equivalence reductions, Figure 1 worked M2MA/DFA equivalence, and sparse `GF(2)` linear algebra including `sparseIsIndependent`. |
| `Papers.arxiv_2301_04077.DenseLinearAlgebra` | Computable field linear algebra (`[Field K] [DecidableEq K]`): row-echelon basis selection (`selectIndependentIndices`, `selectIndependentIndices_spec`) and Gauss-Jordan matrix inversion (`gaussJordanInv`, `gaussJordanInv_mul`, `mul_gaussJordanInv`). |
| `Papers.arxiv_2301_04077.MinimizationAndLearning` | Hankel rank lower bound, structural Sakarovitch minimization (`exists_minimal_multiplicityAutomaton`, `exists_minimal_m2ma`), observation-table equivalence, executable Beimel et al. learning (`beimelHypothesis`, `beimelRefine`, `beimelLearn`, `beimelLearnFromInit`), `≤ d` iteration bound, and Figure 1 witnesses. |
| `Papers.arxiv_2301_04077.ExecutableMinimization` | Executable Sakarovitch minimization (`minimizeMultiplicityAutomaton`, `minimizeM2MA`), reachable-prefix / observable-suffix basis extraction, correctness and minimality theorems, and 4-state-to-3 M2MA minimization witness (`exampleM2MAWithDummy_minimized`). |
| `Papers.arxiv_2301_04077.SUBA` | Bousquet–Löding `2n^2 + n`-state SUBA-to-UFA conversion (`subaToUFA`), run-counting mod 2 UFA-to-M2MA conversion (`ufaToM2MA`), end-to-end SUBA-to-M2MA pipeline (`subaToM2MA`), and a non-degenerate nondeterministic 2-state SUBA witness. |
| `Papers.arxiv_2301_04077.DollarLanguage` | Finite-NBA lasso characterization on `u v^ω`, Büchi's equivalence theorem on ultimately periodic words and `L_$`, and the Calbrix–Nivat–Podelski theorem (`dollarLanguage_isRegular`). |
| `Papers.arxiv_2301_04077.NBAMembership` | Appendix A Algorithm 1 (`nbaMQ`, `reachable`, `reachableFinal`), exact correctness (`nbaMQ_eq_true_iff`, `nbaMQ_decides_dollarLanguage`), transition-scan and full operational `O(n^3 m l)` cost bounds (`nbaMQCost_le`, `nbaMQFullCost_le`), and a nondeterministic 2-state NBA witness. |

## Source-to-Lean Mapping

| Source Location (`main.tex`) | Content | Lean Declaration(s) (`Papers.arxiv_2301_04077.*`) |
| :--- | :--- | :--- |
| §1 (`main.tex:42`) | Beimel et al. exact learning algorithm, refinement, and `≤ d` termination bound | `beimelHypothesis`, `beimelRefine`, `beimelRefine_spec`, `trivialZeroAutomaton`, `beimelLearnLoop`, `beimelLearnFromInit`, `beimelLearnFromInit_correct`, `beimelLearn`, `beimelLearn_correct`, `learning_iterations_lt_minimal_dim`, `dim_ge_of_isUnit_hankelMatrix` |
| §2.1 (`main.tex:59-66`) | Finite/Büchi runs, acceptance, UFA, UBA, SUBA, DFA/DBA embeddings | `FinAcc.IsFinalRun`, `FinAcc.IsAcceptingRun`, `IsUFA`, `Buchi.IsFinalRun`, `Buchi.IsAcceptingRun`, `IsUBA`, `IsSUBA`, `IsSUBA.isUBA`, `da_finAcc_isUFA`, `da_buchi_isUBA` |
| §2.2 (`main.tex:68-70`) | Multiplicity automata, M2MAs over `GF(2)`, word matrices, reachable states, `f_A(w)` | `MultiplicityAutomaton`, `M2MA`, `zmod2_eq_zero_or_one`, `wordMatrix`, `stateVec`, `reachableStates`, `m2maLanguage`, `series_eq_stateVec_dotProduct` |
| §2.2 & Fig. 1 (`main.tex:71-100`) | Worked 3-dim M2MA `M`, 6-state DFA equivalence, transitions, reachable states | `ExampleSym`, `exampleM2MA`, `exampleDFA`, `exampleStateVec`, `exampleM2MA_step_a`, `exampleM2MA_step_b`, `exampleM2MA_equiv_exampleDFA`, `exampleM2MA_reachableStates_eq`, `exampleM2MA_minimal` |
| §1 & §2.2 (`main.tex:51,102`) | M2MA regularity, intersection, complementation, union, emptiness, equivalence | `m2maToDFA`, `m2maToDFA_language_eq`, `m2maLanguage_isRegular`, `m2maInter_language`, `m2maCompl_language`, `m2maUnion_language`, `m2maLanguage_eq_iff_add_eq_zero`, `m2maLanguage_eq_zero_iff_reachable` |
| §2.3 (`main.tex:104-106`) | Ultimately periodic words `u v^ω`, `L_$`, Büchi (1962), Calbrix–Nivat–Podelski (1993) | `ultimatelyPeriodic`, `dollarWord`, `dollarWord_injective`, `dollarLanguage`, `buchi_accepts_ultimatelyPeriodic_iff_lasso`, `exists_ultimatelyPeriodic_of_mem_buchi`, `buchi_regular_eq_iff_ultimatelyPeriodic`, `buchi_regular_eq_iff_dollarLanguage`, `dollarLanguage_isRegular` |
| §4.2 (`main.tex:221-225`) | Sakarovitch minimization (quotient & executable), dense/sparse `GF(2)` linear algebra | `selectIndependentIndices`, `selectIndependentIndices_spec`, `gaussJordanInv`, `gaussJordanInv_mul`, `mul_gaussJordanInv`, `exists_minimal_multiplicityAutomaton`, `exists_minimal_m2ma`, `minimizeMultiplicityAutomaton`, `minimizeMultiplicityAutomaton_spec`, `minimizeM2MA`, `minimizeM2MA_spec`, `exampleM2MAWithDummy_minimized`, `toSparseRow`, `ofSparseRow`, `sparseDot_eq_dotProduct`, `ofSparseRow_sparseVecMul`, `sparseMatMul_eq_mul`, `sparseIsIndependent`, `sparseIsIndependent_eq_true_iff`, `sparseIsIndependent_paper_example` |
| §4.3 (`main.tex:227-230`) | Observation-table equivalence query via complete table & one-letter extensions | `hankelMatrix`, `hankelStepMatrix`, `equiv_of_observationTable`, `equiv_of_observationTable_of_nil_mem`, `m2ma_equiv_of_observationTable`, `exampleM2MA_observationTable_witness` |
| §4.4 (`main.tex:232-234`) | SUBA → `2n^2 + n`-state UFA → M2MA pipeline for `L_$` | `SUBAUFAState`, `subaToUFA_state_card`, `subaToUFA`, `subaToUFA_language_eq`, `subaToUFA_isUFA`, `ufaToM2MA`, `ufaToM2MA_series_eq_card_mod_two`, `ufaToM2MA_language_eq`, `subaToM2MA`, `subaToM2MA_language_eq`, `nondetSUBAWitness_pipeline` |
| App. A Alg. 1 (`main.tex:261-293`) | NBA membership query algorithm on `u $ v` and correctness | `stepChar`, `stepWord`, `reachable`, `stepCharFinal`, `stepWordFinal`, `reachableFinal`, `nbaMQ`, `mem_stepWord_iff`, `mem_reachable_iff`, `mem_reachableFinal_iff`, `nbaMQ_eq_true_iff`, `nbaMQ_decides_dollarLanguage`, `nondetNBAWitness_algorithm1_demo` |
| App. A (`main.tex:295`) | Algorithm 1 runtime bounds: `O(n m l)`, `O(n^2 m l)`, and `O(n^3 m l)` | `numTransitions`, `stepWordCost_le`, `reachableCost_le`, `reachableFinalCost_le`, `nbaMQCost_le`, `nbaMQFullCost`, `nbaMQFullCost_le`, `nbaMQFullCost_le_of_pos_transitions` |

## Formalization Notes

- **Beimel et al. initialization and zero-series edge case (`main.tex:42`)**: When a `1 × 1` invertible Hankel table `(![[]], ![w₀])` with `f w₀ ≠ 0` is given (e.g., `w₀ = []` whenever `f [] ≠ 0`), `beimelLearnFromInit_correct` terminates within at most `d` equivalence queries. When starting directly from the trivial 1-dimensional zero hypothesis `trivialZeroAutomaton` without peeking at `f []` outside the equivalence oracle, `beimelLearn_correct` handles both the `d = 0` (`f = 0`) case in `1` query and general `d ≥ 1` in at most `d + 1` equivalence queries (`1` query on `trivialZeroAutomaton` to obtain a nonzero counterexample `z₁`, plus at most `d` refinement queries in `beimelLearnLoop`).
- **Appendix A full operational runtime bound (`main.tex:295`)**: In addition to the transition-scan bound `nbaMQCost_le` (`≤ 8 n^3 m l`), `nbaMQFullCost` accounts explicitly for initial filter scans, transition-scan filters, subset checks (`sv' ⊆ Sv`, `pv' ⊆ Pv`), set unions (`Sv ∪ sv'`, `Pv ∪ pv'`, `Su ∪ R`), and outer-loop membership checks, satisfying `nbaMQFullCost A u v ≤ 32 n^3 (m + 1) l` unconditionally (`nbaMQFullCost_le`) and `≤ 64 n^3 m l` whenever `1 ≤ numTransitions A` (`nbaMQFullCost_le_of_pos_transitions`).

## Upstream Libraries Used

- **`Cslib`**: `Cslib.Automata.NA.FinAcc`, `Cslib.Automata.NA.Buchi`, `Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.DA.Buchi`, `Cslib.Automata.DA.FinAcc.toNAFinAcc`,
  `Cslib.Automata.DA.Buchi.toNABuchi`, `Cslib.ωSequence`, `Cslib.ωLanguage`,
  `Cslib.ωLanguage.IsRegular`, `Cslib.Language.IsRegular`, `Cslib.LTS.Execution`,
  `Cslib.LTS.OmegaExecution`, `Cslib.LTS.MTr`, `Cslib.FLTS.mtr`.
- **`CslibFrontier`**: `Cslib.Automata.Weighted.Rep` (multiplicity automata / rational series
  representations, `Rep.tail`, `Rep.series`, `Rep.add`, `Rep.zero`).
- **`Mathlib`**: `ZMod 2` (`Field (ZMod 2)`), `Matrix`, `Submodule`, `Module.finrank`,
  `LinearIndependent`, `Finset`, `Fintype`, `Filter.Frequently`, `Set.Infinite`.
