# Z3-Noodler: An Automata-based String Solver (Technical Report) (`arXiv:2310.08327`)

## Source & Attribution

- **Title**: *Z3-Noodler: An Automata-based String Solver (Technical Report)*
- **Author(s)**: Yu-Fang Chen, David Chocholatý, Vojtěch Havlena, Lukáš Holík, Ondřej Lengál, Juraj Síč
- **Copyright**: Copyright © 2023 Yu-Fang Chen, David Chocholatý, Vojtěch Havlena, Lukáš Holík, Ondřej Lengál, Juraj Síč (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.08327 (`arXiv:2310.08327`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

`arXiv:2310.08327` is a tool-paper technical report describing the architecture, string-theory
core, and empirical benchmark evaluation of **Z3-Noodler 1.0.0**. The compiled manuscript
(`main.tex`) contains no formal `\begin{theorem}` or
`\begin{proof}` environments; instead, it summarizes the supported SMT-LIB string/LIA fragment
(Appendix A), the axiom-saturation and preprocessing rules (Section 3), the stabilization-based
NFA framework and simulation-based NFA reduction (Section 3), the Nielsen transformation and flat
counter-automaton length extraction for quadratic equations (Section 3 & Appendix B, Figure 2),
and experimental runtime tables/scatter plots (Section 4 & Appendix C).

This formalization proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
every formal mathematical definition, semantic soundness/equivalence law, automata reduction,
Nielsen-graph theorem, and Appendix A–B construction explicitly presented in the paper, built on
canonical `Mathlib` (`Language`, `RegularExpression`) and `Cslib` (`Automata.NA.FinAcc`,
`Automata.DA.FinAcc`, `Language.IsRegular`, `MyhillNerode`, `LTS.IsSimulation`) carriers. Empirical
benchmark measurements, runtime tables, scatter plots (Section 4 & Appendix C), and external
algorithms only cited from separate papers (such as full chain-free completeness from
`[NoodlerOOPSLA23]`) are outside the compiled mathematical statements of this manuscript.

## Module Organization

| Module | Source section (`main.tex`) | Main formalized results |
| :--- | :--- | :--- |
| `Papers/arxiv_2310_08327/StringLogic.lean` | Appendix A (`L1314-1346`), §3 (`L811-822, 845-850`) | `ExtRegex` (with intersection & complement), `extRegex_isRegular`, `extRegex_nfa_exists`, `extRegex_minimal_dfa_exists`, `extRegex_eq_iff_nfa_equiv`, `extRegex_eq_iff_symmDiff_empty`, `extRegex_eq_iff_universality`, SMT-LIB `strSubstr`/`strAt`/`strIndexOf`/`strReplace` semantics, and Appendix A `Formula` syntax & semantics. |
| `Papers/arxiv_2310_08327/AxiomSaturation.lean` | §3 Axiom Saturation (`L733-769`), Preprocessing (`L857-872`) | `saturate_preserves_satisfies`, `saturate_valid_equisatisfiable`, `lenNonnegAxiom_valid`, `lenConcatAxiom_valid`, `lenEqAxiom_valid`, `not_contains_const_iff_not_mem_regex`, `not_contains_abc_iff`, `substr_one_eq_at`, `substr_four_one_eq_at`, `substr_iff_prefix_suffix_spec`, `append_eq_of_length_eq`, `length_equiv_split_valid`, `unsat_of_distinct_head_const`, `unsat_of_self_nonempty_suffix`. |
| `Papers/arxiv_2310_08327/Stabilization.lean` | §3 Decision Procedures (`L781-825`) | `AutomataAssignment` on `Cslib` `NA.FinAcc`, `evalTermLang_isRegular`, `evalTermLang_nfa_exists`, `IsStable`, `refinesSoundly_preserves_solutions`, `refinesSoundly_trans`, `unsat_of_empty_refinement`, `solution_length_satisfies_constraints`, `stable_eq_lengthImage_eq`, `IsAcceptingSimulation`, `quotientNFA_language_eq`, `quotientNFA_card_le`. |
| `Papers/arxiv_2310_08327/Nielsen.lean` | §3 Nielsen (`L828-841`), Appendix B (`L1348-1424`, Fig. 2) | `IsQuadraticEq`, `NielsenStep`, `NielsenPath`, `nielsenPath_sound`, `nielsenPath_complete`, `nielsenPath_satisfiable_iff`, `nielsenStep_preserves_quadratic`, `CounterAutomaton.IsFlat`, `nielsenCounterAutomaton_acceptedLengths_eq`, `appendixBEq_solutions_iff`, `appendixBNielsenPath_exists`, `fig2CounterAutomaton_isFlat`, `appendixBLengthFormula_iff`, `appendixB_lengths_characterization`. |
| `Papers/arxiv_2310_08327/Witnesses.lean` | Non-vacuity across §3, App. A–B | Unconditional non-degenerate intended-domain witnesses (`extRegex_nondegenerate_witness`, `stabilization_nondegenerate_witness`, `simulation_reduction_nondegenerate_witness`, `nielsen_appendixB_nondegenerate_witness`, `substr_nondegenerate_witness`). |
| `Papers/arxiv_2310_08327.lean` | Top-level umbrella | Re-exports all five modules under `namespace Papers.arxiv_2310_08327`. |

## Formalization Notes

1. **Integer-term grammar in Appendix A (`main.tex:1328` vs. `main.tex:741-742, 1341`, `arXiv:2310.08327`)**:
   The displayed BNF production at `main.tex:1328` writes
   `t_i := v_i | k | t_i · t_i | len(t_s) | indexof(t_s, t_s)` with `·` instead of integer
   addition `+`, even though Section 3 (`main.tex:741-742`) uses `len(t_1 · t_2) = len(t_1) + len(t_2)`
   and Appendix A (`main.tex:1341`) describes `φ_i` as a linear integer arithmetic atomic formula.
   In `Papers.arxiv_2310_08327.IntTerm`, we include both `add` (`+`) and `mul` (`·`) so that
   both linear arithmetic length axioms and the literal production are faithfully represented.
2. **Prose equation typo in Appendix B (`main.tex:1418` vs. `main.tex:1364, 1417`, `arXiv:2310.08327`)**:
   Line `1417` and Figure 2a (`main.tex:1364`) state the initial quadratic equation as `xy = ax`
   with outgoing transitions `x ↪ ax` and `x ↪ ε`, while line `1418` momentarily writes `yx = ax`.
   The formalization follows the Figure 2a equation `xy = ax` (`appendixBEq`), for which the
   leading variable `x` admits the `x ↪ ax` self-loop and `x ↪ ε` branch shown in Figure 2a.
3. **Initial-state decoration in Figure 2b (`main.tex:1393, 1396`, `arXiv:2310.08327`)**:
   The TikZ diagram for Figure 2b places the `initial` arrow style on both `s5` (`main.tex:1393`)
   and `s0` (`main.tex:1396`), whereas the accompanying Presburger length formula `φ(x, y)`
   (`main.tex:1422`) initializes `y_0 = 0, y_1 = y_0 + 1, x_0 = 0` along the path starting at `s5`
   and terminating at the accepting state `s0`. `fig2CounterAutomaton` sets `init = {s5}` and
   `accept = {s0}` in agreement with `φ(x, y)` (`main.tex:1422-1423`).
