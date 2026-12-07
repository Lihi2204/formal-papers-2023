# Power of Counting by Nonuniform Families of Polynomial-Size Finite Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tomoyuki Yamakami, *Power of Counting by Nonuniform Families of Polynomial-Size Finite Automata* (`arXiv:2310.18965v1`, `counting-nfa-2023-web-posting-ver01.tex`). All compiled definitions, examples, lemmas, propositions, theorems, and corollaries are formalized without `sorry` under standard Lean axioms.

## Source & Attribution

- **Title**: *Power of Counting by Nonuniform Families of Polynomial-Size Finite Automata*
- **Author(s)**: Tomoyuki Yamakami
- **Copyright**: Copyright © 2023 Tomoyuki Yamakami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.18965 (`arXiv:2310.18965v1`); DOI: https://doi.org/10.1016/j.ic.2025.105372; (journal version) Information and Computation 307, article no. 105372, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse & Shared Library Contributions

- **Reused from `CslibFrontier`**:
  - `Cslib.Complexity.PromiseProblem` (`CslibFrontier.Computability.Complexity.Classes.Promise.Basic`) as the canonical promise decision problem carrier.
  - `Cslib.Communication.SignRepresents`, `Cslib.Communication.signRank`, `Cslib.Communication.signRank_le_card_of_mul` (`CslibFrontier.Computability.Communication.SignRank`), and Forster's sign-rank lower bound `Cslib.Communication.two_pow_card_le_signRank_dotProduct_sq` (`CslibFrontier.Computability.Communication.Forster`) for the unbounded-error separations `1⊕ ⊈ 1P`, `1DPD ⊈ 1P`, and `1t1DPD ⊈ 1P`.
- **Added to `PaperLib`**:
  - `PaperLib/Computability/CommunicationComplexity/UniqueDisjointness.lean` (`namespace PaperLib.CommunicationComplexity`): Kaibel–Weltge combinatorial rectangle covering lower bound for unique-disjointness (`card_disjointPairs_le_two_pow`, `card_disjointPairs_univ`, `three_pow_le_card_mul_two_pow_of_cover`).

## Module Map & Formalized Results

| Source item (`counting-nfa-2023-web-posting-ver01.tex`) | Lean declaration (`Papers.arxiv_2310_18965.*`) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 (line 646) | `lemma_2_1_branching_normal_form` | `AutomataNormalForms` |
| Lemma 2.2 (line 662) | `lemma_2_2_cequal_path_number` | `GapAndProbabilistic` |
| Example 3.1 (line 727) | `example_3_1_counting_mem`, `example_3_1_gap_mem` | `HomomorphismAndExamples` |
| Lemma 3.2 (line 743) | `lemma_3_2_inclusion_1F_to_1sharp` | `CountingFunctions` |
| Lemma 3.3 (line 767) | `lemma_3_3_one_gap_character` | `CountingFunctions` |
| Lemma 3.4 (line 792) | `lemma_3_4_homomorphism` | `HomomorphismAndExamples` |
| Lemma 3.5 (line 812) | `lemma_3_5_closure_onesharp_add_mul`, `lemma_3_5_closure_onegap_add_mul` | `CountingFunctions` |
| Lemma 4.1 (line 863) | `lemma_4_1_parity_complement` | `CountingClasses` |
| Lemma 4.2 (line 877) | `lemma_4_2_cequal_closure` | `CountingClasses` |
| Proposition 4.3 (line 903) | `proposition_4_3_oneu_vs_onesp` | `CountingClasses` |
| Theorem 4.4 (line 933) | `theorem_4_4_separate_co_oneu` | `UniqueDisjointnessSep` |
| Corollary 4.5 (line 960) | `corollary_4_5_1N_vs_1SP` | `CountingClasses` |
| Theorem 4.6 (line 975) | `theorem_4_6_N_vs_cequal` | `CountingClasses` |
| Corollary 4.7 (line 984) | `corollary_4_7_cequal_complement` | `CountingClasses` |
| Proposition 4.8 (line 994) | `proposition_4_8_onesp_vs_onecequal` | `CountingClasses` |
| Proposition 4.9 (line 1006) | `proposition_4_9_onecequal_vs_onep` | `CountingClasses` |
| Lemma 4.10 (line 1028) | `lemma_4_10_property_1cequal_repaired` | `CountingClasses` |
| Theorem 4.11 (line 1094) | `theorem_4_11_parity_vs_onep` | `ParityAndProbabilistic` |
| Proposition 4.12 (line 1102) | `proposition_4_12_onesp_vs_oneparity` | `ParityAndProbabilistic` |
| Lemma 4.13 (line 1120) | `lemma_4_13_property_onep_repaired` | `ParityAndProbabilistic` |
| Lemma 4.14 (line 1158) | `lemma_4_14_error_bound_qpfa` | `GapAndProbabilistic` |
| Proposition 4.15 (line 1192) | `proposition_4_15_separation_onef` | `ParityAndProbabilistic` |
| Theorem 5.1 (line 1219) | `theorem_5_1_onedpd_separation` | `PushdownSeparations` |
| Corollary 5.2 (line 1284) | `corollary_5_2_1t1dpd_not_sub_1p` | `PushdownSeparations` |
| Lemma 5.3 (line 1292) | `lemma_5_3_onen_vs_onenpd` | `PushdownSeparations` |
| Theorem 6.1 (line 1312) | `theorem_6_1_functional_operation` | `FunctionalNonClosure` |

## Formalization Notes

Every headline theorem, proposition, corollary, and closure statement in `arXiv:2310.18965v1` (`counting-nfa-2023-web-posting-ver01.tex`) is mathematically true and is proved in full under standard Lean axioms. A few intermediate lemmas and proof witnesses in the `v1` preprint omit promise guards or use slightly imprecise size/witness arguments; all such points are documented below with compiling Lean witnesses.

1. **Lemma 2.1 and counting-preserving branching normal form (`counting-nfa-2023-web-posting-ver01.tex:646-648`, `arXiv:2310.18965v1`)**: `Papers.arxiv_2310_18965.lemma_2_1_branching_normal_form` formalizes Lemma 2.1 of `arXiv:2310.18965v1` directly: for any 1nfa `M` solving a promise problem `Q`, there exists `N` in branching normal form with `N.Solves Q` and `N.sc ≤ 3 * M.sc + 1`. For downstream applications requiring exact path-count preservation (`N.acceptCount x = M.acceptCount x` with power-of-two branching factor `2 ^ k ≤ 2 * M.sc`), `Papers.arxiv_2310_18965.OneNFA.exists_counting_pow2_bnf` establishes counting-preserving branching normal form with `N.sc ≤ 7 * M.sc`.
2. **Lemma 2.2 product state count (`counting-nfa-2023-web-posting-ver01.tex:668`, `arXiv:2310.18965v1`)**: The proof constructs the product automaton on `Q_M × Q_M ∪ {q_acc, q_rej}` while quoting the state complexity as `2 |Q_M| + 2` rather than `|Q_M|^2 + 2`. Our `OneNFA.gapSquare` formalizes the product construction on `Q_M × Q_M` directly with exact size `sc(N) = sc(M)^2` (recorded alongside the arithmetic note `Papers.arxiv_2310_18965.lemma_2_2_product_card_exceeds_linear`), which remains polynomial and suffices for all downstream uses (Lemma 4.2, Proposition 4.9, Proposition 4.15, Theorem 6.1).
3. **1DFT size measure (`counting-nfa-2023-web-posting-ver01.tex:681,701,710`, `arXiv:2310.18965v1`)**: Measuring a polynomial-size 1dft solely by `|Q|` while allowing arbitrary per-step output length `e` would allow a 1-state transducer to emit `2^{2^n}` on `▷` (breaking Lemma 3.2(1)), whereas fixing `e = O(1)` would prevent emitting `c_n^{|ε|+2}` in `O(1)` transitions (breaking Lemma 3.3(1)). Formalizing `OneDFT.outputSize = |Q| · |Γ^{≤ e}|` (matching pushdown `ssc` in line 703) makes both Lemma 3.2 and Lemma 3.3 hold cleanly.
4. **Proposition 4.3 witness `L_sp` (`counting-nfa-2023-web-posting-ver01.tex:912-925`, `arXiv:2310.18965v1`)**: Proposition 4.3 (`1U ⊊ 1SP`) holds and is proved via `co-1U ⊆ 1SP` and Theorem 4.4 (`co-1U ⊈ 1N`). The proof in the preprint proposes `L_sp` (`#_0(x) = #_0(y) + 1` vs `#_0(x) = #_0(y)`), which in fact belongs to `1D ⊆ 1U` because `#_0(x) + #_0(y) mod 2` distinguishes the two promise sets; this is witnessed by the 6-state 1dfa in `Papers.arxiv_2310_18965.lspFamily_mem_Class1D`.
5. **Theorem 4.4 witness `co-L_U` (`counting-nfa-2023-web-posting-ver01.tex:939-953`, `arXiv:2310.18965v1`)**: Theorem 4.4 (`co-1U ⊈ 1N`) holds and is proved via the unique-intersection family `uniqueInterFamily` and the Kaibel–Weltge rectangle bound (`PaperLib.CommunicationComplexity.three_pow_le_card_mul_two_pow_of_cover`). The preprint's witness `co-L_U` (equality vs differing in a unique block of `B_n(n, n)`) lies in `1D ⊆ 1N` because comparing total `1`-counts modulo `n + 1` distinguishes yes-instances from no-instances; this is witnessed by the `(2(n+1)+2)`-state 1dfa in `Papers.arxiv_2310_18965.modSumOneDFA_solves_uniqueBlockDiff`.
6. **Lemma 4.10 promise guard (`counting-nfa-2023-web-posting-ver01.tex:1028-1030`, `arXiv:2310.18965v1`)**: The literal statement of Lemma 4.10 omits the promise condition on `x ++ y` (refuted by a 1-state zero-gap `1C_=` family with `no = ∅` in `Papers.arxiv_2310_18965.lemma_4_10_property_1cequal_counterexample`). Adding the promise guard (equivalently concluding `x ++ y ∉ L_n^(-)` unconditionally) yields the sharp repair `Papers.arxiv_2310_18965.lemma_4_10_property_1cequal_repaired`, proved directly from `OneNFA.gap_append_eq_dot` over `ℚ` and used to prove Theorem 4.6(2).
7. **Lemma 4.13 and Theorem 4.11 (`counting-nfa-2023-web-posting-ver01.tex:1094-1183`, `arXiv:2310.18965v1`)**: The literal statement of Lemma 4.13 requires `|S| = p(n)` even when `|Σ^{m-l}| < p(n)` and omits the promise condition on `x ++ y` and `x ++ y'` (refuted for every polynomial `p` by the constant-size 1dfa language in `Papers.arxiv_2310_18965.lemma_4_13_property_onep_counterexample`). The sharp repair `Papers.arxiv_2310_18965.lemma_4_13_property_onep_repaired` allows `|S| ≤ p(n)` and concludes `x ++ y ∉ L_n^(-)` and `x ++ y' ∉ L_n^(+)` (and membership under promise). Theorem 4.11 (`1⊕ ⊈ 1P`) is proved cleanly via `ipMod2Family` and Forster's sign-rank theorem (`Cslib.Communication.two_pow_card_le_signRank_dotProduct_sq`), bypassing the dimension mismatch in the preprint's argument via Lemma 4.13.
8. **Theorem 5.1(1) proof route (`counting-nfa-2023-web-posting-ver01.tex:1219-1271`, `arXiv:2310.18965v1`)**: Theorem 5.1(1) (`1U ⊈ 1DPD`) is proved directly for `uniqueInterFamily` via the `StackRun` parse-tree separator lemma and the Kaibel–Weltge bound (`Papers.arxiv_2310_18965.co_uniqueInterFamily_not_mem_Class1DPD`), avoiding the ambiguity on strings differing in `≥ 2` blocks in the preprint's witness `L_n^{(-)} = {u#v} \ L_n^{(+)}`.
