# Formalization of arXiv:2311.16347v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: MohammadJavad Vaez, Marjan Kaedi, and Mahdi Kalbasi, *Random generation of group elements using combinatorial group theory and automata theory, along with a hardware example*, `arXiv:2311.16347v1` (`main.tex`).

### 1. Reversed inequality in parenthetical index-encoder restatement (Section 4, line 940)

- **Source location**: `main.tex`, Section 4, lines 938 and 940.
- **Note**: Line 938 specifies that each comparator outputs `"true"` (logical high) when the random number satisfies `r > s[k]`, and line 940 first states: *"After comparing $r$ with the numbers at the address $s$, the first column in which the result of comparing is 'false' determines $(i,j)$."* That rule corresponds to `r ≤ s[k]`. Immediately afterward, line 940 writes parenthetically: *"In other words, if we denote $s$ as an array, the first $k$ such that $r > s[k]$ determines $(i,j)$. If for each $k$, $r > s[k]$, the process terminates and the permutation will be ready."* Selecting the first `k` with `r > s[k]` contradicts both the `"false"` comparator output description and the all-columns-`r > s[k]` termination criterion.
- **Counterexample (`Papers.arxiv_2311_16347.indexEncoderStrictGt_s4_counterexample` in `HardwareDesign.lean`)**: For `n = 4` (`S_4`) at the initial state `s = 0` (`row = [12, 16, 20, 21, 22, 23]`) and `r = 24 ∈ {1, ..., 4!}`, every column satisfies `s[k] < 24`, yet the literal `r > s[k]` rule (`indexEncoderStrictGt`) returns `some (0, 1)` rather than `none`; moreover, `indexEncoderStrictGt` terminates on `12` of the `24` inputs in `{1, ..., 24}` instead of `1`.
- **Formalized statement**: `indexEncoder` (`HardwareDesign.lean`) selects the first column `k` where `romComparator n s r k = false` (equivalently `r ≤ romEntry n s col`), matching line 938, the first sentence of line 940, the `S_4` ROM table in Figures 8–9, and the DPFA probabilities in Corollary 9 (`prob_indexEncoder_eq_some`, `prob_indexEncoder_eq_none`, `hardwareRun_prob_word_eq_symmDPFA`, and `hardwareRun_uniform_perm_prob`).

### 2. Ceiling exponent and `n = 2` boundary point in diameter/generator lower bound (Section 5.2, lines 1020, 1025, and Figure 14)

- **Source location**: `main.tex`, Section 5.2, lines 1020 and 1025, and Figure 14 (`14.png`).
- **Note**:
  1. Line 1020 writes that to satisfy `l_max ≤ √n log_b n`, one finds the least `γ` satisfying `(γ^(⌈√n log_b n⌉ + 1) - 1) / (γ - 1) ≥ n!`. Because `l_max` is an integer, `l_max ≤ √n log_b n` forces `l_max ≤ ⌊√n log_b n⌋`, not `⌈√n log_b n⌉`. At `n = 17` and `b = e`, `11 < √17 ln 17 < 12` (`sqrt_seventeen_mul_log_bounds`), so line 1020's literal exponent `⌈√17 ln 17⌉ + 1 = 13` holds already at `γ = 17 < 21` (since `17! * 16 ≤ 17^13 - 1`, whereas `16` fails), contradicting the `(17, 21)` point highlighted on Figure 14 and line 1025.
  2. Figure 14 plots `(2, 1)` at `n = 2`, whereas `√2 ln 2 < 1` forces `l_max = 0` (covering only `1 < 2!` permutation regardless of `γ`, and `\eqref{identitiy}` divides by `γ - 1 = 0` at `γ = 1`; the unsimplified sum `1 + γ` reaches `2 = 2!` at `γ = 1` only for `l_max = 1 > √2 ln 2`).
- **Counterexample (`Papers.arxiv_2311_16347.fig14_ceil_and_two_discrepancy` in `PerformanceAndComplexity.lean`)**: Proves `17! * (17 - 1) ≤ 17^13 - 1`, `¬(17! * (16 - 1) ≤ 16^13 - 1)`, and `Real.sqrt 2 * Real.log 2 < 1`.
- **Amended formulation (`PerformanceAndComplexity.lean`)**: `fig14_seventeen_gamma_ge_twentyOne` uses the exact integer inequality `l_max ≤ ⌊√17 ln 17⌋ = 11` (exponent `12`) derived from `(l_max : ℝ) ≤ Real.sqrt 17 * Real.log 17`, proving both that `21` is the least solution for `17! * (γ - 1) ≤ γ^12 - 1` and that `21 ≤ H.card` for every covering generator set of `S_{17}` with `l_max ≤ √17 ln 17`.

### 3. Transposition-count typo `γ = (n / 2)` instead of `binom(n, 2)` (Section 5.2, line 1043)

- **Source location**: `main.tex`, Section 5.2, line 1043.
- **Note**: Line 1043 writes *"in the case that $G$ is the set of transpositions, $\gamma = \left(\frac{n}{2}\right)$. Then for $n \geq 5$, $l_{\text{max}} > \frac{n \log_b(n)}{2 \log_b\left(\frac{n}{2}\right)} > \frac{n \log_b(n)}{2 \log_b(n^2)} = \frac{n}{4}$"*, omitting `\binom` in both occurrences of `\binom{n}{2}` (and writing `G` in place of the generating set `H`).
- **Discrepancy witness (`Papers.arxiv_2311_16347.transp_count_five_discrepancy` in `PerformanceAndComplexity.lean`)**: At `n = 5`, the number of transpositions in `S_5` is `Nat.choose 5 2 = 10`, which differs from `(5 : ℝ) / 2`.
- **Amended formulation (`PerformanceAndComplexity.lean`)**: `perm_transp_lmax_gt_quarter` formalizes the bound with the exact transposition cardinality hypothesis `(hγ : H.card = n.choose 2)`, proving `(n : ℝ) / 4 < (l_max : ℝ)` for all `5 ≤ n`.

### 4. Two-decimal rounding of the `n = 32` speed-up threshold (Section 6, line 1161)

- **Source location**: `main.tex`, Section 6, line 1161.
- **Note**: The conclusion writes: *"For $n \leq 32$, the speed-up is at least 10.95%, and for $n \leq 85$, it is at least 5%."* At `n = 32`, `H_32 ≈ 4.058495195...`, so the speed-up formula from Section 5.1 evaluates to
  `((H_32 - 1) / (32 - H_32)) * 100 ≈ 10.9460647...% < 10.95%`,
  so `10.95%` is a rounded two-decimal value rather than an exact lower bound at `n = 32`.
- **Counterexample (`Papers.arxiv_2311_16347.speedUpPercent_thirtyTwo_lt_1095` in `PerformanceAndComplexity.lean`)**: Proves unconditionally that `speedUpPercent 32 < 1095 / 100` under the paper's exact definition `speedUpPercent n = ((H_n - 1) / (n - H_n)) * 100`.
- **Amended bounds (`PerformanceAndComplexity.lean`)**:
  - `speedUpPercent_ge_10946_of_le_thirtyTwo`: for all `2 ≤ n ≤ 32`, `10.946% ≤ speedUpPercent n` (`10946 / 1000 ≤ speedUpPercent n`).
  - `speedUpPercent_ge_1095_of_le_thirtyOne`: for all `2 ≤ n ≤ 31`, the exact unrounded bound `10.95% ≤ speedUpPercent n` holds (`1095 / 100 ≤ speedUpPercent n`).

## Source & Attribution

- **Title**: *Random generation of group elements using combinatorial group theory and automata theory, along with a hardware example*
- **Author(s)**: MohammadJavad Vaez, Marjan Kaedi, Mahdi Kalbasi
- **Copyright**: Copyright © 2023 MohammadJavad Vaez, Marjan Kaedi, Mahdi Kalbasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16347 (`arXiv:2311.16347v1`); arXiv cs.FL (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, examples, intermediate lemmas, propositions, theorems,
and corollaries from `main.tex` (`arXiv:2311.16347v1`) are proved
inside `namespace Papers.arxiv_2311_16347` under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`), with no custom axioms and no `sorry`s. No megatheorems or
open-conjecture hypotheses are used; both the paper's specific claims and the reusable finite-language
DFA acyclicity, probabilistic finite automata (`Automata.PFA`), deterministic PFA (`IsDPFA`), and
Vidal et al. useful-state consistency theorem live under standard Lean axioms.

The formalization uses 0-indexed coordinates `Fin n` (corresponding to the paper's 1-indexed
`{1, ..., n}`) and explicitly assumes `1 ≤ n` or `2 ≤ n` wherever the source implicitly excludes the
trivial empty-alphabet or 1-element cases (matching Footnote 2 in Section 3.1). Four minor source
discrepancies in `arXiv:2311.16347v1` (line 940 `r > s[k]` vs `r ≤ s[k]`, line 1020/Figure 14
ceiling exponent and `n = 2` point, line 1043 `(n / 2)` vs `\binom{n}{2}`, and line 1161 `n = 32`
rounding) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

Empirical hardware gate-delay / critical-path / data-center trade-off remarks in Sections 5.1, 5.2,
and 6 (lines 967–970 and 1054) do not assert standalone mathematical theorems and are outside formal
proof scope.

## Paper Modules (`Papers/arxiv_2311_16347/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `WordGroup.lean` | Section 2.1 (Magnus–Karrass–Solitar words, `\eqref{eq1}`, `\eqref{eq2}`, shortlex) & Section 3 `S_3`/`S_4` word lists | `wordEval`, `WordEquiv`, `WordQuotient`, `wordQuotientMulEquiv`, `ShortlexLt`, `IsCanonicalWord`, `exists_canonicalWord`, `s3WordEquiv_ab_ca`, `s4FirstList_nodup`, `s4SecondList_nodup`, `s4Lists_eval_eq_expected` |
| `MinimalDFA.lean` | Section 3.1 Theorem 2 (`minimal_DFA`), Figures 3–5, `ε`-NFA proof, Myhill–Nerode minimality | `symmMinimalDFA`, `symmCanonicalLanguage`, `symmInductiveεNFA`, `symmInductiveεNFA_accepts_eq`, `symmCanonicalWordEquivPerm`, `card_symmCanonicalWord`, `symmMinimalDFA_distinguishable`, `reindex_symmMinimalDFANerodeEquiv`, `symmMinimalDFA_minimal_card` |
| `CanonicalForm.lean` | Section 3.1 Theorem 3 (`remarks`), Remarks (a)–(e), Corollary 4 (`minimum_length`), Theorem 5 (`expected`) | `TranspSym`, `TranspSymbolLt`, `TranspWordLt`, `exists_lt_equiv_of_snd_gt`, `exists_lt_equiv_of_snd_eq`, `symmCanonicalLanguage_iff_isCanonicalWord`, `canonical_length_le_of_isSwap_prod`, `minSwapLength`, `expected_minSwapLength` |
| `ProbabilisticGen.lean` | Section 3 Example (Figures 1–2, Step 3 reversal/inversion duality, Figure 7 `S_4` DPFA), Theorem 7 (`prob_thm`), Theorem 8 (`number_of_paths`), Corollary 9 (`final_probs`) | `DFAAcceptingPath`, `dfaAcceptingPathCount`, `dfaUniformDPFA`, `dfaUniformDPFA_wordProb`, `symmAcceptsFromStepEquiv`, `dfaAcceptingPathCount_symmMinimalDFA`, `symmDPFA`, `symmDPFA_wordProb`, `applyTranspSeq`, `symmDPFA_tsum_applyTranspSeq_eq`, `card_nerodeQuotient_s4FirstLanguage`, `card_nerodeQuotient_s4SecondLanguage` |
| `HardwareDesign.lean` | Section 1 Algorithms 1–2 (Fisher–Yates), Section 4 hardware ROM, Footnote 9, Figures 8–10, and line 940 counterexample | `fisherYatesDescPerm_bijective`, `fisherYatesDescPerm_uniform_prob`, `transpColOrderEquiv`, `romEntry`, `romEntry_cast_real_eq`, `romEntry_eq_closed`, `romEntry_s4_table`, `romComparator`, `indexEncoder`, `dpramSwap`, `hardwareStep`, `prob_indexEncoder_eq_some`, `prob_indexEncoder_eq_none`, `indexEncoderStrictGt_s4_counterexample` |
| `PerformanceAndComplexity.lean` | Section 5.1 (Figures 11–13), Section 5.2 (`\eqref{identitiy}`–`\eqref{l_max_LB}`, Figures 14–15, Footnote 14), Section 6 bounds, Appendix A (`Lemma 10`–`Theorem 15`) | `roundDecreasePercent`, `speedUpPercent`, `roundDecreasePercent_ge_five`, `speedUpPercent_ge_five`, `speedUpPercent_ge_one`, `speedUpPercent_thirtyTwo_lt_1095`, `speedUpPercent_ge_10946_of_le_thirtyTwo`, `speedUpPercent_ge_1095_of_le_thirtyOne`, `triangularRowChoiceEquivCanonicalWord`, `logb_gamma_factorial_gt`, `romBitCount_le`, `perm_lmax_gt_div_two_logb`, `perm_transp_lmax_gt_quarter`, `perm_sublinear_gamma_gt_rpow`, `fig14_seventeen_gamma_ge_twentyOne`, `fig14_ceil_and_two_discrepancy`, `transp_count_five_discrepancy`, `fig15_estimated_bound_not_sufficient` |
| `ShuffleIntegration.lean` | Section 3.1 Corollary 6 (`avg_length`) and Section 4 multi-round `hardwareStep` trajectory equivalence (Figure 10) | `summable_symmDPFA_wordProb_mul_length`, `symmDPFA_expected_word_length`, `hardwareRun`, `hardwareRunRam_eq_wordEval`, `hardwareRunRam_comp_applyTranspSeq`, `hardwareRunState_eq_none_at_n`, `hardwareRun_prob_word_eq_symmDPFA`, `hardwareRun_uniform_perm_prob` |

## Companion `PaperLib/` Modules

Paper-independent automata and probabilistic automata theory extracted into `PaperLib/Computability/Automata/`:

- [`Probabilistic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Automata/Probabilistic.lean): useful states and finite-language acyclicity on `DFA`, core `Automata.PFA` / `Automata.PFA.IsDPFA` structures, partial deterministic evaluation (`evalOpt`, `detPrefixProd`, `detWordWeight`), path probabilities, valid paths, useful states, and consistency.
- [`ProbabilisticConsistency.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Automata/ProbabilisticConsistency.lean): word-probability evaluation for `Automata.PFA.ofDet`, subprobability summability (`∑' x, A.wordProb x ≤ 1`), Vidal et al.'s useful-state consistency theorem (`isConsistent_of_forall_isUseful`), and sharp consistent/inconsistent two-state witnesses.
- Reuses existing `PaperLib.Computability.Automata.MyhillNerode` for Nerode congruence quotients and minimal DFA state-count bounds.
