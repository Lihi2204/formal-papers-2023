# Formalization of *Semi-Quantitative Group Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below pertain strictly to the compiled text of Nambiar et al., *Semi-Quantitative Group Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads*, `arXiv:2307.16352v2`.

---

### 1. Double-Pooling Expected Test Count Under Random Permutations

- **Source location**: Supplementary Information, Subsection *Analysis of GT models*, `arXiv:2307.16352v2`.
- **Note**: The text states that whether double-pooling is implemented via two random permutations of the $n$ individuals or via a 2D array of wells, the expected number of tests per individual equals
  $$\mathbb{E}[T/n] = \frac{2}{g} + p + (1 - p)\left(1 - (1 - p)^{g - 1}\right)^2.$$
  When the two partitions are orthogonal—meaning every group from the first round intersects every group from the second round in at most one individual, as in a 2D array—the two events that an uninfected individual's two pools contain at least one infected partner depend on disjoint sets of individuals, so the identity holds with exact equality. However, when the two partitions are drawn as independent uniform random permutations on a finite population of size $n = m g$ with $g \ge 2$ and $0 < p < 1$, the two pools containing a given individual can share additional members (for example, when $n = 4$, $g = 2$, and $p = 1/2$, the two partitions coincide with probability $1/3$). By Harris's correlation inequality, the exact finite-population expectation averaged over all pairs of permutations is strictly greater than $\frac{2}{g} + p + (1 - p)(1 - (1 - p)^{g - 1})^2$, converging to it only asymptotically as $n \to \infty$.
- **Lean counterexample & amended statements**:
  - Counterexample at $n = 4$ ($m = 2$, $g = 2$) and $p = 1/2$: [`Papers.arxiv_2307_16352.doublePool_perm_counterexample`](Papers/arxiv_2307_16352/ExpectedTests.lean#L649) proves that the exact uniform average over `Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` of the expected tests per individual is `5 / 3`, whereas `2 / 2 + 1 / 2 + (1 - 1 / 2) * (1 - (1 - 1 / 2) ^ (2 - 1)) ^ 2 = 13 / 8 ≠ 5 / 3`.
  - Exact orthogonal equality & grid instantiation: [`Papers.arxiv_2307_16352.doublePool_expectedTests_of_orthogonal`](Papers/arxiv_2307_16352/ExpectedTests.lean#L277) proves exact equality whenever `IsOrthogonalPartitionPair π₁ π₂`, instantiated on $g \times g$ grids by [`Papers.arxiv_2307_16352.exists_isOrthogonalPartitionPair_square`](Papers/arxiv_2307_16352/ExpectedTests.lean#L343).
  - Universal lower bound & strict permutation excess: [`Papers.arxiv_2307_16352.doublePool_expectedTests_ge`](Papers/arxiv_2307_16352/ExpectedTests.lean#L415) proves that the orthogonal formula is a universal lower bound for every pair of partitions, and [`Papers.arxiv_2307_16352.doublePool_expectedTests_perm_avg_gt`](Papers/arxiv_2307_16352/ExpectedTests.lean#L489) proves strict inequality for the uniform permutation average whenever `1 ≤ m`, `2 ≤ g`, and `p ∈ Set.Ioo 0 1`.

---

### 2. Per-Individual Normalization in Variable-Viral-Load Single-Pooling

- **Source location**: Supplementary Information, Subsection *Probabilistic SQGT with variable viral load*, Equations (8) and (9) (`\label{eq:expsqgt}` and `\label{eq:expSQGTviral}`), `arXiv:2307.16352v2`.
- **Note**: In Stage 2 of the variable-viral-load single-pooling protocol, each pool $\gamma_i$ of size $g$ that receives score $1$ (an event of probability $p_1 = g \cdot p_{i1}(1 - p)^{g - 1}$) is resolved using $\lceil \log_2 g \rceil$ nonadaptive tests across the entire pool of $g$ individuals, contributing $\lceil \log_2 g \rceil / g$ tests per individual. Equations (8) and (9) normalize the Stage-1 test ($1 \mapsto 1/g$) and score-$2$ Stage-2 tests ($g \mapsto 1$) by $1/g$, but omit the $1/g$ factor on $p_1 \lceil \log_2 g \rceil$, writing
  $$\frac{1}{g} + g \cdot p_{i1}(1 - p)^{g - 1}\lceil \log_2 g \rceil + 1 - g \cdot p_{i1}(1 - p)^{g - 1} - (1 - p)^g$$
  instead of
  $$\frac{1}{g} + p_{i1}(1 - p)^{g - 1}\lceil \log_2 g \rceil + 1 - g \cdot p_{i1}(1 - p)^{g - 1} - (1 - p)^g.$$
- **Lean counterexample & amended statements**:
  - Counterexample at $g = 2$, $p_{i1} = 1/2$, $p_{i2} = 0$: [`Papers.arxiv_2307_16352.variableLoad_eq_counterexample`](Papers/arxiv_2307_16352/ExpectedTests.lean#L929) proves that the true per-individual expected test count [`Papers.arxiv_2307_16352.variableLoadExpectedTestsPerIndiv`](Papers/arxiv_2307_16352/Defs.lean#L1161) evaluates to `1`, whereas the unnormalized expression evaluates to `5 / 4 ≠ 1`.
  - Exact normalized closed form & $\lceil \log_2 g \rceil$ pool scheme: [`Papers.arxiv_2307_16352.variableLoadExpectedTestsPerIndiv_eq`](Papers/arxiv_2307_16352/Defs.lean#L1178) establishes the normalized closed form, and [`Papers.arxiv_2307_16352.binaryIndexScheme_unique_decode`](Papers/arxiv_2307_16352/ExpectedTests.lean#L867) verifies that `Nat.clog 2 g` binary-index tests uniquely identify any single infected member of a pool of size $g \ge 1$.

---

### 3. Boundary Hypothesis and Proof Details in Theorem 1

- **Source location**: Supplementary Information, Subsection *Lower bounds for nonadaptive probabilistic SQGT*, Theorem 1 and its proof, `arXiv:2307.16352v2`.
- **Discrepancies**:
  1. **Boundary $p = 1$**: Theorem 1 assumes only $p > 0$ without explicitly excluding $p = 1$ (unlike the preceding subsection, which states $p < 1$). When $p = 1$, every individual is infected with probability $1$, so for $n \ge 1$ and $m \ge 1$ a $0$-test scheme ($T = 0 < n/m$) whose decoder outputs all-infected achieves error probability $0 < \epsilon(m, 1)$ for every $\epsilon(m, 1) > 0$ (and in the proof's formula $\epsilon(m, p) = \min(p, 1 - p) \cdot 2^{L^\star}$, the prefactor $\min(p, 1 - p)$ vanishes at $p = 1$).
  2. **Single-pass vs. iterative pool peeling**: The proof removes all tests of cardinality $\le m$ together with their participants in a single step and states that every remaining test then has at least $m + 1$ participants. Removing participants of small tests can reduce the remaining cardinality of another test to $\le m$, so iterative peeling is required to reach the invariant that all surviving tests have at least $m + 1$ surviving participants.
  3. **Asymptotic limit of $w \log_2 \Pr[B(w - 1, p) \ge m]$**: The proof states $\lim_{w \to \infty} w \log_2 \Pr[B(w - 1, p) \ge m] = 1$. Since $\Pr[B(w - 1, p) \ge m] \le 1$, each term is nonpositive and the limit is $0$; convergence to $0$ nevertheless implies that the sequence is bounded from below by a finite constant $L^\star \le 0$, so the conclusion of Theorem 1 holds for all $m \ge 1$ and $0 < p < 1$.
- **Lean counterexamples & amended theorem**:
  - Boundary counterexample at $p = 1$: [`Papers.arxiv_2307_16352.nonadaptive_sqgt_counterexample_at_one`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L878) constructs a `0`-test scheme on `n = 1`, `m = 1` with `schemeErrorProb S 1 = 0`.
  - Single-pass peeling counterexample: [`Papers.arxiv_2307_16352.single_pass_peel_counterexample`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L900) exhibits a `3`-individual, `2`-test scheme (`m = 1`, `pools 0 = {0}`, `pools 1 = {0, 1}`) where single-pass removal leaves test `1` with remaining cardinality `1 ≤ 1`.
  - Amended theorem, iterative peeling & asymptotic limit: [`Papers.arxiv_2307_16352.peelSmallPools`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L302) formalizes iterative peeling, [`Papers.arxiv_2307_16352.tendsto_mul_logb_binomTail`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L681) proves convergence of $w \log_2 \Pr[B(w - 1, p) \ge m]$ to `0` (with refutation of limit `1` in [`Papers.arxiv_2307_16352.not_tendsto_mul_logb_binomTail_one`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L739)), [`Papers.arxiv_2307_16352.exists_uniform_log_binomTail_bound`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L589) establishes the uniform lower bound `L_star ≤ 0`, and [`Papers.arxiv_2307_16352.nonadaptive_sqgt_lower_bound`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean#L860) proves Theorem 1 for all `1 ≤ m` and `0 < p < 1`.

## Source & Attribution

- **Title**: *Semi-Quantitative Group Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads*
- **Author(s)**: Ananthan Nambiar, Chao Pan, Vishal Rana, Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic
- **Copyright**: Copyright © 2023 Ananthan Nambiar, Chao Pan, Vishal Rana, Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16352 (`arXiv:2307.16352v2`); arXiv q-bio.QM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory formalizes the mathematical models, testing protocols, probabilistic expectations, asymptotic limits, and converse lower bounds of Nambiar et al. (`arXiv:2307.16352v2`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms. Empirical Monte Carlo experiments and fits on the Israeli SARS-CoV-2 dataset reported in the paper's figures and case-study prose are outside the scope of deductive formalization.

### Module-to-Section Correspondence

| Module | Paper Section (`arXiv:2307.16352v2`) | Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2307_16352/Defs.lean) | Main Text & Supplementary Information | Three-bin $Ct$ quantization (`quantizeCt`), permuted group partitions (`permGroup`), two-stage & relaxed SQGT, Dorfman and double-pooling protocols, Hwang dilution TPRs, linear-log $Ct$ calibration, logistic FNR, variable-load model, and `NonadaptiveSQGTScheme`. |
| [`ProtocolAndModels.lean`](Papers/arxiv_2307_16352/ProtocolAndModels.lean) | Main Text (*Algorithms and Results*, *Methods*) | Quantization trichotomy and antitonicity, zero-FNR equivalence between relaxed SQGT and binary double pooling, zero-false-negative guarantees, concrete two-permutation SQGT witness (`sqgt_concrete_witness`), Hwang TPR bounds and full-dilution limit, $M \log_{10}(g)$ dilution threshold compensation (`groupCt_single_lt_iff`), and logistic FNR symmetry, strict monotonicity, and limits. |
| [`ExpectedTests.lean`](Papers/arxiv_2307_16352/ExpectedTests.lean) | Supplementary Information (*Analysis of GT models*, *Probabilistic SQGT with variable viral load*, *Extension of Hwang's model to SQGT*) | Exact Dorfman expected test count (`dorfman_expectedTests`), exact orthogonal double-pooling expected test count (`doublePool_expectedTests_of_orthogonal`), explicit square-grid orthogonal partitions (`exists_isOrthogonalPartitionPair_square`), Harris correlation lower bound (`doublePool_expectedTests_ge`) and strict excess for random permutations (`doublePool_expectedTests_perm_avg_gt`, `doublePool_perm_counterexample`), zero-error $\lceil \log_2 g \rceil$-test binary-index decoding (`binaryIndexScheme_unique_decode`), variable-load normalization counterexample (`variableLoad_eq_counterexample`), and Hwang $TPR_1$ / $TPR_2$ limits, conditional infection expectations (`hwangCondInfectionsGeTwo_eq_ratio`), and binomial expected-cost derivation (`hwangSQGTExpectedCost_eq_binom_sum`, `hwangSQGTExpectedCost_zero_dilution`). |
| [`NonadaptiveLowerBound.lean`](Papers/arxiv_2307_16352/NonadaptiveLowerBound.lean) | Supplementary Information (*Lower bounds for nonadaptive probabilistic SQGT*, Theorem 1) | Disguised-individual error bound (`disguised_error_lower_bound`), iterative pool peeling (`peelSmallPools`), binomial tail limit `0` (`tendsto_mul_logb_binomTail`, refuting limit `1` via `not_tendsto_mul_logb_binomTail_one`) and uniform log bound (`exists_uniform_log_binomTail_bound`), FKG/Harris converse lower bound requiring $\ge n/m$ tests (`nonadaptive_sqgt_lower_bound`), and boundary/peeling counterexamples (`nonadaptive_sqgt_counterexample_at_one`, `single_pass_peel_counterexample`). |

See `## Formalization Notes` for statement discrepancies identified during formalization along with their Lean counterexamples and amended statements.
