# Triple Birthday Matches in the Senate (`arXiv:2302.09643v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rick Durrett's paper *Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`). All theorems and supporting lemmas are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical uniform sample spaces `ProbabilityTheory.uniformOn Set.univ` over `ι → κ` and `Fin n → Fin d`.

## Formalization Notes

The following notes record typographical and numerical discrepancies and boundary clarifications between the compiled preprint (`SenateBD.tex`, `arXiv:2302.09643v1`, lines 1–409) and the formalized Lean 4 statements in `Papers/arxiv_2302_09643/`.

1. **Base typo in independent-pairs comparison (`SenateBD.tex`, Section 1, line 127)**:
   - **Preprint statement**: Prints `(354/365)^{\binom{100}{2}} = 1.265 \times 10^{-6}` when comparing the exact no-collision probability against `(364/365)^{\binom{100}{2}}` (note `(354/365)^{4950} \approx 1.646 \times 10^{-66}`, whereas `(364/365)^{4950} \approx 1.26523 \times 10^{-6}`).
   - **Formalization**: Uses `(d - 1) / d` (`364 / 365`) in `prob_pairMatchEvent`, `prob_all_fibers_le_one_fin`, `witness_senate_no_collision`, `witness_pairwise_vs_three_way_pairMatch`, and `senate_no_collision_numerical`.

2. **Inequality direction for overlapping triple events (`SenateBD.tex`, Section 1, line 140)**:
   - **Preprint statement**: Writes `P(A_{1,2,3} \cap A_{2,3,4}) = \frac{1}{(365)^3} < \frac{1}{(365)^4} = P(A_{1,2,3}) \cdot P(A_{2,3,4})`.
   - **Note**: Because `365^3 < 365^4`, the fractions satisfy `1 / 365^4 < 1 / 365^3` (strictly greater, reflecting positive correlation of overlapping triples).
   - **Formalization**: `prob_inter_tripleMatchEvent_gt_mul` and `witness_tripleMatch_positive_correlation` prove `1 / (d : ℝ) ^ 4 < 1 / (d : ℝ) ^ 3` for all `2 ≤ d`, and `not_prob_inter_tripleMatchEvent_lt_mul` explicitly proves the negation of the printed `<` inequality.

3. **Missing tail factors and `365` vs `364` denominators in Section 1 conditional day probabilities (`SenateBD.tex`, Section 1, lines 150–151)**:
   - **Preprint statement**: Prints `P(B^2_1) = 0.037155`, `P(B^2_2 | B^2_1) = 0.035676`, `P(B^3_1) = 0.003325`, and `P(B^3_2 | B^3_1) = 0.003032`.
   - **Note**: Those four printed decimals equal `\binom{100}{2} / 365^2 \approx 0.0371552`, `\binom{98}{2} / 365^2 \approx 0.0356765`, `\binom{100}{3} / 365^3 \approx 0.0033253`, and `\binom{97}{3} / 365^3 \approx 0.0030321`, replacing the conditional `364` denominators with `365` and omitting the tail factors `(364/365)^{98}`, `(363/364)^{96}`, `(364/365)^{97}`, and `(363/364)^{94}` respectively (whereas Section 2.2 line 248 later computes the exact `P(B^2_1) = \binom{100}{2} (1/365)^2 (364/365)^{98} \approx 0.028396`). The exact probabilities are `P(B^2_1) \approx 0.028396`, `P(B^2_2 | B^2_1) \approx 0.027547 < P(B^2_1)`, `P(B^3_1) \approx 0.002548`, and `P(B^3_2 | B^3_1) \approx 0.002360 < P(B^3_1)`.
   - **Formalization**: `prob_exactDayMatchEvent`, `cond_prob_exactDayMatchEvent`, `witness_senate_day_multiplicity_dependence`, and `senate_day_multiplicity_numerical` formalize the exact formulas, verify the strict conditional decreases `P(B^r_{b₂} | B^r_{b₁}) < P(B^r_{b₁})`, and prove exact decimal enclosures for all four quantities on `(n = 100, d = 365)`.

4. **Dummy index and un-substituted parameters in `q_k(n, d)` (`SenateBD.tex`, Section 2.1, lines 209 and 231–232)**:
   - **Preprint statement**: Line 209 writes `\prod_{k=0}^{k-1} \binom{100-3j}{3}` (reusing `k` as the dummy variable instead of `j`), and lines 231–232 write `q_k(n, d) = \frac{1}{k!} \prod_{k=0}^{k-1} \binom{n-3j}{3} \cdot \frac{P_{d,k} \cdot (d-k)^{100-3k}}{(365)^{100}}` with `100` and `365` left in place of `n` and `d`.
   - **Formalization**: `tripleIncExcTerm n d k` formalizes the intended general formula `(1 / k!) * (∏_{j=0}^{k-1} C(n - 3j, 3)) * P_{d,k} * (d - k)^{n - 3k} / d^n`, proved equal to the `k`-fold disjoint-triple sum in `sum_prob_iInter_exactSubsetMatchEvent_three`.

5. **Numerical and sign discrepancies in the Section 2.1 Bonferroni table (`SenateBD.tex`, Section 2.1, lines 219 and 223–224)**:
   - **Preprint statement**: Line 219 prints `u_1 = q_1 = 0.931045` (whereas line 178 and line 364 give `q_1 = 0.930145`); line 223 prints `u_3 = v_2 + q_5 = 0.614261`; line 224 prints `v_3 = u_3 - q_6 = 0.614004`.
   - **Note**: With `v_2 \approx 0.616810`, `q_5 \approx 0.002548`, and `q_6 \approx 0.000258`, the true values are `u_1 = q_1 \approx 0.930145`, `u_3 = v_2 + q_5 \approx 0.619358`, and `v_3 = u_3 - q_6 \approx 0.619100` (the table computed `v_2 - q_5 \approx 0.614262` and propagated that sign discrepancy to `v_3`).
   - **Formalization**: `bonferroniUpper`, `bonferroniLower`, `bonferroniUpper_succ`, `bonferroniLower_succ`, `senate_bonferroni_bracket`, and `senate_bonferroni_table_numerical` formalize the true alternating sums, prove `v_1(100, 365) ≤ v_m(100, 365) ≤ ℙ(T ≥ 1) ≤ u_m(100, 365) ≤ u_1(100, 365)` for all `m ≥ 1`, and verify exact 6-digit enclosures for `q_1..q_6`, `u_1..u_3`, `v_1..v_3`, and `0.619119 < ℙ(T ≥ 1) < 0.619121`.

6. **Factor of `2` in ordered vs. unordered pair sum for `𝔼[D(D - 1)]` (`SenateBD.tex`, Section 2.2, line 253)**:
   - **Preprint statement**: Writes `ED(D-1) = \sum_{j < k} P(C_j \cap C_k) = \binom{100}{2} \frac{1}{365} \binom{98}{2} \frac{364}{365} \frac{1}{365} (\frac{363}{365})^{96}`.
   - **Note**: Since `D = \sum_j \mathbf{1}_{C_j}`, expanding `D(D-1) = \sum_{j \neq k} \mathbf{1}_{C_j \cap C_k} = 2 \sum_{j < k} \mathbf{1}_{C_j \cap C_k}` carries a factor of `2` in front of the lexicographically ordered sum `\sum_{j < k} P(C_j \cap C_k)`, which cancels the `\frac{1}{2}` from unordered pairs and yields the exact right-hand side of lines 254–257.
   - **Formalization**: `integral_exactMatchCount_two_mul_sub_one` proves the exact right-hand-side identity, and `senate_double_moments_numerical` verifies `𝔼[D] ∈ (10.3644, 10.3645)`, `𝔼[D(D-1)] / 𝔼[D] ∈ (10.0269, 10.0270)`, `𝔼[D(D-1)] ∈ (103.924, 103.925)`, and `(𝔼[D])^2 ∈ (107.422, 107.423)`.

7. **Small-parameter boundary `(n, d) = (4, 2)` for strict underdispersion `𝔼[D(D - 1)] < (𝔼[D])^2` (`SenateBD.tex`, Section 2.2, line 257)**:
   - **Preprint statement**: Notes `ED(D-1) < (ED)^2` for the Senate parameters `(n = 100, d = 365)`.
   - **Boundary note**: For general `(n, d)` with `2 ≤ d` and `4 ≤ n`, the strict inequality holds everywhere except at `(n, d) = (4, 2)`, where `𝔼[D] = \binom{4}{2} \frac{1}{2} (\frac{1}{2})^2 = \frac{3}{4}` while `𝔼[D(D-1)] = \frac{3}{4} > \frac{9}{16} = (𝔼[D])^2` (as `D ∈ \{0, 2\}` takes value `2` with probability `3/8` and `0` with probability `5/8`).
   - **Formalization**: `integral_exactMatchCount_two_mul_sub_one_lt_sq` and `variance_exactMatchCount_two_lt_integral` include the exact non-degeneracy hypothesis `(d, n) ≠ (2, 4)` (satisfied at `(365, 100)` in `senate_double_underdispersion`), and `counterexample_double_underdispersion_fin4_fin2` proves `(3 / 4)^2 < 3 / 4` at `(n = 4, d = 2)`.

8. **Event summed by `∑_k p_k(n, d)` and Poisson ratio factor (`SenateBD.tex`, Section 2.2, lines 289–295)**:
   - **Preprint statement**: Line 289 writes "If `p_k` was `\alpha` times the Poisson(`\lambda`) distribution (recall that `\sum_k p_k = P(T=0)`) then we would have `p_k = \lambda p_{k-1}` so `p_k / P(T=0)` is not a Poisson distribution", and line 295 compares `\sum_k p_k = 0.354135` to `1 - 0.6549` (transposing `1 - 0.6459 = 0.3541`).
   - **Clarification**: First, for `p_k = \alpha e^{-\lambda} \lambda^k / k!`, the ratio is `p_k = (\lambda / k) p_{k-1}` rather than `\lambda p_{k-1}`, and `p_k` is nevertheless non-Poissonian (`not_proportional_poisson_hockingSchwetmanProb`, `witness_senate_hockingSchwetman_non_poisson`). Second, line 261 defines `p_k` as the probability of `k` double birthdays and **no triple or higher** coincidences (`∀ b, |f⁻¹(b)| ≤ 2`), whose sum is `ℙ(∀ b, |f⁻¹(b)| ≤ 2) ∈ (0.354135, 0.354136)` (`sum_hockingSchwetmanProb_eq_prob_max_mult_le_two`, `senate_hockingSchwetman_numerical`, matching `1 - ℙ(∃ b, 3 ≤ |f⁻¹(b)|)` verified in `senate_at_least_three_numerical`), whereas for all `n ≥ 4` and `d ≥ 1` configurations with quadruple (or higher) matches and no triple match belong to `{T = 0}` (`sum_hockingSchwetmanProb_le_exactTripleProb_zero`, `sum_hockingSchwetmanProb_eq_exactTripleProb_zero_of_le_three`, `sum_hockingSchwetmanProb_lt_exactTripleProb_zero`, with `τ_0(100, 365) ∈ (0.380879, 0.380881)`, and on `Fin 4 → Fin 6` `∑_{k=0}^2 p_k(4, 6) = 65/72 < 49/54 = τ_0(4, 6)` proved in `exact_tripleProb_zero_checks` and `witness_quadruple_match_no_triple_fin4_fin6`).

9. **Dummy index, notation, and `q_5` table exponent in Section 2.3 (`SenateBD.tex`, Section 2.3, lines 309, 323, 368)**:
   - **Preprint statement**: Line 309 prints `\prod_{i=1}^{r-1} n_i! (j!)^{n_j}` using `j` in place of `i`; line 323 prints `P(G+r)` for `P(G_r)`; line 368 prints `q_5 = 2.548 \times 10^{-4}` in the Senate table.
   - **Formalization**: `mckinneyProfileProb` and `prob_occupancyProfile_eq_mckinney` use the consistent index `i`; `prob_exists_r_match_eq_one_sub_sum_mckinney` formalizes `P(G_r) = 1 - P(G_r^c)`; and `q_5(100, 365) ∈ (2.54803 × 10^{-3}, 2.54805 × 10^{-3})` (`senate_tripleIncExcTerm_numerical`, matching `0.001364 < τ_5(100, 365) < 0.001365` in `senate_triple_distribution_table_numerical`).

10. **Printed value at `r = 4, n = 186` in McKinney's threshold table (`SenateBD.tex`, Section 2.3, lines 326–331)**:
    - **Preprint statement**: Line 329 prints `r = 4, n = 186: 0.4758` and `n = 187: 0.5033` (repeating `0.4758` from line 327 for `r = 2, n = 22`, alongside small rounding differences for `r = 2, 3, 4`).
    - **Note**: Under exact uniform birthdays on `365` days, the probabilities of an `r`-fold match are `0.475695` (`r = 2, n = 22`), `0.507297` (`r = 2, n = 23`), `0.499455` (`r = 3, n = 87`), `0.511065` (`r = 3, n = 88`), `0.495826` (`r = 4, n = 186`, still strictly below `1/2`), and `0.502685` (`r = 4, n = 187`).
    - **Formalization**: `senate_mckinney_table_numerical` (`McKinneyNumerical.lean`) establishes rigorous decimal enclosures for all six `(r, n)` entries in McKinney's table.

11. **Propagation of the `v_3` sign discrepancy into Section 2.3 `τ_0..τ_5` calculations (`SenateBD.tex`, Section 2.3, lines 337, 360–370)**:
    - **Preprint statement**: Lines 337 and 363 print `τ_0(100, 365) = 0.386` (from `1 - 0.614004`, propagating the line 224 value `v_3 = 0.614004`), and lines 364–368 compute `1 - τ_0(100 - 3k, 365 - k)` and `τ_k(100, 365)` using that approximation (`0.38325, 0.17672, 0.049843, 0.009656, 0.001365`), whereas the Monte Carlo simulation column reports `0.380921, 0.381977, 0.176321, 0.049634, 0.009604, 0.001375`.
    - **Note**: Evaluating fourth-order Bonferroni bounds on the true alternating sums gives `τ_0(100, 365) ∈ (0.380879, 0.380881)`, `τ_1 ∈ (0.381911, 0.381915)`, `τ_2 ∈ (0.176255, 0.176257)`, `τ_3 ∈ (0.049777, 0.049778)`, `τ_4 ∈ (0.009648, 0.009650)`, and `τ_5 ∈ (0.001364, 0.001365)`, matching the simulation column.
    - **Formalization**: `senate_triple_distribution_table_numerical` (`McKinneyNumerical.lean`) verifies exact decimal intervals for all six `τ_k(100, 365)` values and the five `1 - τ_0(100 - 3k, 365 - k)` entries.

## Source & Attribution

- **Title**: *Triple birthday matches in the Senate: Lies, damned lies and chatGPT*
- **Author(s)**: Rick Durrett
- **Copyright**: Copyright © 2023 Rick Durrett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09643 (`arXiv:2302.09643v1`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, identity, inequality, and recursion from the compiled source (`SenateBD.tex`, `arXiv:2302.09643v1`, lines 1–409) is formalized inside `namespace Papers.arxiv_2302_09643`:

1. **Coincidence independence and conditional day occupancies (Section 1)**:
   - Pairwise independence of distinct pair-match events $A_{i,j} = \{f(i) = f(j)\}$ (`indepSet_pairMatchEvent`, `indepSet_pairMatchEvent_fin`), contrasted with the failure of three-way mutual independence (`not_iIndepSet_pairMatchEvent_triangle`).
   - Exact non-collision probability $P_{d, n} / d^n$ (`prob_all_fibers_le_one`, `prob_all_fibers_le_one_fin`, `witness_senate_no_collision`, `senate_no_collision_numerical`).
   - Strict positive correlation of overlapping triple-match events $P(A_{i_1,i_2,i_3} \cap A_{i_2,i_3,i_4}) = 1/d^3 > 1/d^4 = P(A_{i_1,i_2,i_3}) P(A_{i_2,i_3,i_4})$ for $d \ge 2$ (`prob_inter_tripleMatchEvent_gt_mul`, `not_prob_inter_tripleMatchEvent_lt_mul`, `not_indepSet_tripleMatchEvent`).
   - Exact single-day `Binomial(n, 1/d)` multiplicity probabilities $P(B^r_{b_1})$ and conditional probabilities $P(B^r_{b_2} \mid B^r_{b_1})$ (`prob_exactDayMatchEvent`, `prob_exactDayMatchEvent_fin_eq_binomial`, `cond_prob_exactDayMatchEvent`), proving dependence of $B^r_{b_1}$ and $B^r_{b_2}$ (`not_indepSet_exactDayMatchEvent`, `witness_senate_day_multiplicity_dependence`, `senate_day_multiplicity_numerical`), plus the Poisson approximation checks (`senate_poisson_approx_numerical`, `senate_regmi_numerical`, `senate_at_least_three_numerical`).
2. **Inclusion–exclusion and Bonferroni bounds for triple birthdays (Section 2.1)**:
   - Exact $k$-fold disjoint-triple intersection sum $q_k(n, d)$ (`sum_prob_iInter_exactSubsetMatchEvent_three`) and first-moment identity $\mathbb{E}[T] = q_1(n, d)$ (`integral_exactMatchCount_three`).
   - Alternating inclusion–exclusion identity $\mathbb{P}(T \ge 1) = \sum_{k=1}^{\lfloor n/3 \rfloor} (-1)^{k-1} q_k(n, d)$ (`prob_pos_exactMatchCount_three_eq_alternating_sum`), complement bridge $\tau_0(n, d) = 1 - \mathbb{P}(T \ge 1)$ (`exactTripleProb_zero_eq_one_sub_prob_pos`), monotone Bonferroni lower and upper bounds $v_m(n, d) \le \mathbb{P}(T \ge 1) \le u_m(n, d)$ (`bonferroniLower_le_prob_pos_exactMatchCount_three`, `prob_pos_exactMatchCount_three_le_bonferroniUpper`, `bonferroniLower_mono`, `bonferroniUpper_anti`), and exact decimal enclosures for $q_1..q_6$, $u_1..u_3$, $v_1..v_3$, and $\mathbb{P}(T \ge 1)$ (`senate_tripleIncExcTerm_numerical`, `senate_bonferroni_table_numerical`).
3. **Double-birthday moments, underdispersion, and Hocking–Schwetman distribution (Section 2.2)**:
   - Exact first moment $\mathbb{E}[D] = d \cdot P(B^2_b)$ (`integral_exactMatchCount_two`, `integral_exactMatchCount_two_eq_mul_day_prob`) and second factorial moment $\mathbb{E}[D(D-1)]$ (`integral_exactMatchCount_two_mul_sub_one`), strict underdispersion $\mathbb{E}[D(D-1)] < (\mathbb{E}[D])^2$ and $\mathrm{Var}(D) < \mathbb{E}[D]$ (`integral_exactMatchCount_two_mul_sub_one_lt_sq`, `variance_exactMatchCount_two_lt_integral`, plus the sharp $(n = 4, d = 2)$ boundary counterexample `counterexample_double_underdispersion_fin4_fin2`), and decimal moment enclosures (`senate_double_moments_numerical`).
   - Hocking–Schwetman exact probability $p_k(n, d)$ of $k$ double birthdays and no triple or higher matches (`prob_exactMatchCount_two_and_no_triple_or_more`), its one-step recurrence (`hockingSchwetmanProb_succ`, `hockingSchwetmanProb_succ_of_sub_lt`), non-Poissonianity (`not_proportional_poisson_hockingSchwetmanProb`), total probability identity (`sum_hockingSchwetmanProb_eq_prob_max_mult_le_two`), conditional expectation (`cond_integral_exactMatchCount_two_given_max_mult_le_two`), sharp separation from $\tau_0(n, d)$ (`sum_hockingSchwetmanProb_le_exactTripleProb_zero`, `sum_hockingSchwetmanProb_eq_exactTripleProb_zero_of_le_three`, `sum_hockingSchwetmanProb_lt_exactTripleProb_zero`), and exact decimal sum/expectation enclosures (`senate_hockingSchwetman_numerical`).
4. **McKinney occupancy profiles and exact triple-birthday distribution (Section 2.3)**:
   - McKinney's occupancy-profile formula $P_n(n_1, \ldots, n_{r-1})$ (`prob_occupancyProfile_eq_mckinney`), partition sums (`prob_no_r_match_eq_sum_mckinney`, `prob_exists_r_match_eq_one_sub_sum_mckinney`), and decimal verification of McKinney's $(r, n)$ table (`senate_mckinney_table_numerical`).
   - Exact support characterization of $\tau_k(n, d)$ (`exactTripleProb_pos_iff`, `exactTripleProb_eq_zero_iff`), Durrett's exact recursion $\tau_k(n, d) = q_k(n, d) \cdot \tau_0(n - 3k, d - k)$ (`exactTripleProb_eq_tripleIncExcTerm_mul_zero`), explicit specializations for $k = 1, 2, 3, 4$, Senate recurrence and Bonferroni enclosure formulas (`exactTripleProb_senate_recurrence_table_formulas`, `exactTripleProb_bonferroni_bracket`), total probability sum $\sum_{k=0}^{\lfloor n/3 \rfloor} \tau_k(n, d) = 1$ (`sum_exactTripleProb_eq_one`), and decimal verification of the Section 2.3 $\tau_0..\tau_5$ table (`senate_triple_distribution_table_numerical`).

Empirical Monte Carlo plots (`pkfig2.pdf`, Figure 1) are outside deterministic probability claims; all numerical tables and constants in `SenateBD.tex` are verified via rigorous rational and decimal-interval enclosures in `SenateNumerical.lean` and `McKinneyNumerical.lean`; see [Formalization Notes](#formalization-notes) for typographical and numerical discrepancies in `arXiv:2302.09643v1`.

## Module Guide

- `Papers/arxiv_2302_09643/Defs.lean`: Core sample-space events, exact multiplicity counts, and closed-form probability expressions.
- `Papers/arxiv_2302_09643/Independence.lean`: Section 1 pairwise vs. mutual independence, triple correlation, and conditional day probabilities.
- `Papers/arxiv_2302_09643/TripleBonferroni.lean`: Section 2.1 inclusion–exclusion formula $q_k(n, d)$, $\mathbb{E}[T]$, and Bonferroni bounds.
- `Papers/arxiv_2302_09643/DoubleBirthdays.lean`: Section 2.2 double-birthday factorial moments, underdispersion, and Hocking–Schwetman distribution $p_k(n, d)$.
- `Papers/arxiv_2302_09643/TripleDistribution.lean`: Section 2.3 McKinney occupancy formula and exact triple-birthday recursion $\tau_k(n, d)$.
- `Papers/arxiv_2302_09643/SenateExamples.lean`: Concrete birthday witnesses on `Fin 100 → Fin 365`, `Fin 4 → Fin 2`, and `Fin 4 → Fin 6`, small-parameter exact rational evaluations, boundary counterexamples, and general $\sum p_k$ vs $\tau_0$ comparisons.
- `Papers/arxiv_2302_09643/SenateNumerical.lean`: Exact decimal-interval verifications for all Senate `(n = 100, d = 365)` calculations and tables in Sections 1, 2.1, and 2.2.
- `Papers/arxiv_2302_09643/McKinneyNumerical.lean`: Exact decimal-interval verifications for McKinney's `(r, n)` threshold table and the Section 2.3 Senate triple-birthday distribution table `τ_0..τ_5`.
- [Formalization Notes](#formalization-notes): Statement discrepancies and formalization notes relative to `arXiv:2302.09643v1`.
