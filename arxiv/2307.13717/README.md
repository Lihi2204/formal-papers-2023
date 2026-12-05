# Exploit the Leak: Understanding Risks in Biometric Matchers (`arXiv:2307.13717`)

Lean 4 formalization of Axel Durbet, Kevin Thiry-Atighehchi, Dorine Chagnon, and
Paul-Marie Grollemund, *"Exploit the Leak: Understanding Risks in Biometric Matchers"*
(`arXiv:2307.13717`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Exploit the Leak: Understanding Risks in Biometric Matchers*
- **Author(s)**: Axel Durbet, Kevin Thiry-Atighehchi, Dorine Chagnon, Paul-Marie Grollemund
- **Copyright**: Copyright © 2023 Axel Durbet, Kevin Thiry-Atighehchi, Dorine Chagnon, Paul-Marie Grollemund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.13717v1 (`arXiv:2307.13717v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical result in `main.tex`:

- All seven biometric-matcher leakage oracle models over the Hamming space
  `Fin n → Fin q` (`ℤ_q^n`), modeled as adaptive oracle computations in `Cslib.OracleComp`
  with exact worst-case query bounds (`Cslib.OracleComp.IsQueryBounded`).
- Section 3.1.1: optimal and Chvátal greedy covering-code attacks under minimal one-bit
  leakage, including the Hamming ball volume formula, `q`-ary entropy asymptotics
  `q^{n(1 - h_q(ρ)) + o(n)}`, and the sharp greedy cover bounds.
- Section 3.1.2: active attacks with leakage below the threshold — Theorems 1
  (`th-below-leak-dist`), 2 (`th-below-leak-pos`), and 3 (`th-below-leak-value-and-pos`).
- Section 3.1.3: active attacks with leakage below and above the threshold — Theorems 4
  (`th-both-minimal`, with sharp repair `2 * ε ≤ n` and counterexamples when `2 * ε > n`),
  5 (`th-both-dist-leak`), 6 (`th-both-pos-leak` plus the `ℤ_4^5` witness of Figure 2,
  `fig:reverse_master_mind`), and 7 (`th-both-pos-and-val-leak`).
- Section 3.2: passive accumulation attack — binary error decoding, soundness/completeness of
  passive accumulation, partial-recovery authentication, Example 3.2.1 (`ExampleAccuAtt`),
  a genuine i.i.d. product-measure formalization of the Weighted Coupon Collector Equations
  (1)–(2) (Berenbrink & Sauerwald, Lemma 3.2), Theorem 8 (`th-acc`) with an explicit
  intended-domain non-vacuity witness, the `⌈n / ε⌉` controlled fault attack, and
  Remark 3.2.1 with its sharp uniqueness characterization.

Three small boundary/constant discrepancies in the source preprint are documented with
compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes)
below.

## Module Structure

All declarations live in `namespace Papers.arxiv_2307_13717` and are re-exported by
`Papers/arxiv_2307_13717.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2307_13717/Defs.lean` | `Fin n → Fin q` with `hammingDist`, `errorPositions`, `errorDiff`, `reconstructFromDiff`, all seven leakage oracles (`minimalOracle`, `belowDistOracle`, `belowPosOracle`, `belowPosValOracle`, `bothDistOracle`, `bothPosOracle`, `bothPosValOracle`), `constSpec`, `runOracle`, and exhaustive prefix search `prefixCandidates` / `searchList`. |
| `Papers/arxiv_2307_13717/CoveringAttacks.lean` | Section 3.1.1 covering-code attacks (`coveringAttack`, `exists_optimal_covering_attack`, `optimal_covering_asymptotic`), Chvátal greedy covering (`greedyBallCover`, `length_greedyBallCover_le_harmonic`, `length_greedyBallCover_le_log`, `greedy_covering_attack_spec`, `greedy_covering_asymptotic`), and counterexamples to the prose `H(n)` / `ln(n) + 1` bounds. |
| `Papers/arxiv_2307_13717/BelowThresholdAttacks.lean` | Section 3.1.2 active attacks: Theorem 1 (`belowDistAttack`, `theorem_below_leak_dist`, `theorem_below_leak_dist_bigO`), Theorem 2 (`belowPosAttack`, `theorem_below_leak_pos`, `theorem_below_leak_pos_bigO`), and Theorem 3 (`belowPosValAttack`, `theorem_below_leak_value_and_pos`, `theorem_below_leak_value_and_pos_bigO`). |
| `Papers/arxiv_2307_13717/BothThresholdAttacks.lean` | Section 3.1.3 active attacks: Theorem 4 (`centerSearchAttack`, `bothMinimalAttack`, `theorem_both_minimal`, `theorem_both_minimal_bigO`, plus `theorem_both_minimal_impossible_of_le`, `theorem_both_minimal_lower_bound_pred`, `theorem_both_minimal_bigO_counterexample`), Theorem 5 (`bothDistAttack`, `theorem_both_dist_leak`, `theorem_both_dist_leak_bigO`), Theorem 6 (`bothPosAttack`, `theorem_both_pos_leak`, `theorem_both_pos_leak_bigO`, `figure_reverse_mastermind_witness`), and Theorem 7 (`bothPosValAttack`, `theorem_both_pos_and_val_leak`, `theorem_both_pos_and_val_leak_bigO`). |
| `Papers/arxiv_2307_13717/AccumulationAttack.lean` | Section 3.2 passive accumulation attack (`accumulate`, `accumulate_sound`, `accumulate_eq_some_of_all_revealed`, `accumulate_eq_some_at_collectionTime`, `partial_recovery_authenticates`), Example 3.2.1 (`example_accumulation_attack`), Weighted Coupon Collector Equations (1)–(2) (`iidMeasure`, `collectionTime`, `expectedCollectionTime`, `weighted_coupon_collector_upper_ennreal`, `weighted_coupon_collector_bounds`, `multi_coupon_expected_le`), Theorem 8 (`theorem_accumulation_attack`, `theorem_accumulation_attack_bigO`, `singleBitErrorPMF`, `theorem_accumulation_attack_nonvacuous`), controlled fault attack (`controlled_fault_attack`), and Remark 3.2.1 (`remark_nonbinary_two_mul_impossible`, `remark_nonbinary_upper_unique`, `remark_nonbinary_unique_iff`). |

## Upstream Libraries Reused

- **`Mathlib`**: `hammingDist` (`Mathlib.InformationTheory.Hamming`), harmonic numbers and
  `harmonic_le_one_add_log` (`Mathlib.NumberTheory.Harmonic.{Defs,Bounds}`), `PMF` and
  `Measure.infinitePi` (`Mathlib.Probability.{ProbabilityMassFunction.Basic,ProductMeasure}`),
  and `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`).
- **`PaperLib` / `TauCeti`**: `TauCeti.hammingBall`, `TauCeti.hammingBallVolume`,
  `TauCeti.card_hammingBall` (`PaperLib.InformationTheory.Coding.SpherePacking`);
  `Real.qaryEntropyBase`, `TauCeti.minCoveringCard`,
  `TauCeti.tendsto_logb_minCoveringCard_div`, `TauCeti.tendsto_logb_hammingBallVolume_div`
  (`PaperLib.InformationTheory.Coding.CoveringRate`).
- **`CslibFrontier`**: `Cslib.OracleComp`, `Cslib.OracleComp.IsQueryBounded`,
  `Cslib.OracleComp.interpret` (`CslibFrontier.Languages.Probabilistic.{Basic,QueryCount}`);
  `Cslib.Algorithms.Lean.SetCover.greedy`, `greedy_covers`,
  `sum_greedy_le_harmonic_mul_fractional` (`CslibFrontier.Algorithms.Lean.SetCover.Greedy`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2307_13717` |
| :--- | :--- |
| §2.1–§2.2 Oracle models (`main.tex:215-261`) | `minimalOracle`, `belowDistOracle`, `belowPosOracle`, `belowPosValOracle`, `bothDistOracle`, `bothPosOracle`, `bothPosValOracle`, `runOracle` |
| §3.1.1 Ball volume & `q`-ary entropy (`main.tex:284`) | `card_hammingBall_eq_sum`, `qaryEntropy_formula` |
| §3.1.1 Unbounded optimal covering (`main.tex:280-285`) | `div_hammingBallVolume_le_minCoveringCard`, `exists_optimal_covering_attack`, `optimal_covering_asymptotic` |
| §3.1.1 Bounded greedy covering (`main.tex:287-291`) | `greedyBallCover`, `length_greedyBallCover_le_harmonic`, `length_greedyBallCover_le_log`, `greedy_covering_attack_spec`, `greedy_covering_asymptotic` *(see Note 2)* |
| Theorem 1 `th-below-leak-dist` (`main.tex:301-309`) | `belowDistAttack`, `theorem_below_leak_dist`, `theorem_below_leak_dist_bigO` |
| Theorem 2 `th-below-leak-pos` (`main.tex:313-320`) | `belowPosAttack`, `theorem_below_leak_pos`, `theorem_below_leak_pos_bigO` |
| Theorem 3 `th-below-leak-value-and-pos` (`main.tex:327-335`) | `belowPosValAttack`, `theorem_below_leak_value_and_pos`, `theorem_below_leak_value_and_pos_bigO` |
| Theorem 4 `th-both-minimal` (`main.tex:344-350`) | `centerSearchAttack`, `bothMinimalAttack`, `theorem_both_minimal`, `theorem_both_minimal_bigO` *(see Note 1)* |
| Theorem 5 `th-both-dist-leak` (`main.tex:354-361`) | `bothDistAttack`, `theorem_both_dist_leak`, `theorem_both_dist_leak_bigO` |
| Theorem 6 `th-both-pos-leak` (`main.tex:366-372`) & Fig. 2 (`main.tex:374-386`) | `bothPosAttack`, `theorem_both_pos_leak`, `theorem_both_pos_leak_bigO`, `figure_reverse_mastermind_witness` |
| Theorem 7 `th-both-pos-and-val-leak` (`main.tex:390-396`) | `bothPosValAttack`, `theorem_both_pos_and_val_leak`, `theorem_both_pos_and_val_leak_bigO` |
| Example 3.2.1 `ExampleAccuAtt` (`main.tex:406-412`) | `example_accumulation_attack`, `partial_recovery_authenticates` |
| Eq. (1)–(2) Weighted Coupon Collector (`main.tex:413-421`) | `weighted_coupon_collector_upper_ennreal`, `weighted_coupon_collector_bounds`, `multi_coupon_expected_le` |
| Theorem 8 `th-acc` (`main.tex:423-430`) | `accumulate_eq_some_at_collectionTime`, `theorem_accumulation_attack`, `theorem_accumulation_attack_bigO`, `theorem_accumulation_attack_nonvacuous` |
| §3.2 Controlled fault attack (`main.tex:432`) | `controlled_fault_attack` |
| Remark 3.2.1 (`main.tex:434-436`) | `remark_nonbinary_two_mul_impossible`, `remark_nonbinary_upper_unique`, `remark_nonbinary_unique_iff` *(see Note 3)* |

## Formalization Notes

1. **Threshold hypothesis in Theorem 4 (`th-both-minimal`, `main.tex:344-346`, `arXiv:2307.13717`).**
   Theorem 4 states that for any threshold `ε` and hidden binary vector `x ∈ ℤ_2^n`, an
   attacker can recover `x` using `O(2^(n - ε) + n + 2ε)` queries to the minimal one-bit
   oracle via prefix search followed by Pagnin et al.'s center-search attack. Center search
   requires every Hamming ball of radius `ε` to have a boundary reachable by single-bit
   flips (which holds cleanly whenever `2 * ε ≤ n`). Without `2 * ε ≤ n`, the statement does
   not hold in general:
   - If `n ≤ ε` (with `n ≥ 1`), the minimal oracle accepts every vector in `ℤ_2^n`, so no
     oracle algorithm can distinguish distinct targets
     (`Papers.arxiv_2307_13717.theorem_both_minimal_impossible_of_le`).
   - Even for `ε = n - 1 < n` (`n ≥ 1`), the oracle returns `false` only on the antipodal
     vector `bitComplement x`, so any adaptive oracle algorithm recovering every `x ∈ ℤ_2^n`
     must make at least `2^n - 1` queries
     (`Papers.arxiv_2307_13717.theorem_both_minimal_lower_bound_pred`), whereas
     `2^(n - ε) + n + 2ε = 3n`, refuting the unrestricted `O(2^(n - ε) + n + 2ε)` bound
     (`Papers.arxiv_2307_13717.theorem_both_minimal_bigO_counterexample`).

   Adding the sharp hypothesis `2 * ε ≤ n` recovers the exact query bound
   `2^(n - ε) + n + 2 * ε` (including the boundary case `2 * ε = n`, where the complement of
   an accepted vector lies at distance `≥ n - ε = ε`), proved in
   `Papers.arxiv_2307_13717.theorem_both_minimal` and
   `Papers.arxiv_2307_13717.theorem_both_minimal_bigO`.

2. **Harmonic factor in the Section 3.1.1 greedy covering-code bound (`main.tex:283, 288-290`, `arXiv:2307.13717`).**
   In Section 3.1.1, the text writes `q^n / |B_{q,ε}|` as the size of an optimal covering
   code (which is the sphere-covering lower bound, formalized in
   `Papers.arxiv_2307_13717.div_hammingBallVolume_le_minCoveringCard`) and cites Chvátal's
   greedy set-cover bound as `q^n H(n) / |B_{q,ε}| ≤ q^n (ln n + 1) / |B_{q,ε}|`. In
   Chvátal's theorem, the harmonic factor is evaluated at the maximum set size `|B_{q,ε}|`
   rather than the vector length `n`. For small dimensions where `|B_{q,ε}| > n`, substituting
   `H(n)` or `ln n + 1` produces a quantity strictly smaller than the minimum covering number
   `minCoveringCard` itself: using the lower bound `q ≤ K_q(2, 1)`
   (`Papers.arxiv_2307_13717.le_minCoveringCard_two_one`), we verify
   `3^2 H(2) / |B_{3,1}| = 27 / 10 < 3 ≤ K_3(2, 1)`
   (`Papers.arxiv_2307_13717.greedy_harmonic_n_counterexample`) and
   `5^2 (ln 2 + 1) / |B_{5,1}| = 25 (ln 2 + 1) / 9 < 5 ≤ K_5(2, 1)`
   (`Papers.arxiv_2307_13717.greedy_log_n_counterexample`).

   Applying Chvátal's fractional set-cover theorem directly yields the valid upper bounds
   `q^n H(|B_{q,ε}|) / |B_{q,ε}|`
   (`Papers.arxiv_2307_13717.length_greedyBallCover_le_harmonic`) and
   `q^n (n ln q + 1) / |B_{q,ε}|` (`Papers.arxiv_2307_13717.length_greedyBallCover_le_log`),
   which preserve the paper's asymptotic exponent `q^{n(1 - h_q(ρ)) + o(n)}`
   (`Papers.arxiv_2307_13717.greedy_covering_asymptotic`).

3. **Upper-boundary difference in Remark 3.2.1 (`main.tex:434-436`, `arXiv:2307.13717`).**
   Remark 3.2.1 states that in the non-binary setting (`q ≥ 2`), the integer difference
   `x_i - y_i` uniquely determines `x_i` when `x_i - y_i = -q + 1` (`x_i = 0`) or
   `x_i - y_i = 2(q - 1)` (`x_i = q - 1`), and is ambiguous otherwise. Since
   `x_i, y_i ∈ {0, ..., q - 1}`, the difference satisfies `-(q - 1) ≤ x_i - y_i ≤ q - 1`, so
   `2(q - 1)` is never attained (`Papers.arxiv_2307_13717.remark_nonbinary_two_mul_impossible`),
   whereas the upper extreme `x_i - y_i = q - 1` uniquely forces `x_i = q - 1` and `y_i = 0`
   (`Papers.arxiv_2307_13717.remark_nonbinary_upper_unique`). The exact uniqueness
   criterion `δ = -(q - 1) ∨ δ = q - 1` is established in
   `Papers.arxiv_2307_13717.remark_nonbinary_unique_iff`.
