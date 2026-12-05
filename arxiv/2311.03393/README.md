# Sketching Multidimensional Time Series for Fast Discord Mining (`arXiv:2311.03393`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, Count-Sketch projection and
dynamic linearity identities, moment and Chebyshev accuracy analysis, and `η`-periodic noise
analysis in *Sketching Multidimensional Time Series for Fast Discord Mining* (`arXiv:2311.03393`).

All definitions, theorems, repairs, and counterexamples live in `namespace Papers.arxiv_2311_03393`
and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), directly reusing upstream `CslibFrontier` Count-Sketch and hash-family APIs
(`Cslib.Probability.CountSketch`, `Cslib.Probability.IsTwoUniversal`,
`Cslib.Probability.IsPairwiseIndependentHash`, `Cslib.Probability.IsKWiseIndependentHash`) and
Mathlib probability and `L²` geometry (`EuclideanSpace`, `ProbabilityTheory.variance`,
`ProbabilityTheory.iIndepFun`).

**Scope summary:** All six compiled definitions (`main.tex:188-261`), the Count-Sketch projection,
two-phase detection specification, and dynamic linearity update identities (`main.tex:279-402`),
Lemma 1 (`lem:CS`, unbiasedness plus the repaired squared variance formula derived in its proof at
`main.tex:687`, paired with a counterexample to the unsquared display at `main.tex:647`), sound
adversarial Chebyshev bounds under explicit window-energy hypotheses (paired with a counterexample
showing global `z`-normalization alone is insufficient for `main.tex:731`), and all sound
intermediate steps of Lemma 2's proof (`main.tex:758-806`) are formally proved. Lemma 2
(`lem:noise`, `main.tex:753-755`, restated in prose at `main.tex:422`) does not hold as stated
under the paper's `η`-periodic hypotheses and is formally refuted by two standard-Lean-axioms
counterexample theorems, accompanied by repaired conditional exponential and sketched periodic
noise bounds. Empirical experiments and plots (Section 4, `main.tex:425-614`) are outside the
scope of mathematical theorem formalization.

## Source & Attribution

- **Title**: *Sketching Multidimensional Time Series for Fast Discord Mining*
- **Author(s)**: Chin-Chia Michael Yeh, Yan Zheng, Menghai Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips, Eamonn Keogh
- **Copyright**: Copyright © 2023 Chin-Chia Michael Yeh, Yan Zheng, Menghai Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips, Eamonn Keogh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.03393 (`arXiv:2311.03393`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv-2311.03393.lean`: root re-export module (`Papers.«arxiv-2311.03393»`).
- `Papers/arxiv-2311.03393/Defs.lean`: Definitions 1–6 (time series, subsequences, Euclidean and
  `z`-normalized distances, `1NN_dist`, single- and multi-dimensional discords, ab-join and
  self-join matrix profiles), Count-Sketch projection `sketchSeries`, two-phase sketched discord
  detection (`IsSketchedDiscordTime`, `IsSketchedDiscordDim`), and dynamic linearity identities
  (addition, subtraction, scalar multiplication, dimension deletion, point update, dimension
  addition).
- `Papers/arxiv-2311.03393/CountSketchMoments.lean`: Lemma 1 (`lem:CS`) unbiasedness and exact /
  2-universal variance bounds, unsquared-statement counterexample, time-averaged `z`-normalized
  variance `(d - 1) / k`, Cauchy–Schwarz subsequence-sum variance bound, Count-Sketch subsequence
  Chebyshev/Markov bounds for `k ≥ √d`, and global-`z`-normalization counterexample.
- `Papers/arxiv-2311.03393/PeriodicNoise.lean`: `EtaPeriodicModel` (`main.tex:741-745, 773`),
  expected squared aligned distance `≤ 2 m η²`, Markov tail bound `≤ 2 m η² / τ²`, single-pair
  `1 / 2` bound for `τ > 2 m η`, repaired conditional exponential decay bound when the test
  subsequence lies within `τ / 2` of the periodic baseline, and exact sketched `η`-periodic
  expected squared distance `≤ 2 m (1 + (d - 1) / k) η²`.
- `Papers/arxiv-2311.03393/Lemma2Refutation.lean`: counterexample to the diagonal fourth-moment
  step (`main.tex:781-787`), two formal refutations of Lemma 2 (`lem:noise`, `main.tex:753-755`),
  and the unconditional non-degenerate standing-hypothesis witness (`d = 4`, `k = 2`, `m = 2`,
  `P = 2`).

## Refuted Key Results

- **Lemma 2 (`lem:noise`, `main.tex:753-755`, restated at `main.tex:422`, `arXiv:2311.03393`)** — refuted under all standing and local hypotheses of `EtaPeriodicModel` (`d = 1`, `k = 1`, `P = 1`, `m = 2`, `η = 1`, `n_train = 15`, `n_test = 4`, mutually independent i.i.d. mean-`0`, variance-`1` coordinate noise, single discord with `1NN_dist > 2 η m` on every realization) by `Papers.arxiv_2311_03393.lemma_noise_refutation`, showing both exact and sketched detection probabilities are strictly less than `1 - d n_test / 2^(n_train / P) = 1 - 4 / 2^15`; independently refuted under bounded `±1` Rademacher noise (`d = 6`, `k = 1`, `P = 1`, `m = 1`, `η = 1`, `n_train = 45`, `n_test = 2`, single discord with `1NN_dist = 3 > 2 η m = 2` on every realization) by `Papers.arxiv_2311_03393.lemma_noise_sketched_bounded_refutation`, showing Phase-1 sketched detection fails with probability strictly greater than `12 / 2^45` for every bucket hash and `±1` sign vector because the `d`-independent threshold `2 η m` omits Count-Sketch collision noise. Joint non-vacuity of all standing hypotheses is witnessed unconditionally by `Papers.arxiv_2311_03393.standing_hypotheses_nonvacuous`.

Downstream results not formalized (depend on refuted Lemma 2): None (Lemma 2 is the final theoretical claim in `main.tex`; the prose summary in Section 3.4 at `main.tex:422` restates Lemma 2).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2311_03393` | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:188-191`) | `TimeSeries`, `MultiTimeSeries` | Formalized |
| Definition 2 (`main.tex:195-199`) | `subsequence`, `multiSubsequence` | Formalized |
| Definition 3 (`main.tex:205-208`) | `zNormalize`, `zNormDist`, `euclideanDist`, `oneNNDistWith`, `oneNNDist`, `oneNNDistEuclid` | Formalized |
| Definition 4 (`def:discord_2ts`, `main.tex:223-226`) | `IsTimeSeriesDiscordWith`, `IsTimeSeriesDiscord`, `IsTimeSeriesDiscordEuclid`, `exists_timeSeriesDiscordWith` | Formalized |
| Definition 5 (`def:multi_discord`, `main.tex:230-242`) | `IsMultiDiscordWith`, `IsMultiDiscord`, `IsBasicMultiDiscord`, `exists_multiDiscordWith` | Formalized |
| Definition 6 (`def:mp_2ts`, `main.tex:257-269`) | `abJoinMatrixProfile`, `selfJoinMatrixProfile`, `isTimeSeriesDiscordWith_iff_isMax_abJoinMatrixProfileWith`, `isMultiDiscordWith_iff_isMax_abJoinMatrixProfiles` | Formalized |
| Section 3.1–3.3 (`main.tex:279-402`) | `sketchGroup`, `sketchSeries`, `sketchEstimate`, `IsSketchedDiscordTime`, `IsSketchedDiscordDim`, `sketchSeries_add`, `sketchSeries_sub`, `sketchSeries_smul`, `sketchSeries_deleteDim`, `sketchSeries_updatePoint`, `sketchSeries_addDim` | Formalized |
| Lemma 1 (`lem:CS`, `main.tex:643-689`, `415`) | `lemma_cs_expectation`, `lemma_cs_variance_le`, `lemma_cs_variance_eq`, `lemma_cs_variance_eq_of_pairwiseIndependentHash`, `lemma_cs_literal_variance_counterexample`, `lemma_cs_avg_variance_zNormalized` | Part 1 faithful; Part 2 repaired (see Formalization Notes) |
| Adversarial Chebyshev analysis (`main.tex:417-419`, `692-734`) | `sketched_subsequence_sum_variance_le`, `sketched_diff_sq_norm_expect_le`, `sketched_diff_chebyshev_bound`, `sketched_match_chebyshev_sqrt_d`, `sketched_discord_preserved_prob`, `adversarial_zNorm_literal_bound_counterexample` | Repaired with window-energy hypothesis (see Formalization Notes) |
| Lemma 2 (`lem:noise`, `main.tex:753-813`, `422`) | `EtaPeriodicModel`, `aligned_subsequence_sq_dist_expect_le`, `aligned_subsequence_markov_le`, `aligned_subsequence_half_bound`, `lemma_noise_fourth_moment_step_counterexample`, `lemma_noise_refutation`, `lemma_noise_sketched_bounded_refutation`, `etaPeriodic_cond_exponential_bound`, `etaPeriodic_cond_half_pow_bound`, `etaPeriodic_sketched_aligned_sq_dist_expect_le`, `standing_hypotheses_nonvacuous` | Literal statement refuted; sound steps and repaired conditional/sketched bounds proved |

## Formalization Notes

1. **Lemma 1 variance formula (`lem:CS`, `main.tex:647` vs. `main.tex:687`, `arXiv:2311.03393`)**:
   In the statement of Lemma 1 (`main.tex:647`), the variance is printed without squares as
   `\frac{1}{k} \sum_{j' \neq j} T^{(j')}_i` (repeated at `main.tex:757`), whereas the proof
   (`main.tex:687`) and follow-up equation (`main.tex:694`) correctly derive
   `\frac{1}{k} \sum_{j' \neq j} (T^{(j')}_i)^2`. The literal unsquared display can be negative and
   is refuted by `Papers.arxiv_2311_03393.lemma_cs_literal_variance_counterexample` (`d = 2`,
   `k = 2`, `T^{(1)}_0 = -1`, giving variance `1 / 2 ≠ -1 / 2`). The repaired squared formula is
   proved as an exact equality under exact collision probability `1 / k` (`main.tex:636`) in
   `lemma_cs_variance_eq` and `lemma_cs_variance_eq_of_pairwiseIndependentHash`, and as an upper
   bound under Carter–Wegman 2-universality (`Cslib.Probability.IsTwoUniversal`) in
   `lemma_cs_variance_le`.

2. **Pointwise vs. time-averaged `z`-normalization in the adversarial Chebyshev analysis (`main.tex:692-695, 714-732`, `arXiv:2311.03393`)**:
   Global `z`-normalization of each dimension `T^{(j')}` gives `\frac{1}{n} \sum_i (T^{(j')}_i)^2 = 1`,
   which yields the exact **time-averaged** variance `\frac{d - 1}{k}` proved in
   `lemma_cs_avg_variance_zNormalized`, rather than a uniform pointwise bound at every fixed time
   index `i`. Without a pointwise or window energy bound, a misaligned spike of height `√(n - 1)`
   in another `z`-normalized dimension violates the literal probability bound at `main.tex:731`,
   as shown in `Papers.arxiv_2311_03393.adversarial_zNorm_literal_bound_counterexample` (`d = 4`,
   `k = 2 = √d`, `m = 1`, `δ = 1 / 4`, `n = 100`, where the exceedance probability is `1 / 2 > 1 / 4`).
   In addition, the subsequence-sum variance equation at `main.tex:714-718` carries a typographical
   self-reference (`Var[R^{(g)}_{i,m}] = m^2 Var[R^{(g)}_{i,m}]`) and is formalized cleanly via
   Cauchy–Schwarz in `sketched_subsequence_sum_variance_le`. Under the explicit window-energy
   hypothesis `\sum_{j' \neq j} \|T^{(j')}_{test, i, m} - T^{(j')}_{train, i', m}\|_2^2 ≤ m (d - 1)`,
   the `k ≥ √d` and `α = (1 / √δ) m d^{1/4}` Chebyshev bounds are proved in
   `sketched_diff_chebyshev_bound`, `sketched_match_chebyshev_sqrt_d`, and
   `sketched_discord_preserved_prob`.

3. **Analysis and refutation of Lemma 2 (`lem:noise`, `main.tex:753-813`, `422`, `arXiv:2311.03393`)**:
   The proof of Lemma 2 contains three distinct mathematical discrepancies:
   - *Diagonal fourth-moment step (`main.tex:781-787`)*: factoring
     `E[\Delta(t)^2 \Delta(t')^2] = E[\Delta(t)^2] E[\Delta(t')^2]` fails on the diagonal `t = t'`,
     and a variance bound `Var[\Delta(t)] ≤ 2 η^2` alone does not control `Var[\|\Delta\|^2]`
     (witnessed by `Papers.arxiv_2311_03393.lemma_noise_fourth_moment_step_counterexample`, where
     `Var[\Delta] = 1` yet `E[\Delta^4] = 100 ≠ 1` and `Var[\Delta^2] = 99 > 4`). However, Markov's
     inequality applied directly to `E[\|\Delta\|^2] ≤ 2 m η^2` (`aligned_subsequence_sq_dist_expect_le`)
     recovers the single-pair tail bound `2 m η^2 / τ^2 ≤ 1 / 2` for `τ > 2 m η`, `m ≥ 1` without
     any fourth-moment hypothesis (`aligned_subsequence_markov_le`, `aligned_subsequence_half_bound`).
   - *Shared random test subsequence (`main.tex:807-810`)*: the `n' = n_train / P` candidate-match
     distances `dist(T^{(j)}_{q,m}, T^{(j)}_{q'_ℓ, m})` all share the same random test subsequence
     `T^{(j)}_{q,m}` and are therefore positively correlated rather than independent. Even when
     `d = 1`, `k = 1`, and all coordinates are mutually independent i.i.d. with mean `0` and
     variance `η²`, an outlier in the test subsequence causes simultaneous failure across all `n'`
     matches with probability exceeding `d n_test / 2^{n_train / P}`, formalized in
     `Papers.arxiv_2311_03393.lemma_noise_refutation`. Conditioning on a test subsequence lying
     within `τ / 2` of the periodic baseline restores the exponential decay
     `(4 m η^2 / τ^2)^{n'} ≤ 2^{-n'}` (`etaPeriodic_cond_exponential_bound`,
     `etaPeriodic_cond_half_pow_bound`).
   - *Omitted sketching collision variance (`main.tex:422, 754, 757-813`)*: the proof cites Lemma 1
     once at `main.tex:757` and then analyzes unsketched subsequences `T^{(j)}_{q,m}`, omitting the
     `O(d / k)` dimensions colliding in `R^{(h(j))}`. Even under bounded `±1` Rademacher noise,
     this collision noise breaks the `d`-independent threshold `2 η m` in Phase-1 sketched discord
     detection, formalized in `Papers.arxiv_2311_03393.lemma_noise_sketched_bounded_refutation`.
     The exact sketched aligned second-moment bound `2 m (1 + (d - 1) / k) η^2` is proved in
     `etaPeriodic_sketched_aligned_sq_dist_expect_le`.
   - *Joint non-vacuity*: unconditional non-degenerate inhabitation of all standing hypotheses
     (including non-constant per-dimension periodic baselines, unit coordinate variance, and
     pairwise independent bucket and sign hash families) is proved in
     `Papers.arxiv_2311_03393.standing_hypotheses_nonvacuous`.
