# Formalization of *On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model*

Lean 4 (`v4.36.0`) formalization of Pierre Fraigniaud, Maël Luce, and Ioan Todinca,
*On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model*
(`arXiv:2304.02360`). All declarations live under `namespace Papers.arxiv_2304_02360` and are
exported from [Papers/arxiv_2304_02360.lean](Papers/arxiv_2304_02360/).

## Source & Attribution

- **Title**: *On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model*
- **Author(s)**: Pierre Fraigniaud, Maël Luce, Ioan Todinca
- **Copyright**: Copyright © 2023 Pierre Fraigniaud, Maël Luce, Ioan Todinca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02360 (`arXiv:2304.02360`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Lemma 1 (`lem:de-Censor-Hillel-et-al`, `main.tex:213`, `arXiv:2304.02360`)**:
  In `lemma_censor_hillel_et_al` ([SmallCycles.lean](Papers/arxiv_2304_02360/SmallCycles.lean)), the arbitrary-threshold
  neighbor-fraction clause makes the large-degree threshold `160 * (2 * k + 1) ≤ deg(u_0)`
  explicit. For the concrete algorithm `algoC2k`, this condition is automatically satisfied by
  `threshSmall`.

- **Lemma 8 (`lem_i3`, `main.tex:472-474`, `arXiv:2304.02360`)**:
  The statement claims that if $f(3) \ge 10$ then $|\mathrm{Bad}(3)| \le \frac{1}{8}\deg(u_0)$.
  However, Claim 5 (`i3_color0`, `main.tex:635-637`) requires $|\mathrm{Bad}(3)| \ge 3$ to forbid
  distinct nodes $s^1, s^2 \in \mathrm{Bad}(3)$ from sharing color-$0$ neighbors $x_0 \ne u_0$.
  When $\deg(u_0) < 16$ and $|\mathrm{Bad}(3)| = 2$, two nodes $s^1, s^2 \in \mathrm{Bad}(3)$ can
  share all their color-$0$ neighbors while still having $\ge 11$ internally disjoint well-colored
  paths to $u_3$, yielding $|\mathrm{Bad}(3)| = 2 > \frac{1}{8}\deg(u_0)$ under every standing
  hypothesis of Section 4 (including $\{C_{12}, C_{14}\}$-freeness outside $C^\star$ and
  $\deg(u_0) \ge \deg(u_j)$ for all $u_j \in C^\star$).
  - **Explicit counterexample**: `Papers.arxiv_2304_02360.lemma_i3_literal_counterexample` in
    [LemmaI3Counterexample.lean](Papers/arxiv_2304_02360/LemmaI3Counterexample.lean) constructs an explicit 54-vertex graph
    `counterexI3Graph` with $\deg(u_0) = 12$ and $|\mathrm{Bad}(3)| = 2 > \frac{12}{8} = \frac{3}{2}$
    (with `counterexI3_satisfies_prop_res_1214_hyps` certifying all standing Section 4 hypotheses
    under standard Lean axioms).
  - **Sharp repair and downstream preservation**: In [C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean), we prove the sharp
    general bound `lemma_i3_repaired` ($|\mathrm{Bad}(3)| \le \max\bigl(2, \lfloor \deg(u_0) /
    (f(3) - 2) \rfloor\bigr)$) and the exact threshold specialization `lemma_i3_of_deg_ge_sixteen`
    ($|\mathrm{Bad}(3)| \le \frac{1}{8}\deg(u_0)$ whenever $\deg(u_0) \ge 16$). Because
    $\deg(u_0) \ge \deg(u_3) \ge 12$ whenever $\mathrm{Bad}(3) \ne \emptyset$
    (`twelve_le_degree_u3_of_badSet14_three_nonempty`) and the remaining bad-set sum leaves
    sufficient slack in the additive $+6$ budget, **Proposition 1** (`prop_res_1214`) and
    **Theorem 2** (`theo_small_families`) hold unconditionally for **all** degrees without any
    strengthened hypothesis.

## Architecture & Module Overview

All modules build on `Mathlib`, `Cslib` (`Cslib.Probability.PMF`), and `CslibFrontier`
(`CslibFrontier.Computability.Distributed.LocalGraph.Basic` for synchronous CONGEST
`BroadcastProtocol`, and `CslibFrontier.Probability.PMF.Event` for finite-event probabilities).

| Module | Summary |
| --- | --- |
| [Defs.lean](Papers/arxiv_2304_02360/Defs.lean) | Cycle containment (`HasCycle`, `InCycle`, `CycleFree`, `CycleFamilyFree`), light/heavy vertices & cycles, `(2k+1)`-colorings, reflection symmetry, layered `color-BFS` (`receivedIdsLayer`, `forwardedIdsLayer`, `colorBFSDetects`), `WellColoredPath`, and `maxDisjointPaths`. |
| [CongestProtocol.lean](Papers/arxiv_2304_02360/CongestProtocol.lean) | Realization of `color-BFS` as a synchronous CONGEST `BroadcastProtocol` (`layeredBFSProtocol`), correctness & round-complexity bounds, 1-sided Monte-Carlo `DecidesCycleFamily`, and probabilistic utilities (`repeatDetect`, `uniformColoring_hit_finset`, `reverse_markov_pmf`). |
| [PathBounds.lean](Papers/arxiv_2304_02360/PathBounds.lean) | **Lemma 4** (`card_receivedIdsLayer_le_maxDisjointPaths_mul`), **Lemma 6** (`exists_wellColoredPath_avoiding_collection`), bipartite degeneracy bound (`bipartite_edges_le_of_no_apex_cycle`), and cycle-gluing lemmas. |
| [C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean) | Section 4 & Appendices C–D: **Lemmas 5, 7, 8 (repaired), 9**, **Claims 1–8**, and **Proposition 1** (`prop_res_1214`, `prop_res_1214_both_halves`). |
| [LemmaI3Counterexample.lean](Papers/arxiv_2304_02360/LemmaI3Counterexample.lean) | Explicit 54-vertex disproof of literal **Lemma 8** (`lemma_i3_literal_counterexample`) and standing-hypothesis witness (`counterexI3_satisfies_prop_res_1214_hyps`). |
| [ThresholdAlgo.lean](Papers/arxiv_2304_02360/ThresholdAlgo.lean) | Reusable local Monte-Carlo combinators (`seqLocalAlg`, `repeatLocalAlg`, `lightSubgraph`, `lightCyclePhase`, `singleSourceTrial`, `heavySearchTrial`) and conditional-expectation lemmas over `goodColoringsFinset`. |
| [C12C14Algo.lean](Papers/arxiv_2304_02360/C12C14Algo.lean) | Concrete CONGEST algorithm `algoC12C14` deciding `{C_{12}, C_{14}}`-freeness in `O(n^{1 - 1/7})` rounds (`theo_small_families_12_14`). |
| [SmallCycles.lean](Papers/arxiv_2304_02360/SmallCycles.lean) | **Lemma 1** (`lemma_censor_hillel_et_al`): deciding `C_{2k}`-freeness for `k ∈ {2, 3, 4, 5}` in `O(n^{1 - 1/k})` CONGEST rounds via `algoC2k`. |
| [C10C12Algo.lean](Papers/arxiv_2304_02360/C10C12Algo.lean) | **Appendix E** (`app_C10C12`, `{C_{10}, C_{12}}`-freeness in `O(n^{1 - 1/6})` rounds) and unified **Theorem 2** (`theo_small_families`). |
| [IncrementalFamilies.lean](Papers/arxiv_2304_02360/IncrementalFamilies.lean) | **Theorem 3** (`theo_one_every_four`) and **Appendix F**: deciding `{C_{4ℓ} | 1 ≤ ℓ ≤ k}` and `{C_{4ℓ+2} | 1 ≤ ℓ ≤ k}` in `O(n^{1 - 1/(2k)})` and `O(n^{1 - 1/(2k+1)})` rounds. |
| [LowerBoundBase.lean](Papers/arxiv_2304_02360/LowerBoundBase.lean) | Exact Binomial law & tail bounds (`uniform_binomial_exact`, `uniform_binomial_tail_le`), unified lower-bound graph `baseLowerGraph`, planted `2k`-cycle `baseLowerCycle`, symmetry `baseLowerGraphSwap`, and exact vertex degrees. |
| [LowerBoundUnique.lean](Papers/arxiv_2304_02360/LowerBoundUnique.lean) | Unified proof that `C*` is the unique `2k`-cycle in `baseLowerGraph` for all `k ≥ 6` (`baseLowerGraph_unique_cycle`, `baseLowerGraph_not_inCycle_of_not_u`). |
| [LowerBoundCongestion.lean](Papers/arxiv_2304_02360/LowerBoundCongestion.lean) | 1-Lipschitz distance potential `distPot`, congestion lower bound (`baseLowerGraph_receivedIds_ge`), and `color-BFS` detection upper bounds from `S` and `W`. |
| [LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean) | **Lemma 2** (`lem_Cstar_unique`), **Lemma 3** (`lem_lowsuccessfork7`), **Kővári–Sós–Turán lemma** (`kovari_sos_turan_bipartite`), `G_6(d)` (`lem_G6_unique_heavy`, `lem_lowsuccessfork6`), **Algorithm 1** (`algoAStar`), and **Theorem 1** (`theo_does_not_extend`). |

## Correspondence with the Source Paper

| Source Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2304_02360.*`) |
| --- | --- | --- |
| **Theorem 1** (`theo:does-not-extend`) | `main.tex:97` | `theo_does_not_extend` ([LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean)) |
| **Theorem 2** (`theo:small-families`) | `main.tex:103` | `theo_small_families` ([C10C12Algo.lean](Papers/arxiv_2304_02360/C10C12Algo.lean)) |
| **Theorem 3** (`theo:one-every-four`) | `main.tex:111`, App. F (`722`) | `theo_one_every_four` ([IncrementalFamilies.lean](Papers/arxiv_2304_02360/IncrementalFamilies.lean)) |
| **Lemma 1** (`lem:de-Censor-Hillel-et-al`) | `main.tex:213` | `lemma_censor_hillel_et_al` ([SmallCycles.lean](Papers/arxiv_2304_02360/SmallCycles.lean)) |
| **Algorithm 1** (`algo`, $\mathcal{A}^\star$) | `main.tex:220-231` | `algoAStar` ([LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean)) |
| **Lemma 2** (`lem:C*unique`) | `main.tex:272`, App. A (`550`) | `lem_Cstar_unique`, `baseLowerGraph_unique_cycle` ([LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean), [LowerBoundUnique.lean](Papers/arxiv_2304_02360/LowerBoundUnique.lean)) |
| **Lemma 3** (`lem:lowsuccessfork7`) | `main.tex:278` | `lem_lowsuccessfork7` ([LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean)) |
| **Lemma 4** (`lem-paths-from-single-s`) | `main.tex:346` | `card_receivedIdsLayer_le_maxDisjointPaths_mul` ([PathBounds.lean](Papers/arxiv_2304_02360/PathBounds.lean)) |
| **Proposition 1** (`prop_res_1214`) | `main.tex:364` | `prop_res_1214`, `prop_res_1214_both_halves` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Lemma 5** (`lem_i1`) | `main.tex:382` | `lemma_i1` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Lemma 6** (`lem_paths_from_B`) | `main.tex:400` | `exists_wellColoredPath_avoiding_collection` ([PathBounds.lean](Papers/arxiv_2304_02360/PathBounds.lean)) |
| **Lemma 7** (`lem_i2`) | `main.tex:413` | `lemma_i2` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claim 1** (`i2_color1`) | `main.tex:420` | `claim_i2_color1` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claim 2** (`i2_color0`) | `main.tex:436` | `claim_i2_color0` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Lemma 8** (`lem_i3`) | `main.tex:472`, App. C (`601`) | `lemma_i3_literal_counterexample` ([LemmaI3Counterexample.lean](Papers/arxiv_2304_02360/LemmaI3Counterexample.lean)), `lemma_i3_repaired`, `lemma_i3_of_deg_ge_sixteen` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claim 3** (`i3_color2`) | `main.tex:608` | `claim_i3_color2` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claim 4** (`i3_color1`, for $B(3)$) | `main.tex:622` | `claim_i3_color1` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claim 5** (`i3_color0`, for $B(3)$) | `main.tex:635` | `claim_i3_color0` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Lemma 9** (`lem_i456`) | `main.tex:481`, App. D (`658`) | `lemma_i456` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Claims 6–8** (`lem_i4`, `lem_i5`, `lem_i6`) | `main.tex:665, 677, 694` | `claim_lem_i4`, `claim_lem_i5`, `claim_lem_i6` ([C12C14.lean](Papers/arxiv_2304_02360/C12C14.lean)) |
| **Sec. 4.5** (Looking for a $C_{12}$) | `main.tex:498-520` | `colorBFSDetects_c12_of_c14_free`, `theo_small_families_12_14` ([C12C14Algo.lean](Papers/arxiv_2304_02360/C12C14Algo.lean)) |
| **App. B** Kővári–Sós–Turán lemma & $G_6(d)$ | `main.tex:582-599` | `kovari_sos_turan_bipartite`, `lem_G6_unique_heavy`, `lem_lowsuccessfork6` ([LowerBound.lean](Papers/arxiv_2304_02360/LowerBound.lean)) |
| **App. E** (`app:C10C12`) | `main.tex:710-720` | `app_C10C12`, `algoC10C12_correct`, `algoC10C12Rounds_le` ([C10C12Algo.lean](Papers/arxiv_2304_02360/C10C12Algo.lean)) |
| **App. F** (`app:theo:one-every-four`) | `main.tex:722-772` | `algoFourMult_correct`, `algoFourMultPlusTwo_correct`, `theo_one_every_four` ([IncrementalFamilies.lean](Papers/arxiv_2304_02360/IncrementalFamilies.lean)) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `Papers.arxiv_2304_02360` build (`--wfail`), `module-system`, `axioms`, and `runLinter`
- `cscc-unit verify --slug arxiv-2304.02360 --no-bundle`
