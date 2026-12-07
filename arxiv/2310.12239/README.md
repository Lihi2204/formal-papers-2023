# On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch (`arXiv:2310.12239`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tsvi Kopelowitz, Ariel Korin, and Liam Roditty,
*"On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch"* (`arXiv:2310.12239v2`).
Every compiled definition, observation, property, claim, lemma, corollary, and theorem of the paper
is formalized and proved in `namespace Papers.arxiv_2310_12239` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch*
- **Author(s)**: Tsvi Kopelowitz, Ariel Korin, Liam Roditty
- **Copyright**: Copyright © 2023 Tsvi Kopelowitz, Ariel Korin, Liam Roditty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12239v2 (`arXiv:2310.12239v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2310_12239.SetIntersectionHypothesis` (Hypothesis 1.2, `main.tex:201-203`) — passed as an explicit `Prop` hypothesis binder to `lem_clb_general_distinguisher`, `thm_main_lower_bound`, and `thm_mult_lower_bound`.

## Upstream Carriers Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.Reachable`,
  `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.maxDegree`,
  `SimpleGraph.degree`, `SimpleGraph.Walk`, `Nat.exists_infinite_primes` / Bertrand's postulate,
  `Real.logb`, `Real.rpow`.
- **CslibFrontier**: `Cslib.CellProbe.Mem`, `Cslib.CellProbe.ProbeTree` (from
  `CslibFrontier.Computability.CellProbe.Defs`) for the genuine static cell-probe data structure
  model (`StaticCellProbeDS`) used in both upper bounds (via Carter–Wegman / FKS two-level hashing)
  and conditional lower bounds.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2310_12239.Defs` | Cell-probe ADO / distinguisher / Set Intersection models, Section 2 partial eccentricity & partial radius |
| `Papers.arxiv_2310_12239.Eccentricity` | Observation 3.1, Corollary 3.2, Property 3.3, Lemma 3.4, Lemma 3.5, Lemma 4.4 |
| `Papers.arxiv_2310_12239.HittingSet` | Bunches, clusters, pivots, unconditional Thorup–Zwick hitting-set theorem |
| `Papers.arxiv_2310_12239.FKSDictionary` | Self-contained Carter–Wegman / FKS two-level static cell-probe dictionary (`≤ 9` probes, `8 M + 3` words) |
| `Papers.arxiv_2310_12239.NewADO` | Section 4.1 ADO query/storage analysis, Claim 4.1, Claim 4.2 (repaired + `C₂₀` counterexample) |
| `Papers.arxiv_2310_12239.UpperBound` | Component-aware cell-probe compilation of the Section 4 ADO, Lemma 4.3, Theorem 1.4 |
| `Papers.arxiv_2310_12239.Butterfly` | Mixed-radix & base-`B` butterfly graphs, Claim 5.1, `setCopyGraph`, `setUnionGraph`, `treeButterflyGraph` |
| `Papers.arxiv_2310_12239.LowerBoundGadgets` | Edge-split base-2 butterfly `edgeSplitGraph` and connected star-degree padding `padConnectedWithStar` |
| `Papers.arxiv_2310_12239.TreeEdgeSplit` | Constant-degree (`≤ 5`) tree-rooted edge-split butterfly `treeEdgeSplitGraph` |
| `Papers.arxiv_2310_12239.LowerBoundInfra` | Graph transport, exact-size connected padding, balanced mixed radices, window-covering reduction |
| `Papers.arxiv_2310_12239.LowerBound` | Lemma 1.7, Theorem 1.5, Theorem 1.6, and non-vacuity witnesses |

## Statement Correspondence

All declarations below live in `namespace Papers.arxiv_2310_12239`.

| Paper item (`main.tex`) | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Problem 1.1 (`set intersection problem`, `main.tex:196`) | `SetIntersectionInstance`, `setIntersectionUniverse`, `SolvesSetIntersection`, `SetIntersectionFamily` | `Defs` | Exact static cell-probe formulation (`O(1)` probes, `O(log N)` word width) |
| Hypothesis 1.2 (`set intersection hypothesis`, `main.tex:201`) | `SetIntersectionHypothesisAt`, `SetIntersectionHypothesis` | `Defs` | Explicit `Prop` hypothesis binder (not a kernel axiom) |
| Problem 1.3 (`def:distinguisher`, `main.tex:215`) | `IsDistinguisher`, `DistinguisherOracleFamily`, `ApproxDistanceOracleFamily.toDistinguisher` | `Defs` | Constant-probe `(a, b)`-distinguisher oracle |
| Theorem 1.4 (`thm:main_degree`, `main.tex:230, 623`) | `thm_main_degree`, `thm_main_degree_explicit_const` | `UpperBound` | `(2, 1 - k)`-stretch ADO in `Õ(c^k n^{2 - kε/3})` space (`≤ 90` probes) |
| Theorem 1.5 (`thm:main lower bound`, `main.tex:240, 631`) | `thm_main_lower_bound` | `LowerBound` | `Ω̃(n²)` space for `(2, 1 - k)`-stretch ADOs with `Δ_G = Θ(n^{1/k})`, `2 ≤ k ≤ log₂ n` |
| Theorem 1.6 (`thm:mult lower bound`, `main.tex:249, 713`) | `thm_mult_lower_bound` | `LowerBound` | `Ω̃(n²)` space for `(2 - ε, c)`-stretch ADOs with `Δ_G = Θ̃(1)` (including `Δ_G = Θ(1)`) |
| Lemma 1.7 (`lem:CLB general distinguisher`, `main.tex:304, 633`) | `lem_clb_general_distinguisher` | `LowerBound` | `Ω̃(n²)` space for `(k, k + 2)`-distinguishers with `Δ_G = Θ(n^{1/k})`, `2 ≤ k ≤ log₂ n` |
| Observation 3.1 (`obs:1`, `main.tex:409`) | `puncturedBall_trichotomy_bfsPrefix` | `Eccentricity` | Exact trichotomy comparing `T(v, r)` and `N(v, s)` |
| Corollary 3.2 (`cor:1`, `main.tex:418`) | `cor_puncturedBall_bfsPrefix` | `Eccentricity` | Distance bound between `N(v, s)` and `V \ T(v, r)` |
| Property 3.3 (`prop:1`, `main.tex:429`) | `puncturedBall_partialEcc_subset_bfsPrefix`, `not_puncturedBall_partialEcc_succ_subset_bfsPrefix` | `Eccentricity` | Boundary characterization of partial eccentricity `ecc(v, s)` |
| Lemma 3.4 (`lem:1`, `main.tex:449`) | `partialEcc_le_induce`, `partialEccENat_le_induce` | `Eccentricity` | Monotonicity of partial eccentricity under induced subgraphs |
| Lemma 3.5 (`lem:2`, `main.tex:474`) | `partialEcc_add_partialRad_le_partialEcc_mul_succ` | `Eccentricity` | Superadditivity `ecc(v, s₁) + rad(s₂) ≤ ecc(v, s₁ (s₂ + 1))` |
| Claim 4.1 (`clm:new ADO, space`, `main.tex:549`) | `card_newADOStoredPairs_le`, `adoSpace_le` | `NewADO`, `UpperBound` | `Õ(ĉ n^{5/3 + α})` stored pairs and compiled cell-probe space |
| Claim 4.2 (`clm:stretch analysis`, `main.tex:558`) | `newADOQuery_ge_dist`, `newADOQuery_le_of_not_exact`, `newADOQuery_stretch`, `claim_stretch_analysis_literal_counterexample` | `NewADO` | See `## Formalization Notes` below |
| Lemma 4.3 (`tho:main_1`, `main.tex:600`) | `lemma_ado_tradeoff` | `UpperBound` | Parameterized ADO with stretch `(2, 1 - rad_G(ĉ n^{3α}))` in `Õ(ĉ n^{5/3 + α})` space |
| Lemma 4.4 (`lem:5`, `main.tex:608`) | `le_partialRad_of_two_mul_maxDegree_pow_le`, `floor_logb_le_partialRadReal`, `natFloor_logb_le_partialRadReal` | `Eccentricity` | `⌊log_{Δ_G}(s / 2)⌋ ≤ rad_G(s)` for connected graphs with `Δ_G ≥ 2` |
| Claim 5.1 (`clm:layers`, `main.tex:659`) | `mixedRadixButterfly_exists_path_length_k`, `butterfly_exists_path_length_k` | `Butterfly` | Length-`k` path between any first-layer and last-layer vertex of the butterfly graph |
| Cited Thorup–Zwick hitting set (`main.tex:276, 513`) | `exists_thorupZwick_hittingSet` | `HittingSet` | Proved unconditionally under standard Lean axioms |
| Cited FKS static dictionary (`main.tex:529`) | `fksBuild`, `fksLookup`, `fksLookup_depth_le`, `fksLookup_eval_fksBuild` | `FKSDictionary` | Proved unconditionally under standard Lean axioms (`≤ 9` cell probes) |

## Formalization Notes

### Claim 4.2 (`clm:stretch analysis`, `main.tex:558-561`, `arXiv:2310.12239v2`)

In `main.tex:559`, Claim 4.2 states the upper bound on the oracle's distance estimate as
$$d(u, v) \le \hat{d}(u, v) \le 2 d(u, v) + 1 - \operatorname{rad}_G(\hat{c} n^{3\alpha}),$$
omitting the $\max\{d(u, v), \dots\}$ wrapper from the paper's own definition of $(\alpha, \beta)$-stretch
(`main.tex:173`) and from Lemma 4.3 (`main.tex:601`). When the oracle returns the exact distance
$\hat{d}(u, v) = d(u, v)$ (for instance, for a pair with $v \in C(N(u))$ or $u \in A$ whose true
distance satisfies $d(u, v) < \operatorname{rad}_G(\hat{c} n^{3\alpha}) - 1$), the literal right-hand
side $2 d(u, v) + 1 - \operatorname{rad}_G(\hat{c} n^{3\alpha})$ is strictly smaller than $d(u, v)$.

- **Concrete counterexample**: `Papers.arxiv_2310_12239.claim_stretch_analysis_literal_counterexample`
  in `Papers/arxiv_2310_12239/NewADO.lean` constructs the connected 20-cycle `cycleGraph20` ($C_{20}$)
  with $\alpha = 1/6$, $\hat{c} = 4$, and adjacent vertices $u = 0, v = 1$ ($d(u, v) = 1$), where
  $\operatorname{rad}_{C_{20}}(\hat{c} n^{3\alpha}) \ge 3$ while $\hat{d}(u, v) \ge d(u, v) = 1$,
  so $2 d(u, v) + 1 - \operatorname{rad}_{C_{20}}(\hat{c} n^{3\alpha}) \le 0 < 1 \le \hat{d}(u, v)$.
- **Exact un-maxed bound on non-exact pairs**: `Papers.arxiv_2310_12239.newADOQuery_le_of_not_exact`
  proves the literal un-maxed inequality on all pairs where the oracle falls through to the pivot
  estimate (where the proof in `main.tex:563-595` applies verbatim).
- **Repaired universal bound**: `Papers.arxiv_2310_12239.newADOQuery_stretch` proves the complete
  bound $d(u, v) \le \hat{d}(u, v) \le \max\{d(u, v), 2 d(u, v) + 1 - \operatorname{rad}_G(\hat{c} n^{3\alpha})\}$
  for all vertex pairs, directly matching the paper's stretch definition (`main.tex:173`) and
  supplying Lemma 4.3 (`lemma_ado_tradeoff`) and Theorem 1.4 (`thm_main_degree`).
