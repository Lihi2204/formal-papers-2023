# Distortion in Metric Matching with Ordinal Preferences (`arXiv:2305.12119`)

Lean 4 formalization of:

> Nima Anari, Moses Charikar, and Prasanna Ramakrishnan,
> *Distortion in metric matching with ordinal preferences*,
> EC 2023 / `arXiv:2305.12119`, DOI: `10.1145/3580507.3597740`.

Every definition, algorithm, theorem, proposition, claim, corollary, conjecture, example, and
appendix lower bound in the compiled source (`main.tex`) is
formalized under `namespace Papers.arxiv_2305_12119` and proved unconditionally under standard
Lean axioms, including self-contained proofs of Bourgain's cut-metric embedding theorem
(`Bourgain.lean`) and Karger's real-weighted near-minimum cut counting bound (`KargerCuts.lean`).

## Source & Attribution

- **Title**: *Distortion in metric matching with ordinal preferences*
- **Author(s)**: Nima Anari, Moses Charikar, Prasanna Ramakrishnan
- **Copyright**: Copyright © 2023 Nima Anari, Moses Charikar, Prasanna Ramakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12119 (`arXiv:2305.12119`); DOI: https://doi.org/10.1145/3580507.3597740
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Root export module: `Papers/arxiv_2305_12119.lean` (`Papers.arxiv_2305_12119`).

| Module | Paper section | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | Section 2 (`sec:prelims`) | Ordinal preference profiles, consistent pseudometrics, matching/fractional/partial costs, cut metrics, line metrics, Birkhoff rounding, non-vacuity witness |
| `UpperBound.lean` | Section 3 (`sec:UBs`) | Deterministic `RepMatch` algorithm, cluster invariants (`eq:inv1`, `eq:inv2`), `≤ 2 n²` distortion bound |
| `LowerBoundTree.lean` | Section 4 (`sec:LBs`) | Complete binary tree metric, Claim `claim:crucial-lb`, hard star-cluster metrics with `optCost = 1` |
| `LowerBound.lean` | Section 4 (`sec:LBs`) | `Ω(log n)` distortion lower bounds for deterministic (`2k + 1` on `2^k`) and randomized (`⌊log₂ n⌋ + 1` for all `n ≥ 1`) mechanisms |
| `Truthfulness.lean` | Section 5 (`sec:truth`) | `IsSerializable` (`def:serial`), `2^n - 1` distortion lower bound, Serial Dictatorship and Deferred Acceptance serializability and truthfulness |
| `Boston.lean` | Appendix A (`app:bos`) | Boston (Immediate Acceptance) mechanism and `2^{Ω(√n)}` line-metric lower bound (`1 + k(k-1)/2` agents, cost `2^k - 1 + ε` vs. `1 + ε`) |
| `Bourgain.lean` | Sections 6 & 7 (`[Bou85]`) | Self-contained proof of Bourgain's conic cut-metric embedding with explicit distortion `72 (⌊log₂ |X|⌋ + 1)` |
| `ThinMatchings.lean` | Section 6 (`sec:thin`) | Metric rounding (`q:rtod`), Hall `α ≤ n²` bound, thin matchings (`q:thin-mts`), Proposition `prop:log-factors`, `IsThinTree`, `ThinMatchingsConjecture`, `4k`-cycle non-concentration example |
| `TruncatedRSD.lean` | Section 7 (`sec:near-perfect`) | `TruncatedRSD` (`def:alg-truncated-rsd`), Theorem `thm:rsd-near-perfect` (`m / (n + 1 - m)`), constant-distortion corollary |
| `KargerCuts.lean` | Section 7 (`[Kar93]`) | Self-contained real-weighted Karger near-minimum cut count (`≤ k^{2ℓ}`) and superadditivity over components |
| `CutPruning.lean` | Section 7 (`thm:high-prob`) | Iterative small-cut pruning (`x' ↦ x''`), fundamental-cut counting (`≤ (2n)^{2ℓ}`), fundamental-to-global thinness lifting |
| `NearPerfectSampling.lean` | Section 7 (`thm:high-prob`) | Empirical `TruncatedRSD` Hoeffding concentration, independent edge sampling `H_K`, König size bound, Karger–Chernoff thinness bound |
| `NearPerfect.lean` | Section 7 (`thm:high-prob`) | High-probability `O(log² n)` simultaneous distortion theorem (`thm:high-prob`) and deterministic exponential-time corollary |

## Paper-to-Lean Theorem Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2305_12119.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (`sec:prelims`, L241–269) | `ConsistentMetric`, `matchingCost`, `optCost`, `fracCost`, `IsPartialMatching`, `IsFractionalMatching`, `DetMechanism`, `RandMechanism`, `cutMetric`, `exists_nontrivial_consistent_instance` | Core ordinal metric matching definitions, Birkhoff bridge (`optCost_le_fracCost`), and intended-domain non-vacuity witness |
| Section 3, `RepMatch` (`def:alg1`, L292–301) & Theorem (L273–321) | `repMatch`, `repMatch_distortion_bound`, `exists_detMechanism_quad_distortion` | Deterministic `RepMatch` achieves `matchingCost d (repMatch P) ≤ 2 * n^2 * optCost d` on every consistent pseudometric |
| Section 4, Claim `claim:crucial-lb` (L345–347) | `crucial_lb_claim` | Agents in subtree `v` prefer subtree items over parent `u` and prefer `u` over all other items |
| Section 4, Hard metrics (L353–363) | `hardMetric`, `consistentMetric_lbProfile_hardMetric`, `optCost_hardMetric` | `2^k` consistent metrics with exact optimal matching cost `1` |
| Section 4, Theorem (L326–396) | `det_lower_bound_pow2`, `rand_lower_bound_pow2`, `rand_lower_bound`, `rand_lower_bound_log` | Deterministic distortion `≥ 2k + 1` for `n = 2^k`; randomized distortion `≥ ⌊log₂ n⌋ + 1` for every `n ≥ 1` |
| Section 5, Definition `def:serial` (L403–405) | `IsSerializable`, `serialDictatorship_isSerializable` | Serializability predicate and proof that every deterministic Serial Dictatorship is serializable |
| Section 5, Claim (L409–419) | `serializable_distortion_eps`, `serializable_distortion_lower_bound` | Every serializable mechanism has distortion `≥ 2^n - 1` |
| Section 5, Theorem (L429–446) | `daMechanism`, `deferredAcceptance_strategyProof`, `deferredAcceptance_isSerializable`, `deferredAcceptance_distortion_lower_bound` | Deferred Acceptance with fixed item preferences is proposer-strategy-proof, serializable, and has distortion `≥ 2^n - 1` |
| Section 6, Questions `q:rtod`, `q:thin-mts` & Footnote (L452–469) | `IsMetricRoundingFactor`, `optMetricRoundingFactor`, `rounding_distortion_transfer`, `hall_metric_rounding_sq`, `IsThinMatching`, `IsThinMatchingFactor`, `optThinMatchingFactor` | Metric rounding and thin matching definitions, distortion transfer, and Hall's theorem bound `α(n) ≤ n²` |
| Section 6, Bourgain embedding (`[Bou85]`, L482–483) | `l1_eq_conic_cutMetric`, `bourgain_cut_embedding` | Any finite pseudometric embeds into a conic combination of cut metrics with distortion `≤ 72 (⌊log₂ |α|⌋ + 1)` |
| Section 6, Proposition `prop:log-factors` (L472–495) | `thin_matching_rounding_log_factors`, `matchingCost_le_bourgain_of_thin`, `partialMatchingCost_le_bourgain_of_thin` | `β(n) ≤ α(n) ≤ 72 (⌊log₂(2n)⌋ + 1) β(n)` |
| Section 6, Thin trees & Conjecture `conj:thin-matchings` (L503–519) | `IsThinTree`, `ThinMatchingsConjecture` | Definition of `β`-thin spanning trees and statement of the Thin Matchings Conjecture (`β = O(1)`) |
| Section 6, `4k`-cycle counterexample (`fig:non-concentration`, L526–534) | `cycleModd`, `cycleMeven`, `cycleFractional`, `cycleAltCut`, `cycle_non_concentration` | Exact cut counts `0` and `2k` vs. fractional weight `(1 - q) · 2k` on the bipartite `4k`-cycle |
| Section 7, `TruncatedRSD` (`def:alg-truncated-rsd`, L544–551) & Theorem `thm:rsd-near-perfect` (L554–575) | `truncatedRSDMatch`, `truncatedRSDExpectedCost`, `truncatedRSD_expected_cost` | `𝔼[cost(M)] ≤ (m / (n + 1 - m)) * optCost d` for all `m ≤ n` |
| Section 7, Corollary (L560–562) | `truncatedRSD_constant_distortion` | For `ε ∈ (0, 1]` and `m = ⌊(1 - ε) n⌋`, `TruncatedRSD` achieves expected distortion `≤ (1 - ε) / ε` |
| Section 7, Karger cut count (`[Kar93]`, L593–595, L603) | `card_near_min_cuts_le`, `card_near_min_cuts_on_finset_le`, `card_fundamentalCutsLe` | At most `k^{2ℓ}` nontrivial `ℓ`-approximate minimum cuts; at most `(2n)^{2ℓ}` fundamental cuts of weight `≤ ℓ τ` |
| Section 7, Theorem `thm:high-prob` (L579–627) | `highProb_nearPerfect_mechanism` | For any `ε ∈ (0, 1)` and `C : ℕ`, there exists `D > 0` and a randomized mechanism outputting a partial matching of exact size `⌈(1 - ε) n⌉` with probability `≥ 1 - 1 / n^C` having distortion `≤ D (log n + 1)²` simultaneously on all consistent metrics |
| Section 7, Corollary (L629–634) | `deterministic_nearPerfect_mechanism` | For any `ε ∈ (0, 1)`, there exists `D > 0` and a deterministic mechanism outputting a partial matching of exact size `⌈(1 - ε) n⌉` with distortion `≤ D (log n + 1)²` simultaneously on all consistent metrics |
| Appendix A (`app:bos`, L670–682) | `bostonMechanism`, `bostonSize`, `bostonMechanism_distortion_eps`, `bostonMechanism_distortion_lower_bound` | Boston mechanism achieves cost `2^k - 1 + ε` vs. optimal cost `1 + ε` on `n = 1 + k(k-1)/2` agents (`k ≥ 2`), establishing a `2^{Ω(√n)}` worst-case distortion lower bound |

## Upstream Declarations Reused

- **CslibFrontier**:
  - `Cslib.GameTheory.RandomAssignment.Profile`, `serialDictatorship`, `serialDictatorship_taken_before`, `serialDictatorship_rank_le_of_lt` (`CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship`)
  - `Cslib.Algorithms.Lean.StableMatching.Matching`, `Instance.deferredAcceptance`, `isStable_deferredAcceptance`, `MatchingMechanism.isProposerStrategyProof_deferredAcceptance` (`CslibFrontier.Algorithms.Lean.StableMatching.{DeferredAcceptance,Incentives}`)
  - `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`, `bipartiteMatching_correct`, `IsMatching`, `VertexCover.size` (`CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching`)
  - `Cslib.Probability.PMF.pi`, `pi_apply`, `mem_support_pi_iff`, `pi_map_eval`, `pi_sum_ge_mean_add`, `pi_sum_ge_le_exp`, `toOuterMeasure_apply_toReal`, `toOuterMeasure_toReal_add_compl`, `toOuterMeasure_toReal_pos_iff` (`CslibFrontier.Probability.{Product,Concentration,Chernoff,PMF.Event}`)
- **Mathlib**: `PseudoMetricSpace`, `doublyStochastic`, `mem_doublyStochastic`, `doublyStochastic_eq_convexHull_permMatrix`, `Finset.all_card_le_biUnion_card_iff_exists_injective`, `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Reachable`, `Tuple.sort`, `PMF`.

## Build & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2305_12119
lake exe axioms --module Papers.arxiv_2305_12119
lake exe runLinter --no-build
```
