# Online Fair Division with Arbitrary Entitlements (`arXiv:2304.08864`)

Lean 4 formalization of *Online fair division with arbitrary entitlements* by Kushagra Chatterjee,
Biswadeep Sen, and Yuhao Wang (`arXiv:2304.08864`).

**Scope:** All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`. Theorems 1–12 and the Section 4 game-tree
representation (including the Figure 1 worked example) are proved in full; **Theorem 13**
(`main.tex:612-614`, `arXiv:2304.08864`), which asserts that Weighted Balanced LIKE is ex-ante
envy-free under arbitrary entitlements, is **refuted** by public counterexample theorems under
standard Lean axioms (see [Refuted Key Results](#refuted-key-results) and
[Formalization Notes](#formalization-notes) below). No downstream results in the paper depend on
Theorem 13.

## Source & Attribution

- **Title**: *Online fair division with arbitrary entitlements*
- **Author(s)**: Kushagra Chatterjee, Biswadeep Sen, Yuhao Wang
- **Copyright**: Copyright © 2023 Kushagra Chatterjee, Biswadeep Sen, Yuhao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08864 (`arXiv:2304.08864`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2304_08864.Defs` | Entitlements, `0/1` and general additive valuations, sincere binary bidding, online trace PMFs, Weighted LIKE / LIKE, Weighted Balanced LIKE / Balanced LIKE, fairness and strategy-proofness predicates. |
| `Papers.arxiv_2304_08864.GameTree` | Section 4 game-tree representation (`nodeLabel`, `edgeWeight`, `pathProb`, `receivedStates`), node counts (`(n + 1)^k` and `(n + 1)^k.val` at height `k.val + 1`), path-probability identity, and Figure 1 verification (`1/2`). |
| `Papers.arxiv_2304_08864.StrategyProof` | Theorems 1, 2, 3, 4, 9, and 10: dominant strategy-proofness of Weighted LIKE / LIKE, adaptive and dominant strategy-proofness of 2-agent Weighted Balanced LIKE / Balanced LIKE with `0/1` utilities, and non-strategy-proofness counterexamples for `n ≥ 3` (`0/1` utilities) and `n = 2` (general utilities). |
| `Papers.arxiv_2304_08864.BalancedLikeExAnte` | Theorem 6 (ex-ante part): ex-ante envy-freeness of equal-entitlement Balanced LIKE for arbitrary `n`, `m`, and `0/1` utilities via a 3-atom forward cone invariant, plus equal-entitlement corollary for Weighted Balanced LIKE. |
| `Papers.arxiv_2304_08864.EnvyFree` | Theorems 5, 6 (ex-post `EF1` and combined), 7, 8, 11, 12 (ex-post `WEF1`, sharp `1 / w_j` bound, `1 ≤ w_j` specialization, and `+ 1` discrepancy witness for `w_j < 1`), and refutation of Theorem 13 plus ex-ante bounded weighted envy (`1 / w_j`). |
| `Papers.arxiv_2304_08864` | Public umbrella importing all five modules. |

## Theorem Correspondence

All Lean declarations live in `namespace Papers.arxiv_2304_08864`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`L410`, ) | `Papers.arxiv_2304_08864.like_isStrategyProof` | Proved (generalizes to general nonnegative utilities & dominant strategy via Theorem 9) |
| Theorem 2 (`L414`, ) | `Papers.arxiv_2304_08864.balancedLike_two_agents_isStrategyProof` | Proved (corollary of Theorem 10) |
| Theorem 3 (`L424`, ) | `Papers.arxiv_2304_08864.balancedLike_not_strategyProof_three_agents`, `Papers.arxiv_2304_08864.balancedLike_not_strategyProof_of_three_le` | Proved (`9/8 < 5/4`, generalized to all `n ≥ 3`) |
| Theorem 4 (`L432`, ) | `Papers.arxiv_2304_08864.balancedLike_not_strategyProof_general_utilities` | Proved (`1/2 < 3/4`) |
| Theorem 5 (`L480`) | `Papers.arxiv_2304_08864.like_isExAnteEnvyFree` | Proved (corollary of Theorem 11) |
| Theorem 6 (`L484`) | `Papers.arxiv_2304_08864.balancedLike_isExAnteEnvyFree`, `Papers.arxiv_2304_08864.balancedLike_isExPostEF1`, `Papers.arxiv_2304_08864.balancedLike_exAnte_and_exPost_fair` | Proved for all `n, m` and `0/1` utilities |
| Theorem 7 (`L490`) | `Papers.arxiv_2304_08864.like_not_exPostBoundedEnvyFree`, `Papers.arxiv_2304_08864.weightedLike_not_exPostBoundedWeightedEnvyFree` | Proved (generalized to arbitrary `w : Entitlements 2`) |
| Theorem 8 (`L498`) | `Papers.arxiv_2304_08864.balancedLike_not_boundedEnvyFree_general` | Proved (both ex-ante and ex-post unbounded envy) |
| Section 4 Game Tree & Figure 1 (`L534-547`) | `Papers.arxiv_2304_08864.card_nodes_at_height`, `Papers.arxiv_2304_08864.card_receivedStates`, `Papers.arxiv_2304_08864.pathProb_eq_tracePMF_toReal`, `Papers.arxiv_2304_08864.expectedUtility_weightedBalancedLike_eq_sum_pathProb`, `Papers.arxiv_2304_08864.figure1_item2_expectedUtility` | Proved |
| Theorem 9 (`L551`) | `Papers.arxiv_2304_08864.weightedLike_isDominantStrategyProof`, `Papers.arxiv_2304_08864.weightedLike_isStrategyProof` | Proved (dominant strategy, general nonnegative utilities) |
| Theorem 10 (`L560`) | `Papers.arxiv_2304_08864.wblTwoValue_adaptive_le_sincere`, `Papers.arxiv_2304_08864.weightedBalancedLike_two_agents_isDominantStrategyProof`, `Papers.arxiv_2304_08864.weightedBalancedLike_two_agents_isStrategyProof` | Proved (all positive `w_0, w_1 > 0`, adaptive & dominant strategy) |
| Theorem 11 (`L587`) | `Papers.arxiv_2304_08864.weightedLike_isExAnteWeightedEnvyFree` | Proved (general nonnegative utilities) |
| Theorem 12 (`L604`) | `Papers.arxiv_2304_08864.weightedBalancedLike_isExPostWEF1`, `Papers.arxiv_2304_08864.weightedBalancedLike_exPost_weightedEnvy_le_inv`, `Papers.arxiv_2304_08864.weightedBalancedLike_isExPostBoundedWeightedEnvyFree`, `Papers.arxiv_2304_08864.weightedBalancedLike_isExPostBoundedWeightedEnvyFree_one_of_one_le`, `Papers.arxiv_2304_08864.weightedBalancedLike_not_exPostBoundedWeightedEnvyFree_one` | Proved in sharp `WEF1` / `1 / w_j` form (`+ 1` requires `1 ≤ w_j`; see Formalization Notes) |
| Theorem 13 (`L612-620`) | `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree`, `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item`, `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_two_items`, `Papers.arxiv_2304_08864.weightedBalancedLike_two_items_arbitrary_tiebreak_not_exAnteWeightedEnvyFree`, `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteUnweightedEnvyFree` | **Refuted** (see Refuted Key Results & Formalization Notes) |

## Refuted Key Results

- **Theorem 13 (`main.tex:612-614`, `arXiv:2304.08864`)**: Asserts that the Weighted Balanced LIKE mechanism is envy-free ex-ante under arbitrary positive entitlements and `0/1` utilities. Under all standing and local hypotheses of the paper (witnessed non-vacuously by `Papers.arxiv_2304_08864.standingHypotheses_nonempty_witness`), this statement is false for **every** unequal entitlement profile `w : Entitlements 2` (`w.weight 0 ≠ w.weight 1`):
  - `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree`: concrete counterexample using the Figure 2 entitlements `w = (60, 40)` (`main.tex:583`) and `m = 1` item valued at `1` by both agents, where `(1/2)/40 = 1/80 > 1/120 = (1/2)/60`.
  - `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item`: general 1-item disproof for every `w : Entitlements 2` with `w.weight 0 ≠ w.weight 1`.
  - `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_two_items`: general 2-item disproof for every `w : Entitlements 2` with `w.weight 0 ≠ w.weight 1`, where both agents deterministically receive one item (`E[u_i(A_j)] = 1` for all `i, j`).
  - `Papers.arxiv_2304_08864.weightedBalancedLike_two_items_arbitrary_tiebreak_not_exAnteWeightedEnvyFree`: shows on `m = 2` items that the counterexample persists under **any** round-0 tie-breaking probability `p ∈ [0, 1]` (including entitlement-proportional tie-breaking), via `Papers.arxiv_2304_08864.wblTwoItemArbitraryTiebreakPMF`.
  - `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteUnweightedEnvyFree`: shows that unweighted ex-ante envy-freeness also fails (`w = (1, 2)`, `m = 3` yields `E[u_0(A_0)] = 1 < 2 = E[u_0(A_1)]`).

Downstream results not formalized (depend on refuted Theorem 13): None.

## Formalization Notes

1. **Theorem 13 (`main.tex:612-620`, `arXiv:2304.08864`):** The proof sketch in `main.tex:615-620` cites the equal-entitlement argument of Aleksandrov et al. (IJCAI 2015) and asserts that each item is assigned uniformly at random among the lowest normalized-load bidders; however, under all standing and local hypotheses (non-vacuously inhabited by `Papers.arxiv_2304_08864.standingHypotheses_nonempty_witness`), breaking the initial `0 / w_0 = 0 / w_1 = 0` tie uniformly gives equal expected utilities `(1/2, 1/2)` on `m = 1` item, which cannot match unequal weights `w_0 ≠ w_1` (`Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree`, `Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_one_item`). More strongly, on `m = 2` items valued at `1` by both agents, the round-0 loser has strictly smaller load `0 < 1 / w_winner` at round 1 and deterministically wins item 1, giving expected utilities `(1, 1)` (`Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteWeightedEnvyFree_of_ne_two_items`) regardless of the round-0 tie-breaking probability `p ∈ [0, 1]` (`Papers.arxiv_2304_08864.weightedBalancedLike_two_items_arbitrary_tiebreak_not_exAnteWeightedEnvyFree`), and unweighted ex-ante envy-freeness also fails on `w = (1, 2), m = 3` (`Papers.arxiv_2304_08864.weightedBalancedLike_not_exAnteUnweightedEnvyFree`). Consequently, exact ex-ante weighted envy-freeness does not hold for Weighted Balanced LIKE whenever entitlements are unequal. Two true positive companions are formalized alongside the refutations:
   - Ex-ante bounded weighted envy `E[u_i(A_j)] / w_j ≤ E[u_i(A_i)] / w_i + 1 / w_j` holds unconditionally for all `w : Entitlements n` and `0/1` utilities (`Papers.arxiv_2304_08864.weightedBalancedLike_exAnte_weightedEnvy_le_inv`).
   - Exact ex-ante weighted envy-freeness holds whenever all entitlements are equal (`Papers.arxiv_2304_08864.weightedBalancedLike_isExAnteWeightedEnvyFree_of_equal`).
2. **Theorem 12 (`main.tex:604-610`, `arXiv:2304.08864`):** The theorem statement asserts that Weighted Balanced LIKE is bounded envy-free ex-post. Its proof at `main.tex:609` writes the bound `u_i(A_j) / w_j ≤ u_i(A_i) / w_i + 1`. Because the last liked item `g ∈ A_j` contributes `1 / w_j` to `u_i(A_j) / w_j`, the sharp ex-post guarantee is `WEF1` (`Papers.arxiv_2304_08864.weightedBalancedLike_isExPostWEF1`) and the additive bound `u_i(A_j) / w_j ≤ u_i(A_i) / w_i + 1 / w_j` (`Papers.arxiv_2304_08864.weightedBalancedLike_exPost_weightedEnvy_le_inv`), which yields a uniform `m`-independent bound `B = max_j (1 / w_j)` (`Papers.arxiv_2304_08864.weightedBalancedLike_isExPostBoundedWeightedEnvyFree`) and specializes to `+ 1` whenever `∀ j, 1 ≤ w.weight j` (`Papers.arxiv_2304_08864.weightedBalancedLike_isExPostBoundedWeightedEnvyFree_one_of_one_le`). When `w_j < 1`, the literal `+ 1` bound does not hold, as witnessed by `Papers.arxiv_2304_08864.weightedBalancedLike_not_exPostBoundedWeightedEnvyFree_one` (`w = (1/2, 1/2)`, `m = 1`, where weighted envy is `2 > 1`).
3. **Theorem 11 (`main.tex:587-603`, `arXiv:2304.08864`):** The proof at `main.tex:596-600` writes equality `P(F_k, j) / w_j = P(F_k, i) / w_i`; when agent `j` does not bid on item `k`, `P(F_k, j) = 0 ≤ P(F_k, i) / w_i`, so the inequality holds without modification (`Papers.arxiv_2304_08864.weightedLike_isExAnteWeightedEnvyFree`).
4. **Valuation model and Table 1:** General additive utilities are represented by `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation n m ℝ` (nonnegative marginal item weights) with sincere binary bidding `bids i k = true ↔ 0 < W.weight i k`. Minor typographical label inconsistencies in Table 1 (`main.tex:520-529`) do not affect any theorem statement.

## Upstream Reuse

This formalization directly reuses the following upstream declarations from `Cslib` and `CslibFrontier` (alongside `Mathlib`):

- `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`)
- `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation` (`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`)
- `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.IsEF1` (`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`)
- `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`)
- `Cslib.Probability.PMF.sum_toReal` (`CslibFrontier.Probability.PMF`)
