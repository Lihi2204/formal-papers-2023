# Formalization of `arXiv:2301.02210v1` (*A Repulsive Bounded-Confidence Model of Opinion Dynamics in Polarized Communities*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below apply to the compiled source `ex_article.tex` (`arXiv:2301.02210v1`, submitted 2023-01-05). Compiling Lean 4 counterexamples on genuine `SignedOpinionNetwork` and community-spread carriers are formalized in [`Errata.lean`](Papers/arxiv_2301_02210/Errata.lean), and amended statements are proved in [`StepComparison.lean`](Papers/arxiv_2301_02210/StepComparison.lean) and [`SpreadMetrics.lean`](Papers/arxiv_2301_02210/SpreadMetrics.lean).

### 1. Missing completeness assumption in `lemma:order` and `cor:order`

- **Source location**: `ex_article.tex`, Section 4 (`lemma:order`, lines 259–309; `cor:order`, lines 311–317).
- **Note**: Unlike `cor:lowest` (line 320) and `lemma:gapwidth` (line 372), which explicitly assume $G$ is the complete graph, `lemma:order` and `cor:order` state their hypotheses only for *"a network with $n$ nodes and $m$ edges ... [where] every edge in $G$ is repulsive"*. Without completeness, even in a connected purely repulsive network, a strictly highest node can be overtaken in one timestep by a lower node that receives an extra upward push from a neighbor not adjacent to the highest node. (In addition, the displayed equations for $U_j(t)$ and $L_j(t)$ on lines 285–286 print $U_i(t)$ and $L_i(t)$ in place of $U_j(t)$ and $L_j(t)$.)
- **Counterexamples (`Errata.lean`)**:
  - `lemma_order_noncomplete_disconnected_counterexample`: on `Fin 3` with `attractive = ⊥`, single repulsive edge `1 ~ 2`, `c = 1`, and `x = ![2/10, 1/10, 0]`, node `0` is strictly highest (`2/10`), yet after one step `repulsiveStep G 1 x 0 = 2/10 < 11/20 = repulsiveStep G 1 x 1`.
  - `lemma_order_noncomplete_connected_counterexample`: on `Fin 4` with the connected purely repulsive path `0 - 3 - 2 - 1`, `c = 1`, and `x = ![1/2, 2/5, 39/100, -10]`, node `0` is strictly highest (`1/2`), yet `repulsiveStep G 1 x 0 = 1/2 < 895/1000 = repulsiveStep G 1 x 1`.
- **Amended declarations (`StepComparison.lean`)**: `completeRepulsive_step_highest_strict` and `completeRepulsive_step_argmax_strict` assume `SignedOpinionNetwork.completeRepulsive V` and `0 < c`.

### 2. Missing completeness and tie-breaking in `lemma:max`

- **Source location**: `ex_article.tex`, Section 4 (`lemma:max`, lines 327–358).
- **Note**: Two hypotheses needed for the stated inequalities are omitted:
  1. **Completeness**: As in `lemma:order`, the statement assumes an arbitrary purely repulsive network with $n$ nodes and $m$ edges rather than the complete graph. On a non-complete connected path, the lower bound $2c / (2 + |L_{ij}(t)| + |L'_{ji}(t)|)$ can fail because an absent repulsive edge removes downward pressure from $i$.
  2. **Tie-breaking at the second-highest opinion**: When another node shares the same opinion as $j$, the index tie-breaking rule in `eq:distancescaling` (lines 123 and 205–206) can place a tied node with larger index into $U_j(t)$, making the cross-repulsive set $W_{ij}(t) = L_i(t) \cap U_j(t)$ nonempty contrary to line 335 and violating the stated upper bound.
- **Counterexamples (`Errata.lean`)**:
  - `lemma_max_noncomplete_counterexample`: on the connected repulsive path `0 - 1 - 2` (`Fin 3`, `c = 1`, `x = ![9/10, 8/10, 7/10]`), node `0` is strictly highest, `1` is the unique highest node within `1` of `0`, and `|L_{01}| = 0, |L'_{10}| = 1`, yet `x_0(1) - x_1(1) = 11/20 < 2/3`.
  - `lemma_max_tie_counterexample`: on `SignedOpinionNetwork.completeRepulsive (Fin 3)` with `c = 1` and `x = ![1/2, 0, 0]` (`i = 0`, `j = 1`), `|L_{01}| = |L'_{10}| = 0` gives a claimed upper bound of `1`, whereas `x_0(1) - x_1(1) = 4/3 > 1`.
- **Amended declaration (`StepComparison.lean`)**: `completeRepulsive_step_second_highest_bounds` assumes `SignedOpinionNetwork.completeRepulsive V`, `0 < c`, `j ≠ i`, and maximal tie-breaking `∀ k, x k = x j → k ≤ j` (ensuring `crossRep G c x i j = ∅`), together with equality lemmas `completeRepulsive_step_second_highest_eq_of_uniqueLower_empty` and `completeRepulsive_step_second_highest_eq_c_of_empty`.

### 3. Sign reversal, set-index typo, completeness, and tie-breaking in `cor:min`

- **Source location**: `ex_article.tex`, Section 4 (`cor:min`, lines 360–366).
- **Note**: In addition to the same missing completeness and minimal-index tie-breaking hypotheses as `lemma:max`, the displayed inequality on line 363 writes `x_i(t+1) - x_j(t+1)` (which is negative since $x_i(t) < x_j(t)$) instead of `x_j(t+1) - x_i(t+1)`, and writes `|U'_{ij}(t)|` (nodes in $U_i(t) \setminus U_j(t)$) rather than `|U'_{ji}(t)|` (nodes in $U_j(t) \setminus U_i(t)$).
- **Counterexample (`Errata.lean`)**: `cor_min_sign_and_set_counterexample` on `SignedOpinionNetwork.completeRepulsive (Fin 4)` with `c = 1`, `x = ![0, 1/2, 1, 1]`, `i = 0`, and `j = 1`: `x_0(1) - x_1(1) = -5/8 < 0` contradicts the positive lower bound, and even after reversing the difference to `x_1(1) - x_0(1) = 5/8`, we have `|U_{01}| = 0` and `|U'_{01}| = 1` (since `1 ∈ U_0 \ U_1`), yielding `5/8 < 2/3 = 2c / (2 + |U_{01}| + |U'_{01}|)`, whereas the corrected set `|U'_{10}| = 2` yields the valid interval `1/2 ≤ 5/8 ≤ 1`.
- **Amended declaration (`StepComparison.lean`)**: `completeRepulsive_step_second_lowest_bounds` (with `x_j(t+1) - x_i(t+1)`, `uniqueUpperRep G c x j i`, completeness, `0 < c`, `j ≠ i`, and tie-breaking `∀ k, x k = x j → j ≤ k`).

### 4. Tied-opinion counterexample to `lemma:gapwidth`

- **Source location**: `ex_article.tex`, Section 4 (`lemma:gapwidth`, lines 372–425).
- **Note**: The lemma assumes only strict separation `¬∃ k, x_i(t) > x_k(t) > x_j(t)`, while the proof (line 380) asserts `W_{ij}(t) = W_{ji}(t) = ∅`. When another node ties the value $x_j(t)$ (or $x_i(t)$) with an intermediate vertex index under `eq:distancescaling`, `W_{ij}` or `W_{ji}` need not be empty and `|x_i(t+1) - x_j(t+1)|` can exceed $c$. (Additionally, the intermediate proof lines 410–416 display group averages $\overline{U'_{ij}}(t)$, $\overline{L_{ij}}(t)$, $\overline{U_{ij}}(t)$, $\overline{L'_{ji}}(t)$ that require those sets to be nonempty, though the concluding step-gap bound holds unconditionally once ties are properly broken.)
- **Counterexample (`Errata.lean`)**: `lemma_gapwidth_tie_counterexample` on `SignedOpinionNetwork.completeRepulsive (Fin 3)` with `c = 1`, `x = ![0, 0, 1/2]`, `i = 2`, and `j = 0`: no vertex lies strictly between `0` and `1/2`, yet `|x_2(1) - x_0(1)| = 4/3 > 1`.
- **Amended declarations (`StepComparison.lean`, `CompleteSpanBound.lean`)**: `completeRepulsive_step_gap_le` makes tie-breaking explicit (`∀ k, x k = x i → i ≤ k` and `∀ k, x k = x j → k ≤ j`, with `0 < c`), and `CompleteSpanBound.lean` handles both distinct-opinion adjacent pairs and tied-opinion adjacent pairs uniformly in `noGapGt_repulsiveStep_completeRepulsive`.

### 5. Counterexamples to the conjectured mixed-graph span bound

- **Source location**: `ex_article.tex`, Section 4 (lines 451–458, `\begin{theorem} ... \end{theorem}` with `\begin{proof}[Intuition]`).
- **Note**: Introduced on line 451 as *"we suspect based on numerics that the following theorem is also true"*, the conjectured bound
  $$\max_{i,j \in V} \{x_i(T) - x_j(T)\} \leq \max\left\{\max_{i,j \in V} \{x_i(0) - x_j(0)\},\; m c\right\}$$
  does not hold in general on networks with both attractive and repulsive edges or on non-complete networks (whether $m$ denotes total edges or repulsive edges $m_r$). Even when all initial opinions are within confidence $c$ (in a disconnected graph) or within $mc$ (in a connected mixed graph), an unlinked or attractively anchored vertex outside a repulsive pair can widen the terminal span beyond $\max(\text{span}(x_0), mc)$.
- **Counterexamples (`Errata.lean`)**:
  - `mixed_span_bound_disconnected_counterexample`: on `Fin 3` (`attractive = ⊥`, single repulsive edge `1 ~ 2`, so `m = m_r = 1`, `c = 1`, `x₀ = ![9/10, 0, 0]`), all initial pairwise distances are `< 1`, the trajectory stabilizes at `t = 1` at `xT = ![9/10, -1/2, 1/2]`, and `opinionSpan xT = 7/5 > 1 = max (opinionSpan x₀) (m * c)`.
  - `mixed_span_bound_connected_counterexample`: on `Fin 3` with connected mixed graph (`attractive` edge `0 ~ 1`, `repulsive` edge `0 ~ 2`, so `m = 2`, `m_r = 1`, `c = 1`, `x₀ = ![1/10, 19/10, 1/5]`), `opinionSpan x₀ = 9/5 < 2`, the trajectory stabilizes at `t = 1` at `xT = ![-7/20, 19/10, 13/20]`, and `opinionSpan xT = 9/4 > 2 = max (opinionSpan x₀) (m * c)`.

### 6. Out-group spread normalization denominator typo

- **Source location**: `ex_article.tex`, Section 5.2 (display for $\mathcal{O}_T$, line 627).
- **Note**: The inner normalization factor preceding $\sum_{\ell \in V \setminus k_i} |x_j(T) - x_\ell(T)|$ is typeset as $\frac{1}{|k| - |k_i|}$ (where $|k|$ is the number of communities) rather than $\frac{1}{|V| - |k_i|}$ (the number of out-of-group vertices $|V \setminus k_i|$ summed over). When $|k_i| = |k|$, the literal denominator vanishes; when $|k_i| > |k|$, it becomes negative, making the literal formula negative on separated communities.
- **Counterexamples (`Errata.lean`)**:
  - `outGroupSpreadLiteralTypo_fin4_eq_zero`: on `Fin 4 → Fin 2` with two communities of size `2` and `x = ![0, 0, 1, 1]`, `|K| - |k_i| = 0` so `outGroupSpreadLiteralTypo κ x = 0`, whereas the corrected out-group average distance `outGroupSpread κ x` equals `1`.
  - `outGroupSpreadLiteralTypo_fin6_lt_zero`: on `Fin 6 → Fin 2` with two communities of size `3` and separated group opinions `0` vs `1`, `|K| - |k_i| = -1` gives `outGroupSpreadLiteralTypo κ x = -3 < 0`, whereas `outGroupSpread κ x = 1`.
- **Amended declaration (`SpreadMetrics.lean`)**: `outGroupSpread` normalizes by `(Finset.univ \ groupNodes κ k).card` (`= |V| - |k_i|`, proved in `card_sdiff_groupNodes`).

## Source & Attribution

- **Title**: *A Repulsive Bounded-Confidence Model of Opinion Dynamics in Polarized Communities*
- **Author(s)**: Claudia Kann, Michelle Feng
- **Copyright**: Copyright © 2023 Claudia Kann, Michelle Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02210 (`arXiv:2301.02210v1`, submitted 2023-01-05); arXiv `math.DS` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, analytical propositions/lemmas/corollaries/theorems, three-node comparison examples, random-network probability measures, and opinion-clustering metrics in `ex_article.tex` (`arXiv:2301.02210v1`, Sections 2.2, 3, 4, and 5). All Lean declarations are isolated inside `namespace Papers.arxiv_2301_02210` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or external axiomatized pillars.

Upfront scope notes:

1. **Statement repairs and refuted conjecture**: Several intermediate claims in Section 4 (`lemma:order`, `cor:order`, `lemma:max`, `cor:min`, `lemma:gapwidth`) and the out-group spread display in Section 5.2 (`\mathcal{O}_T`) omit completeness, tie-breaking, or exact index/sign conventions needed for universal validity, and the conjectured mixed-graph span bound (`ex_article.tex`, lines 453–458) admits counterexamples. Amended theorems are proved in [`StepComparison.lean`](Papers/arxiv_2301_02210/StepComparison.lean) and [`SpreadMetrics.lean`](Papers/arxiv_2301_02210/SpreadMetrics.lean), and compiling counterexamples on genuine carriers appear in [`Errata.lean`](Papers/arxiv_2301_02210/Errata.lean) with full source-pinned details in `## Formalization Notes`.
2. **Numerical simulations**: The Monte Carlo simulation sweeps and figures in Section 5 (Erdős–Rényi and Stochastic Block Model heat maps and time-series plots) are empirical experiments rather than theorems and are not simulated in Lean; the exact probability laws (`erSignedPairMeasure`, `sbmSignedPairMeasure`), closed-form edge-sign formulas, `ρ = 1` reduction, and spread/clustering metrics used in Section 5 are formalized in full.

## Canonical Upstream Carriers

- **Signed networks**: `SignedOpinionNetwork` pairs two disjoint `SimpleGraph V` instances (`Mathlib.Combinatorics.SimpleGraph.Basic`) for attractive and repulsive edges.
- **Random graphs**: Signed Erdős–Rényi and Stochastic Block Model laws are built as product probability measures (`MeasureTheory.Measure.prod`) over `SimpleGraph.binomialRandom` (`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs`) and `SimpleGraph.inhomogeneousRandomMeasure` (`PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous`).

## Section-to-Module Map

| Source Section (`ex_article.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.2 (`ssec:bc_bg`, `eq:HK1`, `eq:HK2`), Sec. 3 (`sec:model`, `eq:distancescaling`, `eq:update`), Sec. 4 (`|M_{ij}| ≤ c`) | [`Defs.lean`](Papers/arxiv_2301_02210/Defs.lean) | `SignedOpinionNetwork`, `adjEntry`, `ofGraphs`, `completeRepulsive`, `hkStep`, `hkStepAlt`, `hkStep_eq_hkStepAlt`, `scaledForce`, `repulsiveDenom`, `naiveRepulsiveStep`, `repulsiveStep`, `repulsiveTrajectory`, `repulsiveStep_eq_hkStepAlt_of_repulsive_eq_bot`, `abs_scaledForce_le`, `abs_repulsiveStep_sub_le` |
| Sec. 5.1–5.2 (Opinion spread & clustering metrics $\mathcal{I}_T, \mathcal{O}_T, \mathcal{PS}_T$) | [`SpreadMetrics.lean`](Papers/arxiv_2301_02210/SpreadMetrics.lean) | `opinionSpan`, `opinionSpan_eq_sup_abs`, `opinionSpread`, `groupNodes`, `card_sdiff_groupNodes`, `inGroupSpread`, `outGroupSpread`, `proportionalSpread`, `exists_fin4_consensus_proportionalSpread_eq_zero`, `exists_fin4_injective_proportionalSpread_pos` |
| Sec. 5.1–5.2 (`eq:ER`, `eq:SBM`, `ρ = 1` ER reduction) | [`RandomNetworks.lean`](Papers/arxiv_2301_02210/RandomNetworks.lean) | `signedEdgeEntry`, `signedEdgeEntry_eq_ofGraphs_adjEntry`, `erSignedPairMeasure`, `erSignedPairMeasure_edge_{zero,one,neg_one,prob_sum}`, `sbmEdgeProb`, `sbmRandomMeasure`, `sbmRandomMeasure_one`, `sbmSignedPairMeasure`, `sbmSignedPairMeasure_one`, `sbmSignedPairMeasure_{within,cross}_edge_{zero,one,neg_one}`, `exists_sbmSignedPairMeasure_ne_erSignedPairMeasure` |
| Sec. 3 (`fig:threenode_broken`, `fig:widthexample`), Sec. 4 (Prop. 1 width witness) | [`ThreeNode.lean`](Papers/arxiv_2301_02210/ThreeNode.lean) | `threeNodeTriangle`, `threeNode_naive_not_convergent`, `threeNode_scaled_converges_one_step`, `threeNode_scaled_tendsto`, `threeNode_scaled_limit_within_confidence_and_distinct`, `threeNode_width_expansion`, `twoNode_completeRepulsive_width_expansion` |
| Sec. 4 (2-node Prop., `lemma:average` / `eq:average`, `lemma:grouping`, HK non-expansion) | [`StepAveraging.lean`](Papers/arxiv_2301_02210/StepAveraging.lean) | `twoNode_stabilizes`, `card_two_converges_and_span_le`, `posNeighbors`, `upperRepNeighbors`, `lowerRepNeighbors`, `activeNeighbors`, `repulsiveStep_eq_average`, `groupAvg`, `repulsiveStep_eq_grouping`, `opinionSpan_repulsiveStep_le_of_repulsive_eq_bot` |
| Sec. 4 (`lemma:order`, `cor:order`, `cor:lowest`, `lemma:max`, `cor:min`, `lemma:gapwidth`) | [`StepComparison.lean`](Papers/arxiv_2301_02210/StepComparison.lean) | `commonUpperRep`, `uniqueUpperRep`, `commonLowerRep`, `uniqueLowerRep`, `crossRep`, `completeRepulsive_step_highest_strict`, `completeRepulsive_step_argmax_strict`, `completeRepulsive_step_lowest_strict`, `completeRepulsive_step_argmin_strict`, `completeRepulsive_step_second_highest_bounds`, `completeRepulsive_step_second_lowest_bounds`, `completeRepulsive_step_gap_le` |
| Sec. 4 (`thm:width` span invariant & upper bound) | [`CompleteSpanBound.lean`](Papers/arxiv_2301_02210/CompleteSpanBound.lean) | `NoGapGt`, `noGapGt_of_forall_abs_sub_lt`, `opinionSpan_le_of_noGapGt`, `inf'_sub_sup'_le_of_noGapGt`, `noGapGt_repulsiveStep_completeRepulsive`, `completeRepulsive_trajectory_opinionSpan_le` |
| Sec. 4 (`thm:width`: convergence & exact terminal width `(n - 1)c`) | [`CompleteWidth.lean`](Papers/arxiv_2301_02210/CompleteWidth.lean) | `completeRepulsive_converges_and_span` |
| Sec. 4 & Sec. 5.2 (Compiled-source counterexamples & typo check) | [`Errata.lean`](Papers/arxiv_2301_02210/Errata.lean) | `lemma_order_noncomplete_{disconnected,connected}_counterexample`, `lemma_max_{noncomplete,tie}_counterexample`, `cor_min_sign_and_set_counterexample`, `lemma_gapwidth_tie_counterexample`, `mixed_span_bound_{disconnected,connected}_counterexample`, `outGroupSpreadLiteralTypo*` |

## Building

From the repository root:

```bash
lake build
```
