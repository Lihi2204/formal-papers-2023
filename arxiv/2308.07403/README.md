# A Fast Algorithm for All-Pairs-Shortest-Paths Suitable for Neural Networks (`arXiv:2308.07403v1`)

## Source & Attribution

- **Title**: *A fast algorithm for All-Pairs-Shortest-Paths suitable for neural networks*
- **Author(s)**: Markus Meister
- **Copyright**: Copyright © 2023 Markus Meister (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07403v1 (`arXiv:2308.07403v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview

This package formalizes the mathematical results of `arXiv:2308.07403v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

The formalization covers all analytical results in the paper:

- **Unweighted directed graphs (Abstract, Section 2.1, Section 3.1.1, Section 3.1.3)**: matrix-power walk counts, spectral-radius convergence threshold $\gamma < \gamma_c = 1 / \lambda_{\max}$, Neumann series expansion, sharp global recovery $\lceil R_{ij}(\gamma) \rceil = D_{ij}$ for small $\gamma > 0$, necessary redundant-path bound $\gamma < 1 / N_{ij}^{(D_{ij})}$, unique-walk exactness, and formal counterexamples + sharp repairs for literal Eqs. (7)–(8).
- **Positive-integer-weighted and positive-real-weighted directed graphs (Sections 2.2–2.3 and Eq. (2))**: weight-grouped step-matrix powers, global recovery $\lceil R_{ij}(\gamma) \rceil = D_{ij}$ for positive integer weights, positive-real walk series, asymptotic leading-term dominance $Y_{ij}(\gamma)/\gamma^{D_{ij}} \to N_{ij}^{(D_{ij})}$, and the zero-gain limit $\lim_{\gamma \to 0^+} R_{ij}(\gamma) = D_{ij}$.
- **Machine precision, greedy descent, analog circuits, and communicability (Sections 3.1.2, 3.2–3.3, 4, 5, and 6.1)**: machine-precision and bit-depth inequalities, exact greedy shortest-path descent, global-implies-local correctness, strict local-vs-global separation on the $2 \times 2$ grid $C_4$, weighted local correctness for positive real weights, exact steady-state solution and unit-impulse response $v_i = \gamma^{1 + R_{is}(\gamma)}$ of the recurrent linear analog network, and resolvent-based total communicability identities and brackets.

**Scope note**: Numerical experiments, empirical plots, and Python `scipy` wall-clock timing comparisons (Figures 1–3 and the empirical discussion in Section 4) are computational benchmarks rather than mathematical theorems and are outside the scope of formal proof. For Figure 1B/G (Section 3.2), the qualitative separation between local and global accuracy is proved analytically on the $2 \times 2$ grid graph `gridTwoByTwoDigraph` ($C_4$).

### Reused Upstream Components

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree` (`Digraph.adjMatrix`)
- `CslibFrontier.Algorithms.ShortestPaths.Walk` and `CslibFrontier.Algorithms.ShortestPaths.Power` (`Cslib.Algorithms.ShortestPaths.walkWeight`, `NoNegCycle`, `IsShortestDistances`, `isShortestDistances_one_add_pow`, `exists_walk_of_one_add_pow`)
- `PaperLib.LinearAlgebra.Matrix.PerronReducible` (`Matrix.perronRoot`, `Matrix.perronRoot_eq_gelfandRadius`, `Matrix.exists_norm_pow_le_of_perronRoot_lt`)
- `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative` (`Matrix.exists_mulVec_eq_smul_of_nonneg`, `Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec`)

## Module Layout

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2308_07403.Defs` | Core definitions and semantic API (`paperAdjMatrix`, `walkCount`, `resolventMatrix`, `rDist`, `roundedRDist`, `criticalGain`, `totalCommunicability`, `AnalogNetworkEq`, tropical distances, global/local correctness) |
| `Papers.arxiv_2308_07403.Unweighted` | Unweighted walk powers, Perron–Frobenius critical gain, Neumann series, sharp global recovery, redundant-path necessity, unique-walk exactness, and counterexamples for literal Eqs. (7)–(8) |
| `Papers.arxiv_2308_07403.Weighted` | Positive-integer-weighted walk series and global recovery (plus counterexample for Eq. (12)), positive-real walk series, leading-term asymptotics, and $\gamma \to 0^+$ limit |
| `Papers.arxiv_2308_07403.LocalAndAnalog` | Machine precision and bit-depth bounds, greedy descent and $C_4$ local/global separation, weighted local correctness, analog recurrent circuit, total communicability, and non-vacuity witnesses |
| `Papers.arxiv_2308_07403` | Top-level umbrella re-exporting all four modules |

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2308_07403`.

| Paper Reference (`main.tex`) | Formalized Declaration(s) |
| --- | --- |
| Eq. (3) (`eq:adjacency`, `main.tex:135-140`), walk powers (`main.tex:147`) | `paperAdjMatrix`, `walkCount`, `paperAdjMatrix_pow_apply`, `isShortestDistances_unweighted`, `unweightedDist_eq_coe_iff` |
| Section 3.1.1, Eq. (18) (`eq:critical-gain`, `main.tex:307-317`) | `criticalGain`, `exists_eigenvalue_norm_eq_perronRoot`, `exists_nonneg_eigenvector_perronRoot`, `summable_smul_pow_iff_lt_criticalGain`, `perronRoot_paperAdjMatrix_le_maxOutDeg` |
| Eqs. (4)–(6) (`eq:inverse`, `eq:inverse-series`, `eq:Y-series`, `main.tex:153-160`) | `resolventMatrix_hasSum_of_mul_perronRoot_lt_one`, `resolventMatrix_apply_hasSum_walkCount`, `resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top` |
| Abstract (`main.tex:83`), Eqs. (8)–(10) (`eq:Y-brackets`, `eq:distance-function`, `eq:rounded-distance-function`, `main.tex:178-190`) | `ceil_div_log_eq_of_brackets`, `resolventMatrix_brackets_of_bound`, `exists_gamma_globallyCorrect_unweighted`, `rDist_eq_unweightedDist_of_unique_walk` |
| Section 3.1.3 (`main.tex:339-341`) | `lt_inv_shortestWalkCount_of_roundedRDist_eq` |
| Section 2.2, `main.tex:231`, Eqs. (11), (13)–(14) (`eq:Y-series-integer`, `eq:distance-function-integer`, `eq:rounded-distance-integer`, `main.tex:243-268`) | `intWeightStepMatrix_pow_apply`, `intWalkCount_le_maxOutDeg_pow`, `isShortestDistances_int`, `intDist_eq_coe_iff`, `intResolvent_hasSum_intWalkCount`, `intResolvent_brackets_of_bound`, `exists_gamma_globallyCorrect_intWeighted` |
| Eq. (2) (`eq:zero-gamma-limit`, `main.tex:122`), Section 2.3, Eqs. (15)–(17) (`eq:Y-series-positive`, `eq:distance function-positive`, `main.tex:275-287`) | `isShortestDistances_real`, `realWeightStepMatrix_pow_apply`, `realResolvent_hasSum_walks`, `tendsto_realResolvent_div_rpow_dist`, `tendsto_weightedRDist_zero`, `tendsto_unweightedRDist_zero` |
| Section 3.1.2 & Section 4, Eqs. (19)–(20) (`eq:gamma-precision`, `eq:longest-distance`, `main.tex:326,334,381-382`) | `gamma_gt_precision_bound_iff`, `exists_gamma_between_precision_and_critical_iff`, `bit_precision_lower_bound_iff` |
| Section 3.2, Eq. (21) (`eq:descent`, `main.tex:344-356`) | `exists_optimalUnweightedSuccessor`, `optimalUnweightedSuccessor_dist_eq`, `greedyDescent_reaches_goal_in_dist_steps`, `exists_rDistOptimalSuccessor`, `isLocallyCorrectUnweighted_of_isGloballyCorrectUnweighted`, `gridTwoByTwo_perronRoot_and_criticalGain`, `gridTwoByTwo_resolvent_closed_form`, `gridTwoByTwo_locallyCorrect_and_not_globallyCorrect` |
| Section 3.3 (`main.tex:365-369`) | `exists_optimalWeightedSuccessor`, `exists_gamma_locallyCorrect_realWeighted` |
| Section 5, Eqs. (22)–(26) (`eq:network-output`, `eq:network-input`, `eq:network-solution`, `main.tex:403-437`) | `inv_inv_smul_one_sub_eq`, `analogNetworkEq_iff_solution`, `analogNetwork_unitImpulse_eq_rpow_rDist`, `analogNetwork_output_strictAnti_rDist` |
| Section 6.1, Eqs. (27)–(28) (`main.tex:456,462`) | `totalCommunicability_eq_sum_rpow_rDist`, `totalCommunicability_brackets_of_bound`, `totalCommunicability_eq_sum_pow_dist_of_unique_walks` |
| Joint-hypothesis non-vacuity witnesses | `witness_unweighted_and_analog_nonvacuous`, `witness_realWeighted_nonvacuous` |

## Formalization Notes

Three local inequalities in Section 2 of `arXiv:2308.07403v1` require tightening to hold literally for all finite directed graphs; in each case, the paper's intended main conclusions (exact global recovery for sufficiently small $\gamma > 0$) remain true and are proved unconditionally under sharp sufficient hypotheses.

1. **Sufficient gain bound in Eq. (7) (`eq:gamma-max`, `main.tex:172`) and Eq. (12) (`eq:gamma-max-integer`, `main.tex:255`)**:
   - The condition $\gamma < 1 / N_{ij}^{(k)}$ for all $i, j, k$ is not sufficient by itself to imply the upper bracket $Y_{ij}(\gamma) < \gamma^{D_{ij} - 1}$ or exact rounding $\lceil R_{ij}(\gamma) \rceil = D_{ij}$: on the 3-vertex acyclic digraph `dagThreeDigraph` ($0 \to 1$, $1 \to 2$, $0 \to 2$, with $\lambda_{\max} = 0$ and $N_{ij}^{(k)} \le 1$ for all $i, j, k$), choosing $\gamma = 3/4$ satisfies $\gamma < 1 / N_{ij}^{(k)}$ whenever $N_{ij}^{(k)} > 0$, yet $Y_{2,0}(3/4) = 3/4 + (3/4)^2 = 21/16 \ge 1 = \gamma^{1 - 1}$ and $\lceil R_{2,0}(3/4) \rceil \ne D_{2,0} = 1$. This is formally proved in `Papers.arxiv_2308_07403.counterexample_eq_gamma_max_insufficient` and (for integer weights) `Papers.arxiv_2308_07403.counterexample_eq_gamma_max_integer_insufficient`.
   - Moreover, when quantified literally over all $k \in \mathbb{N}$, the condition $\gamma < 1 / N_{ij}^{(k)}$ admits no positive solution $\gamma > 0$ on graphs whose walk counts grow without bound (whenever $\lambda_{\max} > 1$): on the 3-vertex undirected path `pathThreeDigraph` ($0 \leftrightarrow 1 \leftrightarrow 2$), $N_{1,1}^{(2m)} = 2^m \to \infty$. This is proved in `Papers.arxiv_2308_07403.counterexample_eq_gamma_max_unsatisfiable`.
   - **Sharp repair**: Requiring $0 < \gamma$ and $\gamma (\Delta^{d_{\max}} + \Delta) < 1$ (where $\Delta$ is the maximum out-degree and $d_{\max}$ is the maximum finite shortest-path distance) guarantees both Neumann convergence and exact global recovery $\lceil R_{ij}(\gamma) \rceil = D_{ij}$ for all finite unweighted digraphs (`Papers.arxiv_2308_07403.resolventMatrix_brackets_of_bound`) and all positive-integer-weighted digraphs (`Papers.arxiv_2308_07403.intResolvent_brackets_of_bound`). Conversely, $\gamma < 1 / N_{ij}^{(D_{ij})}$ is proved as a *necessary* condition for exact rounding at pair $(i, j)$ in `Papers.arxiv_2308_07403.lt_inv_shortestWalkCount_of_roundedRDist_eq`, matching the discussion in Section 3.1.3.

2. **Strict lower inequality in Eq. (8) (`eq:Y-brackets`, `main.tex:178`)**:
   - The paper writes the strict lower bound $\gamma^{k_{\min}} < Y_{ij}(\gamma)$. On any pair with a unique walk and no longer walks—such as the 2-vertex single-edge digraph `singleEdgeDigraph` ($0 \to 1$)—we have $Y_{1,0}(\gamma) = \gamma^1$ for all $\gamma \in (0, 1)$, so equality holds (`Papers.arxiv_2308_07403.counterexample_eq_Y_brackets_strict_lower`).
   - **Sharp repair**: The non-strict lower bracket $\gamma^{D_{ij}} \le Y_{ij}(\gamma) < \gamma^{D_{ij} - 1}$ holds unconditionally in the global-accuracy regime and still implies exact ceiling recovery $\lceil R_{ij}(\gamma) \rceil = D_{ij}$ (`Papers.arxiv_2308_07403.ceil_div_log_eq_of_brackets`).

3. **Notational conventions and generalizations**:
   - Eq. (23) (`eq:network-input`, `main.tex:410`) prints $w_i = u_i + \sum_{ij} A_{ij} v_j$; consistent with Eq. (24) (`eq:network-solution`, `main.tex:416`), the sum is over $j$ only ($w = u + A v$, formalized in `AnalogNetworkEq`).
   - Section 3.1.3 (`main.tex:340`) prints $\gamma < N_{ij}^{(k)}$ where the preceding sentence specifies $1/\gamma > N_{ij}^{(k)}$, i.e., $\gamma < 1 / N_{ij}^{(k)}$ (formalized in `lt_inv_shortestWalkCount_of_roundedRDist_eq`).
   - Eq. (16) (`main.tex:281`) writes leading coefficient $1$ under the generic assumption of distinct path weights; `Papers.arxiv_2308_07403.tendsto_realResolvent_div_rpow_dist` handles arbitrary shortest-walk multiplicity $N_{ij}^{(D_{ij})} \ge 1$, from which `tendsto_weightedRDist_zero` establishes $\lim_{\gamma \to 0^+} R_{ij}(\gamma) = D_{ij}$ unconditionally.
   - For weighted greedy descent in Section 3.3 (`main.tex:365-369`), an optimal successor minimizes $W_{ji} + R_{gj}(\gamma)$ (which reduces to minimizing $R_{gj}(\gamma)$ when all edges have unit weight), formalized in `IsWeightedRDistOptimalSuccessor` and `exists_gamma_locallyCorrect_realWeighted`.
