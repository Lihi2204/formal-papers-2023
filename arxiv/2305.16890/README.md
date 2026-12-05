# Universal Weak Coreset (`arXiv:2305.16890`)

This package contains a complete, `sorry`-free Lean 4 formalization of *Universal Weak Coreset* by Ragesh Jaiswal and Amit Kumar (`arXiv:2305.16890`, 2023), exported via `Papers/arxiv_2305_16890.lean` inside `namespace Papers.arxiv_2305_16890`.

All 15 compiled definitions, algorithms, lemmas, and theorems in `main.tex` (Definition 1, Theorems 1–10 including restated Theorem 8, Algorithm 1, and Lemmas 1–2), together with supporting background machinery (Arthur–Vassilvitskii $k$-means++/$k$-median++ seeding, strong Kantorovich duality, Rademacher uniform convergence for sublevel classes, and integer min-cost flow reduction) and sharpness witnesses, are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Universal Weak Coreset*
- **Author(s)**: Ragesh Jaiswal, Amit Kumar
- **Copyright**: Copyright © 2023 Ragesh Jaiswal, Amit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.16890 (`arXiv:2305.16890`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All modules live under `Papers/arxiv_2305_16890/` and are re-exported by `Papers/arxiv_2305_16890.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Clustering instances, fractional assignments, constrained and unconstrained costs, Definition 1 (`IsUniversalWeakCoreset`), multi-labeled definitions (`IsMultiUniversalWeakCoreset`), and the metric-oracle randomized algorithm tree `MetricProg`. |
| `Duality.lean` | Strong Kantorovich linear-programming duality (`genConstrainedCost_eq_iSup_dualObj`, `constrainedCost_eq_iSup_dualObj`) and truncated cost approximations (`truncCost`, `truncCost_approx`). |
| `WeightedPMF.lean` | Finite weighted `PMF` constructors, $D^z$-sampling distributions (`dzSamplePMF`), expectation linearity, and Markov's inequality. |
| `KMeansPP.lean` | Full Arthur–Vassilvitskii (2007) analysis for $z \in \{1, 2\}$ and boosted $k$-means++ seeding (`boostedKMeansPPProg_prob_bad_le`). |
| `CenterList.lean` | Theorem 2 (`gjk_center_list_general` for $3^z + \varepsilon$ and `gjk_center_list_subset` for $2^z + \varepsilon$ when $X \subseteq F$). |
| `EuclideanSampling.lean` | Superset sampling lemma, centroid bias–variance identity, Inaba's lemma ($z = 2$), and Euclidean 1-median reweighting ($z = 1$). |
| `EuclideanCenterList.lean` | Euclidean $(1 + \varepsilon)$ center-list construction (`euclidean_center_list`) and the $2^{\Omega(1/\varepsilon)}$ center-list lower bound (`euclidean_kmeans_uwc_size_lower_bound`). |
| `UniformConv.lean` | Growth function bound $(m+1)^k$ for $k$-union sublevel classes and two-sided uniform convergence via Rademacher complexity (`uniform_conv_bounded_sublevel`). |
| `ClusterSample.lean` | Voronoi oracle partitioning (`assignVoronoiListProg`) and per-cluster importance sampling dual concentration (`sampleClustersListProg_dual_prob_bad_le`). |
| `CoresetSample.lean` | Theorem 3 (`focs22_assignment_coreset`) and Theorem 4 (`consS_theorem`). |
| `MainConstructions.lean` | Theorem 5 (`metric_kmedian_uwc_three`, `metric_kmedian_uwc_two`), Theorem 6 (`metric_kmeans_uwc_nine`, `metric_kmeans_uwc_four`), Theorem 7 (`euclidean_uwc_one`, `euclidean_kmedian_uwc_one`, `euclidean_kmeans_uwc_one`), and Theorem 9 (`multi_labeled_uwc_exists`, `multi_labeled_uwc_alg`). |
| `FlowReduction.lean` | Reduction of integer balanced assignment on $(S, v, l, u)$ to min-cost circulation (`balancedCostNetwork`, `balancedFlow_minCost_exists`). |
| `Applications.lean` | Theorem 1 (`meta_algorithm_theorem`, `meta_algorithm_unrescaled`, `meta_algorithm_needs_rescaling`), Algorithm 1 (`balancedClusteringAlgorithm`), Lemmas 1–2 (`lemma_1_cost_le_psi`, `lemma_2_balanced_approx`, `lemma_2_literal_hyp`, `lemma_2_counterexample_large_eps`), Theorem 8 (`balanced_kmedian_approx`, `r_gathering_approx`, `capacitated_kmedian_approx`, `balanced_kmeans_approx`, `euclidean_balanced_approx`), Theorem 10 (`fair_clustering_approx`, `l_diversity_approx`), and unconditional non-degenerate joint-hypothesis witnesses. |

## Upstream Library Reuse

In addition to `Mathlib` (metric spaces, inner product spaces, finite sums, `PMF`, convex separation, and real analysis), the formalization directly reuses the following declarations from `CslibFrontier` (`cslib-frontier`):

- `Cslib.MachineLearning.PACLearning.{ConceptClass, growthFunction, growthFunction_le, restriction, mem_restriction, ncard_restriction_le_growthFunction}`
- `Cslib.MachineLearning.{signClass, mem_signClass, abs_le_one_of_mem_signClass, rademacherComplexity, rademacherComplexity_signClass_le, rademacherComplexity_generalization_bound}`
- `Cslib.BitString.{signVal, signVal_true, signVal_false, signVal_not}`
- `Cslib.Probability.PMF.{iid, pi, iid_apply, iid_map, iid_eq_pi, pi_abs_sum_div_sub_sum_mul_ge_le, toOuterMeasure_toReal_add_compl, toOuterMeasure_bind_failure_toReal_le, toOuterMeasure_ne_top}`
- `Cslib.Algorithms.Lean.MaxFlow.{CostNetwork, CostNetwork.Flow, CostNetwork.CompSlackness, CostNetwork.Flow.totalCost, CostNetwork.Flow.IsMinCost, CostNetwork.exists_isMinCost_of_feasible}`

## Statement-by-Statement Mapping

Every compiled definition, theorem, lemma, and algorithm in `main.tex` maps 1:1 to exported declarations in `namespace Papers.arxiv_2305_16890`:

| Source item (`main.tex` line) | Lean declaration(s) (`Papers.arxiv_2305_16890.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`def:core`, L315–334) | `IsUniversalWeakCoreset`, `SatisfiesUniversalWeakCoreset`, `SatisfiesCenterApprox`, `SatisfiesCostPreservation` | `Defs.lean` |
| Theorem 1 (`thm:meta`, L344–354) | `metaClusterCenters`, `meta_algorithm_unrescaled`, `meta_algorithm_theorem`, `meta_algorithm_needs_rescaling`, `balancedFlow_minCost_exists` | `Applications.lean`, `FlowReduction.lean` |
| Theorem 2 (`thm:gjk`, L378–385, L397–399) | `gjk_center_list_general`, `gjk_center_list_subset`, `euclidean_center_list` | `CenterList.lean`, `EuclideanCenterList.lean` |
| Theorem 3 (unlabeled `[focs22]`, L414–424) | `focs22_assignment_coreset` | `CoresetSample.lean` |
| Theorem 4 (`thm:consS`, L428–439) | `consS_theorem` | `CoresetSample.lean` |
| Theorem 5 (`thm:kmed3`, L449–453) | `metric_kmedian_uwc_three`, `metric_kmedian_uwc_two` | `MainConstructions.lean` |
| Theorem 6 (`thm:kmean9`, L455–459) | `metric_kmeans_uwc_nine`, `metric_kmeans_uwc_four` | `MainConstructions.lean` |
| Theorem 7 (`thm:kmm1`, L461–463) | `euclidean_uwc_one`, `euclidean_kmedian_uwc_one`, `euclidean_kmeans_uwc_one`, `euclidean_kmeans_uwc_size_lower_bound` | `MainConstructions.lean`, `EuclideanCenterList.lean` |
| Theorem 8 (`thm:applicationbalanced`, L485–510 & restated L610–614) | `balanced_kmedian_approx_unrescaled`, `balanced_kmedian_approx`, `r_gathering_approx`, `capacitated_kmedian_approx`, `balanced_kmeans_approx`, `euclidean_balanced_approx` | `Applications.lean` |
| Theorem 9 (unlabeled, L553–558) | `multi_labeled_uwc_exists`, `multi_labeled_uwc_alg` | `MainConstructions.lean` |
| Theorem 10 (`thm:labelcons`, L563–576) | `FairProfilePred`, `LDiversityProfilePred`, `fair_clustering_approx`, `l_diversity_approx` | `Applications.lean` |
| Algorithm 1 (`algo:cluster`, L635–646) | `balancedClusteringAlgorithm` | `Applications.lean` |
| Lemma 1 (`lem:1`, L664–669) | `lemma_1_cost_le_psi` | `Applications.lean` |
| Lemma 2 (unlabeled, L672–695) | `lemma_2_balanced_approx`, `lemma_2_literal_hyp`, `lemma_2_counterexample_large_eps` | `Applications.lean` |

## Formalization Notes

All discrepancies below refer to the compiled source `main.tex` (`arXiv:2305.16890`) and are accompanied by compiling theorems proved under standard Lean axioms.

1. **Center-list size dependence on $\varepsilon$ in Theorem 7 (`thm:kmm1`, `main.tex:461-463` vs. `main.tex:314, 399`, `arXiv:2305.16890`)**:
   The paper fixes $\varepsilon$ as a constant in its notation convention (`main.tex:314`) and states in `main.tex:399` that the Euclidean center list has size $|J| = O(k / \varepsilon)^{O(1/\varepsilon)}$, while Theorem 7 (`main.tex:462`) informally writes "size $\mathrm{poly}(k / \varepsilon)$". In Euclidean spaces, the summary size $|S|$ is indeed jointly $\mathrm{poly}(k / \varepsilon)$, and $|J| \le \text{\texttt{euclidSizeBound}}$ is $\mathrm{poly}_\varepsilon(k)$ for each fixed $\varepsilon > 0$ (`Papers.arxiv_2305_16890.euclidean_uwc_one`), where `Papers.arxiv_2305_16890.euclidSizeBound` has exponent $O(1/\varepsilon^2)$ for $z = 1$ (Euclidean $k$-median) and $O(1/\varepsilon)$ for $z = 2$ (Euclidean $k$-means). However, $|J|$ cannot be jointly $\mathrm{poly}(k / \varepsilon)$: `Papers.arxiv_2305_16890.euclidean_kmeans_uwc_size_lower_bound` proves that even for $k = 2$, any Euclidean $1$-universal weak coreset requires $|J| \ge 2^q / (8q + 1) = 2^{\Omega(1/\varepsilon)}$.

2. **Parameter rescaling in Theorem 1, Lemma 2, Theorem 8, and Theorem 10 (`main.tex:348, 490, 567, 613, 673, 682, 692, 696`, `arXiv:2305.16890`)**:
   - Evaluating centers on a $(1 \pm \varepsilon)$-cost-preserving weak coreset without rescaling $\varepsilon$ yields approximation factor $\frac{1+\varepsilon}{1-\varepsilon}(\alpha + \varepsilon)$ (`Papers.arxiv_2305_16890.meta_algorithm_unrescaled`), which can strictly exceed $\alpha + \varepsilon$. `Papers.arxiv_2305_16890.meta_algorithm_needs_rescaling` exhibits an explicit instance at $\alpha = 3, \varepsilon = 1/2$ where an exact $3$-universal weak coreset causes `metaClusterCenters` to output centers of cost strictly greater than $(3 + 1/2)\,\mathrm{opt}$. Rescaling to $\varepsilon' = \varepsilon / (4\alpha + 8)$ (`rescale_approx_factor_le`) recovers the literal $(\alpha + \varepsilon)$ bound (`Papers.arxiv_2305_16890.meta_algorithm_theorem`).
   - In Lemma 2 (`main.tex:673, 682, 692`), the algebraic bound $\frac{1+\varepsilon}{1-\varepsilon}(3 + \varepsilon) \le 3 + 15\varepsilon$ holds for $0 < \varepsilon \le 1/2$ (`Papers.arxiv_2305_16890.unrescaled_three_le_fifteen`, `lemma_2_balanced_approx`) and fails for larger $\varepsilon < 1$, as witnessed at $\varepsilon = 3/4$ by `Papers.arxiv_2305_16890.lemma_2_counterexample_large_eps`. Rescaling $\varepsilon' = \varepsilon / 15$ (matching the footnote at `main.tex:696`) gives the literal $(3 + \varepsilon)$ guarantee in `Papers.arxiv_2305_16890.balanced_kmedian_approx` and `Papers.arxiv_2305_16890.fair_clustering_approx`.

3. **Local typographical slips in Lemma 2, Algorithm 1, and Fair Clustering (`main.tex:522, 643, 673`, `arXiv:2305.16890`)**:
   - The statement of Lemma 2 (`main.tex:673`) writes the hypothesis as $\Psi(S, v, C') \le \Psi(X, w, C)$, whereas its proof (`main.tex:685`) uses $\Psi(S, v, C') \le \Psi(S, v, \bar{C})$ (the inequality produced by Algorithm 1). Both versions are formalized: `Papers.arxiv_2305_16890.lemma_2_balanced_approx` (proof hypothesis) and `Papers.arxiv_2305_16890.lemma_2_literal_hyp` (literal statement hypothesis).
   - Line 6 of Algorithm 1 (`main.tex:643`) writes `if mincost < c then mincost ← c`, which would select a maximizer rather than a minimizer; `Papers.arxiv_2305_16890.balancedClusteringAlgorithm` minimizes $\Psi(S, v, C)$ (`c < mincost`).
   - The fair-clustering constraint (`main.tex:522`) writes $X_i$ in place of the label class $X_j$ and divides by cluster weight $\sum_x \sigma(x, i)$; `Papers.arxiv_2305_16890.FairProfilePred` uses the standard cleared-denominator form $\alpha_i \sum_r \Gamma_{i, r} \le \Gamma_{i, j} \le \beta_i \sum_r \Gamma_{i, r}$, avoiding division by zero on empty clusters.

4. **Multi-labeled coreset size bound in Theorem 9 (`main.tex:553-558`, `arXiv:2305.16890`)**:
   Running Theorem 4 independently on each of the $m$ label classes with failure probability $\delta_j = \frac{1}{200(m+1)}$ gives an explicit randomized metric-oracle algorithm `Papers.arxiv_2305_16890.multiLabeledUWCProg` (`Papers.arxiv_2305_16890.multi_labeled_uwc_alg`) with summary size $m \cdot \mathrm{poly}(k / \varepsilon) \cdot (\log(m + 1) + 1)$. The exact $m \cdot \mathrm{poly}(k / \varepsilon)$ summary size without a $\log m$ factor is also established existentially (`Papers.arxiv_2305_16890.multi_labeled_uwc_exists`) via the probabilistic method applied per label class at $\delta = 1/2$.

5. **$l$-diversity constraint phrasing in Theorem 10 (`main.tex:574`, `arXiv:2305.16890`)**:
   `Papers.arxiv_2305_16890.LDiversityProfilePred` follows `main.tex:574`'s literal phrasing that each cluster has "at least $1/l$ fraction of the points from each of the labels" (written in cleared-denominator form). Because the $m$ label fractions in any non-empty cluster sum to $1$, this literal lower-bound formulation is non-vacuous for $l \ge m$ and vacuous for $l < m$, whereas the standard `[dx20]` $l$-diversity constraint imposes an upper bound of "at most $1/l$" fraction per label (non-vacuous for $l \le m$). Both variants are special cases of the general profile theorem `Papers.arxiv_2305_16890.multiProfile_approx_of_uwc`.
