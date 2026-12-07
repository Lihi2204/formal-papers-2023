# Weighted Domination and Colouring in Random Graphs (`arXiv:2301.05385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`, `main.tex`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization conventions identified when formalizing Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`, `main.tex`), together with compiled counterexamples and the amended statements proved in Lean 4 under standard Lean axioms.

---

### 1. Variance Inequality under Weak Nestedness in Theorem 1 (Eq. (2.2))

- **Source location**: `main.tex`, Section 2, Theorem 1, Eq. (2.2) (line 237), and proof (line 323).
- **Statement in preprint**: Under the weak nestedness condition (2.1),
  $$v_k \notin \mathcal{C}(v_k) \quad \text{and} \quad v_l \in \mathcal{D}(v_{l+1}) \setminus \mathcal{C}(v_l) \quad (1 \le l \le k - 1),$$
  Eq. (2.2) asserts that $\operatorname{var}(R_{\mathrm{tot}}) \le \mathbb{E}R_{\mathrm{tot}}$. On line 323 of the proof, the expansion $\operatorname{var}(R_{\mathrm{tot}}) = V_1 + 2V_2$ writes
  $$V_2 = \sum_{1 \le l_1 < l_2 \le k} \left(\mathbb{P}(A_{v_{l_1}} \cap A_{v_{l_2}}) - \mathbb{P}(A_{v_{l_1}})\mathbb{P}(A_{v_{l_2}})\right) \le 0$$
  "by the first relation in (2.2)".
- **Note**: Weak nestedness (2.1) constrains consecutive indices ($v_l \in \mathcal{D}(v_{l+1}) \setminus \mathcal{C}(v_l)$), so the first relation in (2.2) applies to any contiguous prefix $\{v_1, \dots, v_l\}$, not to arbitrary non-consecutive pairs $\{v_{l_1}, v_{l_2}\}$ with $l_2 \ge l_1 + 2$. When $v_{l_1} \notin \mathcal{D}(v_{l_2})$, the domination neighborhoods $\mathcal{D}(v_{l_1})$ and $\mathcal{D}(v_{l_2})$ can share a large common set of vertices without ordering $S_{v_{l_1}}$ against $S_{v_{l_2}}$. Conditioning on the shared neighborhood values being small simultaneously increases the probability of both $A_{v_{l_1}}$ and $A_{v_{l_2}}$, yielding $\operatorname{Cov}(\mathbf{1}_{A_{v_{l_1}}}, \mathbf{1}_{A_{v_{l_2}}}) > 0$ and $\operatorname{Var}(R_{\mathrm{tot}}) > \mathbb{E}[R_{\mathrm{tot}}]$.
- **Compiled counterexample**: `Papers.arxiv_2301_05385.exists_weaklyNestedDom_integral_lt_variance` in [`WeightedDominationWitnesses.lean`](Papers/arxiv_2301_05385/WeightedDominationWitnesses.lean) constructs an explicit 56-vertex system (`Fin 56`, $k = 8$) with i.i.d. $\mathrm{Uniform}(0, 1)$ vertex weights (`unitIntervalLaw`) and neighborhoods satisfying `IsWeaklyNestedDom`, where
  $$\mathbb{E}[R_{\mathrm{tot}}] = \frac{2108747}{7125300} \approx 0.295952 < \frac{87107167811450057}{294313110821730000} \approx 0.295968 = \operatorname{Var}(R_{\mathrm{tot}}).$$
- **Amended formalization**: In [`WeightedDomination.lean`](Papers/arxiv_2301_05385/WeightedDomination.lean), strengthening weak nestedness to pairwise weak nestedness `IsPairwiseWeaklyNestedDom` ($v_{l_1} \in \mathcal{D}(v_{l_2}) \setminus \mathcal{D}(v_{l_1})$ for all $l_1 < l_2$)—and in particular under weak together with strong nestedness (`IsWeaklyNestedDom` and `IsStronglyNestedDom`)—ensures that every pair $\{v_{l_1}, v_{l_2}\}$ satisfies (2.2) and hence has non-positive covariance, proving $\operatorname{Var}(R_{\mathrm{tot}}) \le \mathbb{E}[R_{\mathrm{tot}}]$ (`variance_weightedDomCount_le_of_pairwiseWeaklyNested` and `variance_weightedDomCount_le_of_stronglyNested`).

---

### 2. Non-Integer Real Edge Weights in Lemma 5(a) (Eq. (4.7))

- **Source location**: `main.tex`, Section 4, Lemma 5(a), Eq. (4.7) (line 677), and proof (line 690); applied to random real edge weights in the proof of Theorem 3(a) (Section 3, lines 564 and 581).
- **Statement in preprint**: For a graph $H$ with edge weights $w(u, v) \ge 1$, Eq. (4.7) states
  $$\chi_w(H) \le 1 + \max_{v \in H} \sum_{u \sim v} (2w(u, v) - 1),$$
  and line 690 states that for a colored neighbor $v_j$ of $u_i$, the forbidden integer color set $I(v_j)$ contains $2w(u_i, v_j) - 1$ integers.
- **Note**: A proper weighted coloring requires $|l - l(v_j)| \ge w(u_i, v_j)$ (Eq. (3.20)), so the forbidden integer color set around $l(v_j)$ is the strict-inequality set
  $$I(v_j) = \{l \in \mathbb{Z} : |l - l(v_j)| < w(u_i, v_j)\} = \{l \in \mathbb{Z} : |l - l(v_j)| \le \lceil w(u_i, v_j) \rceil - 1\}.$$
  Writing $|l - l(v_j)| \le w(u_i, v_j) - 1$ as in line 690 only agrees with $|l - l(v_j)| < w(u_i, v_j)$ when $w(u_i, v_j) \in \mathbb{Z}$, in which case $I(v_j)$ has size $2w(u_i, v_j) - 1$. For non-integer real edge weights $w(u, v) \ge 1$ (which arise in Theorem 3(a), where Eq. (4.7) is applied to random real weights), $2w(u, v) - 1$ need not be an integer, and the exact cardinality of $I(v_j)$ is $2\lceil w(u_i, v_j) \rceil - 1$, which strictly exceeds $2w(u_i, v_j) - 1$ whenever $w(u_i, v_j) \notin \mathbb{Z}$. Consequently, $1 + \max_{v \in H} \sum_{u \sim v} (2w(u, v) - 1)$ can be strictly smaller than $\chi_w(H)$.
- **Compiled counterexample**: `SimpleGraph.weightedColoringNumber_top_fin_three_eleven_tenths` and `SimpleGraph.exists_real_weight_weightedColoringNumber_gt_greedy_bound` in [`CombinatorialLemmas.lean`](Papers/arxiv_2301_05385/CombinatorialLemmas.lean) evaluate the complete graph $K_3$ with constant edge weight $w(u, v) = \frac{11}{10} > 1$: any proper weighted coloring requires colors separated by at least $\lceil 11/10 \rceil = 2$, so $\chi_w(K_3) = 4$, whereas
  $$1 + \max_{v \in K_3} \sum_{u \sim v} (2w(u, v) - 1) = 1 + 2 \cdot \frac{6}{5} = \frac{17}{5} = 3.4 < 4.$$
- **Amended formalization**: In [`CombinatorialLemmas.lean`](Papers/arxiv_2301_05385/CombinatorialLemmas.lean), `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat` (and its real-cast form `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat_real`) proves the exact unrounded bound for integer-valued weights $w(u, v) \in \mathbb{N}_{\ge 1}$, while `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one` proves the sharp real-weight bound using $2\lceil w(u, v) \rceil_+ - 1$, and `SimpleGraph.weightedColoringNumber_le_one_add_three_mul_of_sum_le` derives the linear upper bound $1 + 3\sum_{u \sim v} w(u, v)$ (when each vertex incident weight sum is at most $B$, $\chi_w(H) \le 1 + 3B$) used in Theorem 3(a).

---

### 3. Non-Integer Real Edge Weights in Lemma 5(b) (Eq. (4.8)) and Its Remark

- **Source location**: `main.tex`, Section 4, Lemma 5(b), Eq. (4.8) (line 681), Remark (line 687), and proof (lines 693–712); applied to random real edge weights in the proof of Theorem 3(b) (Section 3, line 604).
- **Statement in preprint**: For a graph $H$ with $m$ edges and edge weights $1 \le w(h) \le K$ with average weight $\mu = \frac{1}{m}\sum_h w(h)$, Eq. (4.8) states
  $$\chi_w(H) \le 2\sqrt{2mK\mu} = 2\sqrt{2K \sum_{h \in E(H)} w(h)},$$
  and the following Remark (line 687) asserts the direct color-class bound $\chi_w(H) \le 2K\sqrt{m}$.
- **Note on Lemma 5(b)**: The source's probabilistic-method proof chooses an integer palette $\{1, \dots, \theta\}$ with $\theta = \lceil \sqrt{2mK\mu} \rceil$, bounds the bad-edge probability by $\frac{2w(h)}{\theta}$, and recolours endpoints of bad edges in steps of $K$. Both the discrete bound $\mathbb{P}(|X_u - X_v| < w(h)) \le \frac{2\lceil w(h) \rceil - 1}{\theta}$ and integer recolouring steps $\theta + i\lceil K \rceil$ rely on integrality of $w(h)$ and $K$, giving the verbatim constant-$2$ proof for integer weights (`SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat`) and the ceiling bound $\chi_w(H) \le 2\sqrt{2\lceil K \rceil \sum_{h \in E(H)} \lceil w(h) \rceil}$ (`SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum`). Nevertheless, **Eq. (4.8) holds verbatim with constant `2` for arbitrary real edge weights `1 ≤ w(h) ≤ K`**, proved in [`WeightedColoringReal.lean`](Papers/arxiv_2301_05385/WeightedColoringReal.lean) (`SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum` and `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_card_mul_avg`) by splitting into four regimes (`K ≤ 2`, `K > 3` via degeneracy cores and ceilings, `9/4 ≤ K ≤ 3` via $3(\chi - 1) \le 3\sqrt{2m}$, and `2 < K < 9/4` by averaging over color-class permutations), alongside `SimpleGraph.weightedColoringNumber_le_three_mul_sqrt_two_mul_sum` and `SimpleGraph.weightedColoringNumber_le_four_mul_sqrt_two_mul_sum`.
- **Note and counterexample for the Remark ($\chi_w(H) \le 2K\sqrt{m}$)**: On $K_3$ with constant weight $w(e) = \frac{11}{10}$ and $K = \frac{11}{10}$, we have $\chi_w(K_3) = 4$ whereas $2K\sqrt{m} = \frac{11}{5}\sqrt{3} \approx 3.8105 < 4$, witnessed by `SimpleGraph.exists_real_weight_weightedColoringNumber_gt_two_mul_K_sqrt_m`. Replacing $K$ by $\lceil K \rceil_+$ gives the sharp general bound $\chi_w(H) \le 2\lceil K \rceil_+\sqrt{m}$ (`SimpleGraph.weightedColoringNumber_le_two_mul_ceil_mul_sqrt_card_edgeFinset`).

---

### 4. Unit-Weight Shift in the Prose Remark Following Definition 1 (Eq. (3.21))

- **Source location**: `main.tex`, Section 3, prose following Definition 1, Eq. (3.21) (lines 508–512).
- **Note**: Definition 1 defines $\chi_w(H) := \min_f \max_{(u, v) \in E} |f(u) - f(v)|$ (Eq. (3.21)). Line 511 remarks informally that $\chi_1(H) = \chi(H)$ for unit weights $w \equiv 1$, $\chi_w(H) \ge \chi(H)$ for $w \ge 1$, and $\chi_w(H) \le K\chi(H)$ for $w \le K$. Because Eq. (3.21) measures maximum endpoint difference rather than maximum label, the exact identities and bounds are shifted by $1$: $\chi_1(H) = \chi(H) - 1$ (`SimpleGraph.weightedColoringNumber_const_one`), as witnessed on $K_2$ where $\chi_1(K_2) = 1 \ne 2 = \chi(K_2)$ (`SimpleGraph.weightedColoringNumber_top_fin_two_const_one`), together with $\chi(H) - 1 \le \chi_w(H)$ for $w \ge 1$ (`SimpleGraph.chromaticNumber_sub_one_le_weightedColoringNumber`) and $\chi_w(H) \le K(\chi(H) - 1)$ for integer $K$ (`SimpleGraph.weightedColoringNumber_le_mul_chromaticNumber_sub_one`).

---

### 5. Intermediate Maximum-Average-Degree Bound in Theorem 2 (Eq. (3.19))

- **Source location**: `main.tex`, Section 3, Theorem 2, Eq. (3.5) (line 374), and proof (lines 489–497).
- **Note on proof step**: On line 489, the complement event $E_{\mathrm{bad}}^c$ bounds edge counts on induced subgraphs of size $l \ge T := n^\alpha (\log n)^3$, giving Eq. (3.18): $\max_{T+1 \le l \le n} \frac{2m(H_l)}{l} \le C_2 n^{1 - \beta_{\mathrm{up}}}(1 + \epsilon)$. Substituting into Eq. (4.4) yields Eq. (3.19) (line 495):
  $$h_{\mathrm{av}} \le n^\alpha (\log n)^3 + C_2 n^{1 - \beta_{\mathrm{up}}}(1 + \epsilon) \le D \cdot n^{\max(\alpha, 1 - \beta_{\mathrm{up}})} \cdot (\log n)^3.$$
  For all $n \ge 3$ we have $(\log n)^3 \ge 1$ and $\epsilon = (\log n)^{-1/2} \le 1$, so taking $D \ge 1 + 2C_2$ validates Eq. (3.19) and, via Lemma 4 (Eq. (4.1)), yields Eq. (3.5) (`inhomogeneous_chromaticNumber_bounds` in [`ConstrainedColoring.lean`](Papers/arxiv_2301_05385/ConstrainedColoring.lean)).

## Source & Attribution

- **Title**: *Weighted Domination and Colouring in Random Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2023 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05385 (`arXiv:2301.05385`, formalized from `arXiv:2301.05385v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, construction, numbered lemma, theorem, and proof in the compiled source preprint (`main.tex`), together with concrete non-vacuity instantiations and counterexamples for the statement discrepancies documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`ProbabilisticTools.lean`](Papers/arxiv_2301_05385/ProbabilisticTools.lean) | Multiplicative Chernoff concentration bounds for edge counts, vertex degrees, and independent sets in inhomogeneous random graphs, plus `2s`-th central moment bounds via Rosenthal's inequality and Markov's inequality. |
| [`WeightedColoringDefs.lean`](Papers/arxiv_2301_05385/WeightedColoringDefs.lean) | Proper weighted colorings, span, weighted coloring number (Definition 1), unit/bounded-weight comparison lemmas, and basic graph/weight monotonicity. |
| [`CombinatorialLemmas.lean`](Papers/arxiv_2301_05385/CombinatorialLemmas.lean) | Chromatic number vs. maximum average degree bounds (Lemma 4), greedy weighted coloring bounds (Lemma 5(a)), integer and ceiling bounds for Lemma 5(b), direct counting remark, and `K_3` counterexamples. |
| [`WeightedColoringReal.lean`](Papers/arxiv_2301_05385/WeightedColoringReal.lean) | Verbatim constant-`2` average-weight bound of Lemma 5(b) (`Eq. (4.8)`) for arbitrary real edge weights `1 ≤ w(e) ≤ K`. |
| [`WeightedDominationDefs.lean`](Papers/arxiv_2301_05385/WeightedDominationDefs.lean) | Weighted domination events, cumulative domination neighborhoods, weak / pairwise-weak / strong nestedness predicates, and Fubini/CDF calculus helpers. |
| [`WeightedDomination.lean`](Papers/arxiv_2301_05385/WeightedDomination.lean) | Exact weighted domination probability, mutual independence iff strict strong nestedness, expectation, and variance bounds (Theorem 1). |
| [`ConstrainedColoring.lean`](Papers/arxiv_2301_05385/ConstrainedColoring.lean) | Upper and lower bounds on the chromatic number of inhomogeneous random graphs from subset-averaged edge probabilities (Theorem 2). |
| [`WeightedColoringRandom.lean`](Papers/arxiv_2301_05385/WeightedColoringRandom.lean) | High-probability upper bounds on the weighted coloring number under vertex-averaged (Theorem 3(a)) and global edge-averaged (Theorem 3(b)) edge probabilities. |
| [`RandomGraphWitnesses.lean`](Papers/arxiv_2301_05385/RandomGraphWitnesses.lean) | Pareto edge-weight probability measures, inhomogeneous parity edge-probability models, and joint non-vacuity witnesses for Theorem 2 and Theorem 3(a)–(b). |
| [`WeightedDominationWitnesses.lean`](Papers/arxiv_2301_05385/WeightedDominationWitnesses.lean) | Joint non-vacuity witness for Theorem 1 (`Fin 4`, `k = 3`) and a 56-vertex (`k = 8`) counterexample showing that $\mathrm{Var}(R_{\mathrm{tot}}) \le \mathbb{E}[R_{\mathrm{tot}}]$ can fail under weak nestedness alone. |

## Theorem Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (in `namespace Papers.arxiv_2301_05385`) |
|:--- |:--- |
| Section 2, Definitions | `weightedDomVertexEvent`, `weightedDomSetEvent`, `weightedDomDegree`, `weightedDomIndepProb`, `cumulDomNeighborhood`, `cumulDomDegree`, `IsWeaklyNestedDom`, `IsStronglyNestedDom`, `IsPairwiseWeaklyNestedDom`, `weightedDomCount` |
| Theorem 1, Eqs. (2.1)–(2.2) | `measureReal_weightedDomPrefix_lt`, `weightedDomSetEvent_measureReal_eq_and_le`, `iIndepSet_weightedDomVertexEvent_iff`, `integral_weightedDomCount_eq`, `variance_weightedDomCount_le_of_pairwiseWeaklyNested`, `variance_weightedDomCount_le_of_stronglyNested` |
| Section 3, Theorem 2, Eqs. (3.4)–(3.5) | `subsetAvgEdgeProb`, `inhomogeneous_chromaticNumber_bounds` |
| Section 3, Definition 1, Eqs. (3.20)–(3.21) | `SimpleGraph.IsProperWeightedColoring`, `SimpleGraph.weightedColoringSpan`, `SimpleGraph.weightedColoringNumber`, `SimpleGraph.weightedColoringNumber_const_one` |
| Section 3, Theorem 3(a), Eq. (3.22) | `vertexAvgEdgeProb`, `weightedColoringGoodEvent`, `randomWeightedColoringNumber_local_bound`, `randomWeightedColoringNumber_local_bound_forall`, `randomWeightedColoringNumber_local_bound_pi` |
| Section 3, Theorem 3(b), Eq. (3.23) | `graphAvgEdgeProb`, `randomWeightedColoringNumber_global_bound`, `randomWeightedColoringNumber_global_bound_forall`, `randomWeightedColoringNumber_global_bound_pi` |
| Section 4, Lemma 4, Eq. (4.1) | `SimpleGraph.chromaticNumber_toNat_le_floor_maxAverageDegree_add_one`, `SimpleGraph.chromaticNumber_le_two_mul_maxAverageDegree_mul_log`, `SimpleGraph.maxAverageDegree_le_sqrt_two_mul_card_edgeFinset`, `SimpleGraph.maxAverageDegree_le_six_mul_rpow_card_edgeFinset_mul_maxDegree`, `SimpleGraph.chromaticNumber_and_maxAverageDegree_bounds` |
| Section 4, Lemma 5(a), Eq. (4.7) | `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat`, `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat_real`, `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one`, `SimpleGraph.weightedColoringNumber_le_one_add_three_mul_of_sum_le` |
| Section 4, Lemma 5(b), Eq. (4.8) | `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat`, `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_of_le_two`, `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum`, `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum`, `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_card_mul_avg`, `SimpleGraph.weightedColoringNumber_le_three_mul_sqrt_two_mul_sum`, `SimpleGraph.weightedColoringNumber_le_four_mul_sqrt_two_mul_sum` |
| Section 4, Remark after Lemma 5 | `SimpleGraph.chromaticNumber_choose_two_le_card_edgeFinset`, `SimpleGraph.weightedColoringNumber_le_two_mul_ceil_mul_sqrt_card_edgeFinset` |
| Joint Non-Vacuity & Counterexamples | `nonvacuity_weightedDomination`, `exists_weaklyNestedDom_integral_lt_variance`, `nonvacuity_theorem2`, `nonvacuity_theorem3a`, `nonvacuity_theorem3b`, `SimpleGraph.weightedColoringNumber_top_fin_three_eleven_tenths`, `SimpleGraph.exists_real_weight_weightedColoringNumber_gt_greedy_bound`, `SimpleGraph.exists_real_weight_weightedColoringNumber_gt_two_mul_K_sqrt_m` |
