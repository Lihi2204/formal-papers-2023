# Long-Range First-Passage Percolation on the Torus (`arXiv:2311.16088v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Remco van der Hofstad and Bas Lodewijks, *Long-range first-passage percolation on the torus* (`arXiv:2311.16088v2`, arXiv math.PR, October 20, 2025; compiled TeX source `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex`, dated November 28, 2023).

## Formalization Notes

Compiled source inspected: `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex` (`arXiv:2311.16088v2`, dated November 28, 2023; arXiv metadata updated October 20, 2025).

Every item below records a minor discrepancy in the compiled TeX for which the formalization provides both an explicit counterexample theorem on genuine carriers and a amended theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), preserving all downstream results of the paper.

### 1. Discrete Midpoint Ball-Intersection Claim in Section 3.1 (`eq:firstbound`)

* **Source location**: `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex`, Section 3.1 (`sec-typical`), lines 745–750 (`eq:firstbound`).
* **Source statement**: For a uniformly random vertex $U \in \mathbb{T}_n^d$ and fixed $v \in \mathbb{T}_n^d$, the text writes
  $$\mathbb{P}(X_{U,v} \le 2t_n) \le \mathbb{P}(U = v) + \mathbb{P}(B_U(t_n) \cap B_v(t_n) \neq \emptyset \mid U \neq v)$$
  and sums over $w \in \mathbb{T}_n^d$ satisfying $X_{U,w} \le t_n$ and $\widetilde{X}_{v,w} \le t_n$.
* **Note**: On a discrete weighted graph, $X_{u,v} \le 2t_n$ does not guarantee that the balls $B_u(t_n)$ and $B_v(t_n)$ share a vertex: a single edge $(w,y)$ crossing out of $B_u(t_n)$ can have weight $T_{w,y} \in (t_n, 2t_n]$, yielding $X_{u,v} \le 2t_n$ while $B_u(t_n) \cap B_v(t_n) = \emptyset$.
* **Formal counterexample**: `Papers.arxiv_2311_16088.discrete_midpoint_ball_intersection_counterexample` (`Papers/arxiv-2311.16088/LowerBoundsTypical.lean`) constructs the two-vertex torus `DiscreteTorus 1 2` with `p = 1`, `α = 0`, `t = 1`, and constant edge weight `3 / 2`, proving that $X_{0,v} \le 2$ for $v \neq 0$ while `Disjoint (fppBall 1 0 E 0 1) (fppBall 1 0 E v 1)`.
* **Amended formalization**: `Papers.arxiv_2311_16088.exists_ball_witness_of_transmissionTime_le_two_mul` and `Papers.arxiv_2311_16088.prob_transmissionTime_le_two_mul_le` (`LowerBoundsTypical.lean`) prove the exact discrete dichotomy—either a shared vertex $w \in B_u(t)$ exists as in the text, or there is a straddling cut edge $(w,y)$ with $w \in B_u(t)$, $y \notin B_u(t)$, $T_{w,y} \le 2t$, and restricted $v$-to-$y$ distance at most $t$. Bounding the conditional straddling cut-edge probability yields an additional $2t_n$ factor per exterior pair, preserving the $n^{1-\varepsilon}(\log n / R_n)$ bound in `tendsto_prob_typical_distance_fixed_le_one_sub` and `tendsto_prob_typical_distance_le_one_sub`.

### 2. Conditioned Index-Uniformity Step in Section 3.2 (`eq:maxlb`)

* **Source location**: `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex`, Section 3.2 (`sec:floodlb`), lines 836–840 (`eq:maxlb`).
* **Source statement**: Introducing a uniform index $N \in [n_A]$ independent of the edge weights, the text writes
  $$\begin{aligned}
  n_A \mathbb{P}(\{X_{v,u_N} \ge (2 - 6\varepsilon) R_n^{-1} \log n\} \cap \mathcal{E}_N) &= n_A \mathbb{P}(X_{v,u_N} \ge (2 - 6\varepsilon) R_n^{-1} \log n \mid \mathcal{E}_N)\,\mathbb{P}(\mathcal{E}_N) \\
  &= \mathbb{P}(X_{v,u_N} \ge (2 - 6\varepsilon) R_n^{-1} \log n \mid \mathcal{E}_N) \sum_{k=1}^{n_A} \mathbb{P}(\mathcal{E}_k) \\
  &\ge \mathbb{P}(\text{the three good events hold for } N) \sum_{k=1}^{n_A} \mathbb{P}(\mathcal{E}_k),
  \end{aligned}$$
  where $\mathcal{E}_k = \{U_k > b,\, U_i \le b \text{ for all } i < k\}$.
* **Note**: Because $N \sim \mathrm{Unif}([n_A])$ is independent of the edge weights, $\mathbb{P}(\mathcal{E}_N) = n_A^{-1}\sum_{k=1}^{n_A}\mathbb{P}(\mathcal{E}_k)$ holds unconditionally, so the first two equalities are exact identities for arbitrary $(\mathbb{P}(\mathcal{E}_k))_k$. The unjustified step is the final inequality (`.tex:839`): since $\mathbb{P}(N = k \mid \mathcal{E}_N) = \mathbb{P}(\mathcal{E}_k) / \sum_{j=1}^{n_A}\mathbb{P}(\mathcal{E}_j)$, passing from the $k$-wise bound $\mathbb{P}(X_{v,u_k} \ge \dots \mid \mathcal{E}_k) \ge \mathbb{P}(\text{good events hold for } k)$ to the unconditioned uniform average $\mathbb{P}(\text{good events hold for } N) = n_A^{-1}\sum_{k=1}^{n_A}\mathbb{P}(\text{good events hold for } k)$ implicitly assumes that $(N \mid \mathcal{E}_N)$ is uniform on $[n_A]$ (equivalently, that $\mathbb{P}(\mathcal{E}_k)$ does not vary with $k$). However, for $b > 0$, $\mathbb{P}(\mathcal{E}_k) = \mathbb{P}(U_k > b)\prod_{i < k}\mathbb{P}(U_i \le b)$ is not uniform in $k$ (in general it varies across indices, and when $\mu_i$ are equal it decays exponentially in $k$).
* **Formal counterexample**: `Papers.arxiv_2311_16088.trapEvent_cond_uniform_counterexample` (`Papers/arxiv-2311.16088/LowerBoundsFloodingDiameter.lean`) proves on `DiscreteTorus 1 3` that for every `1 ≤ p`, `α : ℝ`, injective `u : Fin 2 ↪ DiscreteTorus 1 3`, and `b > 0`,
  `(edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 0} ≠ (edgeSpaceMeasure 1 3).real {E | trapEvent p α E u b 1}`.
* **Amended formalization**: `Papers.arxiv_2311_16088.tendsto_prob_floodingTime_le_two_sub` (`LowerBoundsFloodingDiameter.lean`) avoids the final inequality of `eq:maxlb` by summing $\mathbb{P}(\{X_{v,u_k} \ge \dots\} \cap \mathcal{E}_k) \ge \mathbb{P}(\mathcal{E}_k)\,(1 - B_1 - B_2) - \mathbb{P}(\mathcal{E}_k)\,\mathbb{P}(\mathrm{Bad}_{3,k})$ directly over $k \in [n_A]$, bounding the first two bad events uniformly in $k$ (`sum_measureReal_janson_distortion_le` and `exists_prob_star_internal_lt_le`) against $\sum_{k=1}^{n_A}\mathbb{P}(\mathcal{E}_k)$ and bounding the third bad event via $\max_k \mathbb{P}(\mathcal{E}_k)\sum_{k=1}^{n_A}\mathbb{P}(\mathrm{Bad}_{3,k})$ using `prob_trapEvent_le_exp_bound` ($\mathbb{P}(\mathcal{E}_k) \le 2 n^{-(1 - 2\delta)}$) alongside `avg_prob_transmissionTime_le_two_mul_le`. (Section 3.3 `eq:diamlb` already avoids this step by taking $\min_{k \in [n_A]}$.)

### 3. Transposed $(b, c)$ Parameters in the Gauss Hypergeometric Series (Appendix A)

* **Source location**: `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex`, Appendix A (`sec:app`), lines 987–990.
* **Source statement**: In the derivation of `eq:Rp`, the inline definition of the Gauss hypergeometric function writes
  $${}_2F_1(a, b, c, z) := \sum_{n=0}^{\infty} \frac{\Gamma(a + n)\Gamma(c + n)\Gamma(b)}{\Gamma(a)\Gamma(c)\Gamma(b + n)} \frac{z^n}{n!}.$$
* **Note**: The Pochhammer parameters $b$ and $c$ are transposed ($\Gamma(c+n)\Gamma(b)/(\Gamma(c)\Gamma(b+n))$ in place of the standard $\Gamma(b+n)\Gamma(c)/(\Gamma(b)\Gamma(c+n))$), while `eq:Rp` itself requires the standard Gauss hypergeometric function ${}_2F_1(1, \alpha/p, 1 + 1/p, 1/2)$.
* **Formal counterexample**: `Papers.arxiv_2311_16088.transposedHypergeomSeries_counterexample` (`Papers/arxiv-2311.16088/LimitingConstantsSpecial.lean`) proves at $(d, p, \alpha) = (2, 1, 1)$ that `limitingConstant 2 (ENNReal.ofReal 1) 1 = 4 * Real.log 2`, whereas substituting `transposedHypergeomSeries` into the `eq:Rp` prefactor evaluates to `8 ≠ 4 * Real.log 2`.
* **Amended formalization**: `Papers.arxiv_2311_16088.limitingConstant_two_eq_hypergeometric` (`LimitingConstantsSpecial.lean`) proves `eq:Rp` for all `1 ≤ q` and `0 < α < 2` using Mathlib's `ordinaryHypergeometric 1 (α / q) (1 + 1 / q) (1 / 2)`.

### 4. Positive-Shape Domain Restriction in the Gamma-Comparison Identity (Appendix A)

* **Source location**: `LRFPP_vdHofstad_Lodewijks_JSP_v2.tex`, Appendix A (`sec:app`), lines 1010–1016.
* **Source statement**: Under the standing assumption $\alpha \in (0, d)$ of Appendix A, the text writes
  $$\mathbb{E}[M_{d,p}^{(\alpha-d)/p}] = \frac{d\,\Gamma((\alpha - (d - 1))/p)}{\Gamma(1/p)}\,\mathbb{P}\!\Big(\Gamma' > \max_{i=1}^{d-1}\Gamma_i\Big),$$
  where $\Gamma' \sim \mathrm{Gamma}((\alpha - (d - 1))/p, 1)$ and $(\Gamma_i)_{i=1}^{d-1}$ are i.i.d. $\mathrm{Gamma}(1/p, 1)$.
* **Note**: For $\Gamma'$ to have a valid Gamma distribution with shape $(\alpha - (d - 1))/p > 0$, one needs $d - 1 < \alpha < d$ rather than all $\alpha \in (0, d)$. When $d \ge 2$ and $0 < \alpha \le d - 1$, $(\alpha - (d - 1))/p \le 0$, so no $\mathrm{Gamma}((\alpha - (d - 1))/p, 1)$ probability law exists and the Gamma ratio on the right-hand side cannot equal the positive left-hand side expectation.
* **Formal counterexample**: `Papers.arxiv_2311_16088.gammaMax_moment_comparison_counterexample` (`Papers/arxiv-2311.16088/LimitingConstantsSpecial.lean`) proves at $(d, p, \alpha) = (2, 1, 1/2)$ that on the product of two i.i.d. $\mathrm{Gamma}(1, 1)$ variables the moment $\mathbb{E}[(\max(X_0, X_1))^{-3/2}]$ is strictly positive, no probability measure supports a random variable with law `gammaMeasure (-1 / 2) 1`, and $\frac{2\Gamma(-1/2)}{\Gamma(1)} p_{\mathrm{prob}} \le 0$ disagrees with the moment for every $p_{\mathrm{prob}} \in [0, 1]$.
* **Amended formalization**: `Papers.arxiv_2311_16088.gammaMax_moment_eq_prob_gt_max` (`LimitingConstantsSpecial.lean`) proves the Gamma-comparison identity under the sharp assumption `d - 1 < α < d` (`1 ≤ d`, `1 ≤ q`).

## Source & Attribution

- **Title**: *Long-range first-passage percolation on the torus*
- **Author(s)**: Remco van der Hofstad, Bas Lodewijks
- **Copyright**: Copyright © 2025 Remco van der Hofstad, Bas Lodewijks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16088 (`arXiv:2311.16088v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, lemmas, and Appendix A integral and special-function evaluations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Four localized statement discrepancies identified in the compiled LaTeX source (`eq:firstbound` discrete midpoint crossing, `eq:maxlb` index-uniformity step, the transposed `(b, c)` parameters in the Appendix A hypergeometric series definition, and the unstated `d - 1 < α < d` shape restriction in the Appendix A Gamma-comparison identity) are certified with formal counterexamples on genuine carriers and adjusted formulations preserving every theorem of the paper; see `## Formalization Notes`.

**Notes on scope and typography in the compiled TeX:**
* All proved claims of the paper (Theorem `thrm:fpp` parts `typical`, `flooding`, and `diameter`; Remark `rem-FPP-complete` for `α = 0`; Lemma `lemma:tauk`; Sections 2–3 upper and lower bounds; and Appendix A integral, `p = ∞`, `d = 2` hypergeometric, `p → ∞` convergence in `d = 2`, and Gamma-maximum moment identities) are formalized in full. Heuristic remarks (`rem-interpretation-main`, Remark 1.4 on general slowly varying distance functions) and Section 1.3 open problems (fluctuations, hopcounts, fixed endpoints `(u, v)` lower bound, and powers of exponential weights) are not proved claims in the source paper and are not formalized.
* Minor typographical slips in the compiled TeX that do not alter the mathematics are normalized silently to their intended meanings: line 511 prints `E_e` instead of edge weight `T_e = ‖e‖_p^α E_e` in the definition of `X_{u,v}`, line 636 prints `\log j` for `\log k`, line 730 prints `T_{uv}` in the subscript of the bridge minimum over `(x, y)`, and line 822 prints `2 R_n^{-1} \log n` for `3 R_n^{-1} \log n`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2311_16088.Model` | §1.1–1.2, §2.1–2.2 (`sec-model`, `eq:rn`) | `DiscreteTorus`, `torusNorm`, `TorusGraph`, `TorusEdge`, `edgeWeight`, `transmissionTime`, `subsetTransmissionTime`, `torusRateSum`, `exists_subset_rate_sum_bound`, `fppBall`, `discoveryTime`, `floodingTime`, `fppDiameter`, `CanonicalSampleSpace`, `canonicalMeasure` |
| `Papers.arxiv_2311_16088.Exploration` | §2.1–2.2 (`eq:lambdaj`, `eq:Lambdabounds`, `bounds-Gamma-j`) | `TendstoInProbabilityConst`, `tendstoInDistribution_real_of_tendsto_cdf`, `explorationRate`, `explorationRate_le`, `exists_explorationRate_lower_bound`, `ae_injective_transmissionTime`, `fppBall_discoveryTime_eq_iff_of_injective` |
| `Papers.arxiv_2311_16088.ExplorationStep` | §2.1 (`stochastic-bounds`) | `threeWayEdgeConfigEquiv`, `measurePreserving_threeWayEdgeConfigEquiv`, `cutRate`, `subsetExplorationIncrement`, `hasLaw_subsetExplorationIncrement_pi`, `explorationIncrement`, `hasLaw_explorationIncrement_pi` |
| `Papers.arxiv_2311_16088.GrowthRate` | §2.1–2.2 (`lemma:tauk`, `eq:tauinp`), §3.1 (`eq:expballsize`) | `measureReal_harmonic_exp_sum_le`, `tendsto_harmonic_exp_cdf_gumbel`, `expected_card_fppBall_le`, `tendstoInDistribution_discoveryTime_gumbel`, `tendstoInDistribution_discoveryTime_pow`, `tendstoInProbability_discoveryTime_pow` |
| `Papers.arxiv_2311_16088.LimitingConstants` | Appendix A (`sec:app`, `eq:rn-b`–`eq:Rinfty`, `eq:finint`) | `limitingConstant`, `limitingConstant_zero_alpha`, `limitingConstant_pos`, `tendsto_torusRateSum_div_rpow`, `limitingConstant_top`, `limitingConstant_ofReal_eq_incompleteGamma_integral` |
| `Papers.arxiv_2311_16088.LimitingConstantsSpecial` | Appendix A (`eq:intpart`, `eq:Rp`, `eq:Rexp`) | `limitingConstant_two_eq_hypergeometric`, `tendsto_limitingConstant_two_atTop`, `limitingConstant_eq_gammaMax_moment`, `gammaMax_moment_eq_prob_gt_max`, `transposedHypergeomSeries_counterexample`, `gammaMax_moment_comparison_counterexample` |
| `Papers.arxiv_2311_16088.UpperBounds` | §2.3 (`eq:timeub`, `eq:bridge`) | `excessBridgeWeight`, `ae_subsetDiscoveryTime_eq_sum_div`, `subset_cutRate_lower_bound`, `integral_exp_mul_subsetDiscoveryTime_le`, `prob_fppBall_eq_and_excessBridge_ge_le`, `prob_discoveryTime_add_restricted_ge_le`, `prob_transmissionTime_ge_le_of_parameters` |
| `Papers.arxiv_2311_16088.UpperBoundsAsymptotics` | §2.3–2.4 (`eq:nsquarebound`) | `tendsto_mul_prob_transmissionTime_ge_le`, `tendsto_prob_fppDiameter_ge_three_add`, `tendsto_prob_floodingTime_ge_two_add`, `tendsto_prob_transmissionTime_ge_one_add`, `tendsto_prob_random_transmissionTime_ge_one_add` |
| `Papers.arxiv_2311_16088.LowerBoundsTypical` | §3.1 (`sec-typical`, `eq:firstbound`–`eq:secondbound`) | `exists_ball_witness_of_transmissionTime_le_two_mul`, `discrete_midpoint_ball_intersection_counterexample`, `prob_transmissionTime_le_two_mul_le`, `avg_prob_transmissionTime_le_two_mul_le`, `tendsto_prob_typical_distance_fixed_le_one_sub`, `tendsto_prob_typical_distance_le_one_sub` |
| `Papers.arxiv_2311_16088.TrapCoupling` | §3.2 (`sec:floodlb`, `eq:mui`, `eq:Tboundrad`) | `jansonCondExpMap`, `janson_distortion_bound`, `starCompl`, `starMinWeight`, `starRate`, `reweightEdges`, `trapEvent`, `measureReal_trapEvent`, `sum_measureReal_trapEvent`, `measureReal_trapEvent_and_mem` |
| `Papers.arxiv_2311_16088.LowerBoundsFloodingDiameter` | §3.2–3.3 (`eq:Tbound2`, `eq:implied2`, `eq:implied`, `eq:diamlb`) | `pairWeight_reweightEdges_ge`, `transmissionTime_reweightEdges_ge`, `floodingTime_reweightEdges_ge`, `trapEvent_cond_uniform_counterexample`, `sum_measureReal_trapEvent_tendsto_one`, `prob_trapEvent_le_exp_bound`, `sum_measureReal_janson_distortion_le`, `tendsto_prob_floodingTime_le_two_sub`, `tendsto_prob_fppDiameter_le_three_sub` |
| `Papers.arxiv_2311_16088.MainResults` | §1.2 (`thrm:fpp`, `rem-FPP-complete`) | `tendstoInProbability_typical_distance`, `tendstoInProbability_typical_distance_fixed_left`, `tendstoInProbability_floodingTime`, `tendstoInProbability_fppDiameter`, `theorem_fpp`, `tendstoInProbability_canonical_fpp`, `tendstoInProbability_complete_graph_fpp` |
| `Papers.arxiv_2311_16088` | Umbrella re-export | Re-exports all twelve submodules above |

## Main Source Correspondence

* **Theorem `thrm:fpp` (`typical`, `flooding`, `diameter`)**: proved in `Papers.arxiv_2311_16088.theorem_fpp` (together with component theorems `tendstoInProbability_typical_distance`, `tendstoInProbability_floodingTime`, `tendstoInProbability_fppDiameter`, the one-fixed-endpoint strengthening `tendstoInProbability_typical_distance_fixed_left`, and the canonical sample-space instantiation `tendstoInProbability_canonical_fpp`).
* **Remark `rem-FPP-complete` (`α = 0` complete graph specialization)**: proved in `Papers.arxiv_2311_16088.tendstoInProbability_complete_graph_fpp`.
* **Lemma `lemma:tauk` (Gumbel fluctuations and power-scale LLN for discovery times)**: proved in `Papers.arxiv_2311_16088.tendstoInDistribution_discoveryTime_gumbel`, `tendstoInDistribution_discoveryTime_pow`, and `tendstoInProbability_discoveryTime_pow`.
* **Appendix A (`sec:app`)**: limiting constant `R(d, p, α)` proved in `tendsto_torusRateSum_div_rpow`, `limitingConstant_top`, `limitingConstant_ofReal_eq_incompleteGamma_integral`, `limitingConstant_two_eq_hypergeometric`, `tendsto_limitingConstant_two_atTop`, `limitingConstant_eq_gammaMax_moment`, and `gammaMax_moment_eq_prob_gt_max`.
