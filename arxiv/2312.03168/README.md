# Lattice Aggregations of Boxes and Symmetric Functions (`arXiv:2312.03168v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Natasha Rozhkovskaya, *"Lattice aggregations of boxes and symmetric functions"*, `arXiv:2312.03168v1` (`Boxes_12_2023.tex`).

## Formalization Notes

All items below concern statements in `Boxes_12_2023.tex` (`arXiv:2312.03168v1`). Items 1–4 document statement discrepancies accompanied by compiling counterexamples on genuine carriers and sharp amended theorems in `Papers.arxiv_2312_03168`; item 5 documents an additional initial-condition hypothesis needed for the induction in Proposition 7.1(2).

### 1. Support Characterization for Box Aggregation (Section 3.4, Proposition 3.1(4))

- **Source location**: Section 3.4, Proposition 3.1(4) (line 347 of `Boxes_12_2023.tex`, `arXiv:2312.03168v1`).
- **Note**: Item (4) states that $P^z_{x,y} \ne 0$ if and only if $\max(x_i, y_i) \le z_i \le x_i + y_i$ for all $i \in \{1, \dots, l\}$. The forward implication holds, whereas the converse also requires $z_j = x_j + y_j$ for at least one coordinate $j$, because any attachment places $y$ outside the interior of $x$ along at least one coordinate axis.
- **Counterexample**: For $x = (1, 3)$, $y = (1, 2)$, and $z = (1, 3)$ (which belongs to the `"otherwise: 0"` column of Table 1), $\max(x_i, y_i) \le z_i \le x_i + y_i$ holds in both coordinates while $P^z_{x,y} = 0$ (`Papers.arxiv_2312_03168.boxProb_bounds_counterexample`).
- **Formalization**: `Papers.arxiv_2312_03168.boxAggregatesTo_iff` and `Papers.arxiv_2312_03168.boxProb_ne_zero_iff` establish the equivalence with the additional condition $\exists j,\, z_j = x_j + y_j$.

### 2. Constant Term and Zero-Denominator Guards in Lemma 4.1 (Section 4.2)

- **Source location**: Section 4.2, definition of $\mathcal{R}(a,b)[u]$ and Lemma 4.1 (lines 525–539 of `Boxes_12_2023.tex`, `arXiv:2312.03168v1`).
- **Note**:
  1. Line 525 defines $\mathcal{R}(a, b)[u] = \sum_{k=1}^l u^k R_k(a, b)$ starting at $k = 1$, while Lemma 4.1(1) (line 533) states $\mathcal{R}(a, b)[u] = \prod_{i=1}^l (a_i + u b_i)$ and its proof (line 548) sums from $k = 0$ to $l$. The $k = 0$ term is $R_0(a, b) = \prod_{i=1}^l a_i$.
  2. Lemma 4.1(2) (line 537) writes $R_k(a, b) = b_1 \cdots b_l E_{l-k}(a_1/b_1, \dots, a_l/b_l) = a_1 \cdots a_l E_k(b_1/a_1, \dots, b_l/a_l)$ for $a, b \in \mathbb{R}^l$ without requiring $b_i \ne 0$ or $a_i \ne 0$. When a coordinate of $b$ (respectively $a$) is zero, the prefactor $\prod_i b_i$ (respectively $\prod_i a_i$) vanishes while $R_k(a, b)$ can be nonzero.
- **Counterexamples**:
  1. For $l = 2$, $a = b = (1, 1)$, and $u = 1$, $\sum_{k=1}^2 1^k R_k(a, b) = 3 \ne 4 = \prod_{i=1}^2 (a_i + b_i)$ (`Papers.arxiv_2312_03168.boxGenPolyPos_ne_prod_counterexample`).
  2. For $l = 2$, $k = 1$, and $(a, b) = ((1, 1), (1, 0))$ (respectively $((1, 0), (1, 1))$), $R_1(a, b) = 1 \ne 0$ while $(\prod_i b_i) E_1(q) = 0$ (respectively $(\prod_i a_i) E_1(q) = 0$) for every $q \in \mathbb{R}^2$ (`Papers.arxiv_2312_03168.boxSliceSum_right_zero_counterexample`, `Papers.arxiv_2312_03168.boxSliceSum_left_zero_counterexample`).
- **Formalization**: `Papers.arxiv_2312_03168.boxGenPoly_eq_prod` (summing from $k = 0$), `Papers.arxiv_2312_03168.boxGenPolyPos_eq_prod_sub` (summing from $k = 1$), `Papers.arxiv_2312_03168.boxSliceSum_eq_prod_right_mul_elemSymm` (requiring $k \le l$ and $\forall i,\, b_i \ne 0$), and `Papers.arxiv_2312_03168.boxSliceSum_eq_prod_left_mul_elemSymm` (requiring $\forall i,\, a_i \ne 0$).

### 3. Asymptotic Growth Hypothesis in Corollary 5.1 (Section 5.1)

- **Source location**: Section 5.1, Corollary 5.1 (lines 718–729 of `Boxes_12_2023.tex`, `arXiv:2312.03168v1`).
- **Note**: The statement assumes $x_i = O(N)$ as $N \to \infty$ for all $i = 1, \dots, l$ and concludes $M \to 1$. Under standard big-$O$ notation, $x_i = O(N)$ is an upper bound only and allows some side lengths to remain bounded while another grows linearly.
- **Counterexample**: In dimension $l = 3$, the family $x(N) = (N + 1, 1, 1)$ satisfies $x_i(N) = O(N)$ in every coordinate, yet $M(N) = (6N + 27)/(4N + 13) \to 3/2 \ne 1$ (`Papers.arxiv_2312_03168.cor51_isBigO_counterexample`).
- **Formalization**: `Papers.arxiv_2312_03168.tendsto_growthMoment_one_unitBox_of_tendsto_atTop` proves $M(N) \to 1$ whenever $x_i(N) \to \infty$ in every coordinate, and `Papers.arxiv_2312_03168.tendsto_growthMoment_one_unitBox_of_isTheta` specializes this to $x_i(N) = \Theta(N)$.

### 4. Highest-Weight Result for $[\lambda] + [1^l]$ with Repeated Parts (Section 7.2, Table 8)

- **Source location**: Section 7.2, Table 8 (final row, line 1033 of `Boxes_12_2023.tex`, `arXiv:2312.03168v1`).
- **Note**: The final row lists $(\lambda_1 \ge \dots \ge \lambda_{l-1} \ge \lambda_l + 1 > 0)$ as the highest probability weight result of $[\lambda] + [1^l]$. When $\lambda$ contains repeated larger parts of multiplicity at least $3$, summing equal single-direction transition probabilities over the tied parts can exceed the probability of incrementing $\lambda_l$.
- **Counterexample**: For $\lambda = [2, 2, 2, 1]$ ($l = 4$), $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 + 1 > 0$ holds, yet $P^{[2,2,2,2]}_{[2,2,2,1],[1,1,1,1]} = 16/184 < 24/184 = P^{[3,2,2,1]}_{[2,2,2,1],[1,1,1,1]}$ (`Papers.arxiv_2312_03168.table_eight_row5_counterexample`).
- **Formalization**: `Papers.arxiv_2312_03168.isHighestWeightResult_unit_of_strictAnti` proves the result for all strictly decreasing partitions $\lambda_1 > \dots > \lambda_l > 0$ ($l \ge 1$), and `Papers.arxiv_2312_03168.isHighestWeightResult_unit_two` proves it for all length-$2$ partitions satisfying $\lambda_1 \ge \lambda_2 + 1$.

### 5. Initial Second-Part Hypothesis in Proposition 7.1(2) (Section 7.2)

- **Source location**: Section 7.2, Proposition 7.1(2) and its proof (lines 1044–1060 and 1094–1106 of `Boxes_12_2023.tex`, `arXiv:2312.03168v1`).
- **Note**: Proposition 7.1(2) assumes $\lambda^{(1)} = (\lambda_1, \lambda_2)$ satisfies $\lambda_1 > \lambda_2 + 3$ and argues inductively via Proposition 7.1(1) using $\lambda^{(N)}_1 - \lambda^{(N)}_2 = \lambda^{(N-1)}_2 > 3$ for all $N \ge 2$. At $N = 2$, however, $\lambda^{(2)} = (\lambda_1 + \lambda_2, \lambda_1)$ has part difference $\lambda^{(2)}_1 - \lambda^{(2)}_2 = \lambda_2$, which fails to exceed $3$ whenever $\lambda_2 \le 3$ (for example, $\lambda^{(1)} = (5, 1)$ transitions to $\lambda^{(2)} = (6, 5)$, where $\lambda^{(2)}_1 - \lambda^{(2)}_2 = 1 \le 3$ and the next step no longer has a unique highest-weight transition).
- **Counterexample**: For $\lambda^{(1)} = (5, 1)$, $\lambda^{(1)}_1 - \lambda^{(1)}_2 = 4 > 3$ holds, yet $\lambda^{(2)} = [6, 5]$ transitions to $[11, 10]$ with probability $3/22 > 2/22 = P^{[11,6]}_{[6,5],[6,5]}$ (`Papers.arxiv_2312_03168.prop62d_part2_gap_counterexample`).
- **Formalization**: `Papers.arxiv_2312_03168.mostFreqSelfAgg2DSeq_step`, `Papers.arxiv_2312_03168.tendsto_mostFreqSelfAgg2DSeq_prob`, and `Papers.arxiv_2312_03168.tendsto_mostFreqSelfAgg2DSeq_prob_other` include the explicit hypothesis `3 < lam.parts 1` (i.e., $\lambda_2 > 3$ in the paper's 1-based indexing) so that the gap condition $\lambda^{(N)}_0 - \lambda^{(N)}_1 > 3$ persists at $N = 2$ and for all subsequent steps.

## Source & Attribution

- **Title**: *Lattice aggregations of boxes and symmetric functions*
- **Author(s)**: Natasha Rozhkovskaya
- **Copyright**: Copyright © 2023 Natasha Rozhkovskaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03168 (`arXiv:2312.03168v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, corollary, example, and probability table across Sections 3–7 of `arXiv:2312.03168v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1–2 contain informal motivation and experimental background from the DLCA literature.
- Five statement adjustments and discrepancies in `arXiv:2312.03168v1` (all five accompanied by compiling counterexamples and sharp amended theorems) are documented in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Main Results |
|:--- |:--- |:--- |
| Section 3 (Definitions 3.1–3.2, Propositions 3.1–3.2, Examples 3.1–3.3, Tables 1–3) | `Papers/arxiv_2312_03168/BoxAggregation.lean` | Geometric lattice attachments, bijection onto $T = \mathbb{Z}^l \cap \partial R_{x+y}$, formula $\lvert T \rvert = \prod (x_i + y_i + 1) - \prod (x_i + y_i - 1)$, coordinate growth formula $z_{x_i,y_i}(s_i) = \max(x_i, y_i, x_i + y_i - s_i, s_i)$, probability normalization, symmetry, support characterization, 2D rectangle distribution, and $(1,3)+(1,2)$, $(1,3)+(2,1)$ benchmarks. |
| Section 4.2, 4.3, 5.1 (Definition 4.1, Lemma 4.1, Euler operator) | `Papers/arxiv_2312_03168/SymmetricPoly.lean` | Elementary symmetric polynomials $E_k(a_1, \dots, a_n)$ via `MvPolynomial.esymm`, Vieta's root expansion, box-cutting sums $R_k(a, b)$ and generating polynomials $\mathcal{R}(a,b)[u]$, ratio formulas, iterated Euler operator $(u \partial_u)^p$ via Stirling numbers of the second kind, and Macdonald's logarithmic product derivative. |
| Sections 4.1 & 4.3 (Propositions 4.1–4.3, Corollary 4.1) | `Papers/arxiv_2312_03168/GrowthDirections.lean` | Distribution of prescribed growth directions $P(i_1, \dots, i_k)$, distribution of the number of growth directions $P(X = k)$, generating function $\mathcal{M}(u)$, $p$-th moment formula $M^p = ((u \partial_u)^p \mathcal{M}(u))/\mathcal{M}(u)\rvert_{u=2}$, and expected direction count $M^1 = 2 (\ln \mathcal{M}(u))'\rvert_{u=2}$. |
| Section 5 (Proposition 5.1, Examples 5.1–5.3, Corollary 5.1, Markov chain) | `Papers/arxiv_2312_03168/UnitBox.lean` | Unit-box aggregation $x + 1^l \to z$, transition probabilities, expected direction count $M$ in general and in dimensions $2$ and $3$ ($M < 2$ outside $(1,1,1)$), asymptotic limit $M \to 1$, $n$-step Markov chain, Chapman–Kolmogorov equation, and multidimensional weighted-Delannoy recurrence. |
| Section 6 (Definitions 6.1–6.4, Examples 6.1–6.2, Tables 4–7, Proposition 6.1) | `Papers/arxiv_2312_03168/PartitionAggregation.lean` | Fixed-length partitions bridged to `Nat.Partition`, $S_l$-rotation orbits generated by transpositions, equivalence of rotated-box and combinatorial overlap definitions of $[\lambda] + [\mu] \to [\nu]$, orbit-stabilizer permutation sum, normalization, symmetry, largest-part bounds, and Tables 4–7. |
| Section 7.1 & 7.2 (Definition 7.1, Table 8) | `Papers/arxiv_2312_03168/SelfAggregation.lean` | Markov chains of fixed-partition and self-aggregations, reduction of $[\lambda] + [1^l]$ chain to unit-box chain, highest probability weight transitions, Table 8 benchmarks, and distinct-part repair for $[\lambda] + [1^l]$. |
| Section 7.2 & 7.3 (Proposition 7.1, Table 9, Remark 7.1, Example 7.1, Table 10, Figures 11–13) | `Papers/arxiv_2312_03168/SelfAggregationAsymptotics.lean` | 2D self-aggregation distribution, uniqueness of $[\lambda_0 + \lambda_1, \lambda_0]$ for $\lambda_1 + 3 < \lambda_0$, Fibonacci stabilization to golden ratio $\varphi = (1 + \sqrt{5})/2$, vanishing of arbitrary non-maximal sequences $\nu_N \ne \lambda^{(N+1)}$, `[10, 6]` trajectory table, and exact bijection/tie multiplicities for 3D cube self-aggregations (`171` for $[20,20,20]$ and `465` for $[32,32,32]$). |
