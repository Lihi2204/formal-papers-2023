# On Bipartite Coverings of Graphs and Multigraphs (`arXiv:2307.16784v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Noga Alon, *On bipartite coverings of graphs and multigraphs* (`arXiv:2307.16784v1`). All definitions, intermediate lemmas, theorems, tightness constructions, and coding-theoretic prerequisites (including the Gilbert–Varshamov bounds and extended primitive binary Bose–Chaudhuri–Hocquenghem codes) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

### 1. Lower Bound `λ ≥ 2` in Theorem 1.2, Item (2) (`main.tex`, lines 143–146, `arXiv:2307.16784v1`)

- **Compiled source statement**: Theorem 1.2, item (2) (`main.tex`, lines 143–146, `arXiv:2307.16784v1`) states that for any $n$ and $\lambda \le 0.5 \log_2 n$,
  $$\mathrm{cap}(n, \lambda) \le n\left[\log_2 n + (\lambda - 1)\left(\log_2\left(\frac{\log_2 n}{\lambda - 1}\right) + 4\right)\right].$$
- **Boundary discrepancy at `λ = 1`**: Both the fraction $\frac{\log_2 n}{\lambda - 1}$ in the statement and the Gilbert–Varshamov step $2^k \left(\frac{ek}{\lambda - 1}\right)^{-(\lambda - 1)}$ in the proof (`main.tex`, line 325) require $\lambda - 1 \ge 1$, i.e., $\lambda \ge 2$. Even under the convention $0 \cdot \log_2(\cdot / 0) = 0$ at $\lambda = 1$, taking $n = 5$ and $\lambda = 1$ satisfies $n \ge 2$ and $1 \le 0.5 \log_2 5 \approx 1.161$, whereas the right-hand side reduces to $5 \log_2 5 \approx 11.61 < 12 = \mathrm{cap}(5, 1)$ (since every bipartite covering $(H_1, \dots, H_m)$ of $K_5$ with vertex multiplicities $x_1, \dots, x_5 \in \mathbb{N}$ satisfies $\sum_{j=1}^5 2^{-x_j} \le 1$, forcing $\sum_{j=1}^5 x_j \ge 12$).
- **Formalized statement and verified counterexample**: `Papers.arxiv_2307_16784.minCoverCapacity_le_of_le_half_logb` in `Papers/arxiv_2307_16784/CodeCoverUpperBound.lean` includes the hypothesis `2 ≤ lam` (which together with `(lam : ℝ) ≤ 0.5 * Real.logb 2 n` implies `16 ≤ n`), and `minCoverCapacity_five_one` together with `not_minCoverCapacity_five_one_le_five_mul_logb_five` verifies `(1 : ℝ) ≤ 0.5 * Real.logb 2 5` and `¬ ((minCoverCapacity 5 1 : ℝ) ≤ 5 * Real.logb 2 5)` under standard Lean axioms.

## Source & Attribution

- **Title**: *On bipartite coverings of graphs and multigraphs*
- **Author(s)**: Noga Alon
- **Copyright**: Copyright © 2023 Noga Alon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16784 (`arXiv:2307.16784v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, display inequality, and formalizable tightness construction in `arXiv:2307.16784v1` is formalized inside `namespace Papers.arxiv_2307_16784`:

1. **Core carriers and definitions (`Papers/arxiv_2307_16784/Defs.lean`)**:
   - Bipartite subgraph coverings `IsBipartiteSubgraphCover` of arbitrary simple graphs `G : SimpleGraph V` by bipartite subgraphs `H : ι → (⊤ : SimpleGraph V).Subgraph`, `λ`-fold coverings `IsCompleteMultigraphBipartiteCover` of `K_V^λ`, and total vertex capacity `coverCapacity`.
   - Complete bipartite subgraphs `completeBipartiteSubgraph` and the without-loss-of-generality color-class extraction `exists_color_classes_of_isBipartite` connecting `coverCapacity` to `∑ v, SimpleGraph.bipartiteCoverMemDegree L R v`.
   - Minimum multigraph covering capacity `minCoverCapacity` ($\mathrm{cap}(n, \lambda)$), minimum binary code length `minBinaryCodeLength` ($k(n, \lambda)$), and local vertex independence number `localIndepNum` ($\alpha_i$).

2. **Lower bounds and tightness for complete multigraphs (`Papers/arxiv_2307_16784/MantelTightness.lean`, `Papers/arxiv_2307_16784/CompleteLowerBound.lean`)**:
   - **Theorem 1.1**: `max_le_minCoverCapacity` and `max_floor_le_minCoverCapacity` establishing
     $$\mathrm{cap}(n, \lambda) \ge \max\left\{2\lambda(n - 1),\; n\left[\log_2 n + \lfloor (\lambda - 1)/2 \rfloor \log_2\left(\frac{2\log_2 n}{\lambda - 1}\right)\right]\right\}$$
     for all $n \ge 2$ and $\lambda \ge 1$, via Mantel's edge bound, pairwise disjoint low-discrepancy events on $\{0,1\}^m$, Equation (1) (`\label{e21}`, `sum_div_pow_mul_two_rpow_neg_le_one`), second-derivative convexity of $x \mapsto (x/r)^r 2^{-x}$ on $[2r + 1, \infty)$ (`convexOn_div_pow_mul_two_rpow_neg`), and Jensen's inequality.
   - **Section 2.1 tightness constructions**: closure under multiplicity addition (`minCoverCapacity_add_eq_of_eq`), balanced-bipartition tightness at $\lambda = \binom{n-2}{n/2 - 1} = \frac{n}{4n - 4}\binom{n}{n/2}$ for even $n \ge 2$ (`minCoverCapacity_even_balanced_eq`), infinitely many tight $\lambda \ge 1$ for every even $n \ge 2$ (`infinite_tight_minCoverCapacity_of_even`), and Hadamard-matrix tightness at $\lambda = n / 2$ (`minCoverCapacity_div_two_eq_of_isHadamard`).

3. **Coding-theoretic upper bounds for complete multigraphs (`Papers/arxiv_2307_16784/CodeCoverUpperBound.lean`, `Papers/arxiv_2307_16784/CompleteUpperBound.lean`, `PaperLib/InformationTheory/Coding/ExtendedBCH.lean`)**:
   - **Theorem 1.2**:
     - Main inequality $\mathrm{cap}(n, \lambda) \le n \cdot k(n, \lambda)$ (`minCoverCapacity_le_mul_minBinaryCodeLength`) and power-of-two Hansel tightness $\mathrm{cap}(2^k, 1) = k \cdot 2^k$ (`minCoverCapacity_pow_two_one`).
     - Item (1): $\mathrm{cap}(n, 2) \le n(\lceil \log_2 n \rceil + 1) < n(\log_2 n + 2)$ for $n \ge 2$ (`minCoverCapacity_two_le_mul_ceil_logb_add_one`).
     - Item (2): $\mathrm{cap}(n, \lambda) \le n[\log_2 n + (\lambda - 1)(\log_2(\frac{\log_2 n}{\lambda - 1}) + 4)]$ for $2 \le \lambda \le 0.5 \log_2 n$ (`minCoverCapacity_le_of_le_half_logb`; see `## Formalization Notes` for the $\lambda = 1$ boundary note and verified counterexample at $n = 5, \lambda = 1$).
     - Item (3): $\mathrm{cap}(n, \lambda) \le \frac{\lambda}{c} n$ for $0 < c < 1/2$ and $\lambda \ge c \frac{\log_2 n}{1 - H(c)}$ (`minCoverCapacity_le_div_mul`, `minCoverCapacity_le_div_mul_logb`).
     - Item (4): infinitely many $n \ge 2$ satisfying $\mathrm{cap}(n, \lambda) \le n[\log_2 n + \lfloor (\lambda - 1)/2 \rfloor \log_2 \log_2 n + 2]$ (`infinite_minCoverCapacity_le_bch`, `infinite_minCoverCapacity_le_bch_floor`), constructed from extended primitive binary BCH codes over $\mathbb{F}_{2^m}$ (`CodingTheory.exists_linearCode_fin_pow_two_extendedBCH`).

4. **General graphs (`Papers/arxiv_2307_16784/GeneralGraphs.lean`)**:
   - **Lemma 3.1**: `sum_prob_div_le_one` (arbitrary probability spaces) and `sum_prob_div_le_one_discrete` (discrete probability spaces).
   - **Theorem 1.4**: $\mathrm{cap}(\mathcal{H}) \ge \sum_{i} \log_2(|V| / \alpha_i)$ (`sum_logb_card_div_localIndepNum_le_coverCapacity`, `sum_logb_div_localIndepNum_le_coverCapacity_fin`).
   - **Theorem 1.3 (`\label{t13}`, Katona–Szemerédi)**: $\mathrm{cap}(\mathcal{H}) \ge \sum_{i} \log_2(|V| / (|V| - d_i))$ (`sum_logb_card_div_sub_degree_le_coverCapacity`, `sum_logb_div_sub_degree_le_coverCapacity_fin`), together with strict separation on the $5$-cycle $C_5$ (`cycleGraph_five_katona_szemeredi_lt_alon`).

The motivating probabilistic discussion of binomial random graphs $G(n, 0.5)$ in the introduction (`main.tex`, lines 183–195) is informal narrative commentary rather than a numbered statement; strict improvement of Theorem 1.4 over Theorem 1.3 is witnessed deterministically on `SimpleGraph.cycleGraph 5`.

## Source Correspondence Summary

| Source item (`arXiv:2307.16784v1`) | Lean declaration(s) in `Papers.arxiv_2307_16784` | Module |
|:--- |:--- |:--- |
| Hansel bound & $n = 2^k$ tightness (lines 86–90) | `card_mul_logb_le_coverCapacity_top`, `minCoverCapacity_pow_two_one` | `GeneralGraphs.lean`, `CodeCoverUpperBound.lean` |
| Theorem 1.1 & Eq. (1) | `max_le_minCoverCapacity`, `max_floor_le_minCoverCapacity`, `sum_div_pow_mul_two_rpow_neg_le_one` | `CompleteLowerBound.lean` |
| §2.1 Mantel tightness (lines 220–226) | `minCoverCapacity_add_eq_of_eq`, `minCoverCapacity_even_balanced_eq`, `infinite_tight_minCoverCapacity_of_even`, `minCoverCapacity_div_two_eq_of_isHadamard` | `MantelTightness.lean` |
| Theorem 1.2 main & item (1) | `minCoverCapacity_le_mul_minBinaryCodeLength`, `minCoverCapacity_two_le_mul_ceil_logb_add_one` | `CodeCoverUpperBound.lean` |
| Theorem 1.2 item (2) (`2 ≤ λ`) | `minCoverCapacity_le_of_le_half_logb` | `CodeCoverUpperBound.lean` |
| Theorem 1.2 item (3) | `minCoverCapacity_le_div_mul`, `minCoverCapacity_le_div_mul_logb` | `CompleteUpperBound.lean` |
| Theorem 1.2 item (4) | `infinite_minCoverCapacity_le_bch`, `infinite_minCoverCapacity_le_bch_floor` | `CompleteUpperBound.lean` |
| Theorem 1.3 (`\label{t13}`, Katona–Szemerédi) | `sum_logb_card_div_sub_degree_le_coverCapacity`, `sum_logb_div_sub_degree_le_coverCapacity_fin` | `GeneralGraphs.lean` |
| Theorem 1.4 | `sum_logb_card_div_localIndepNum_le_coverCapacity`, `sum_logb_div_localIndepNum_le_coverCapacity_fin` | `GeneralGraphs.lean` |
| Lemma 3.1 | `sum_prob_div_le_one`, `sum_prob_div_le_one_discrete` | `GeneralGraphs.lean` |
