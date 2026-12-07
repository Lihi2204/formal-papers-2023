# Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains (`arXiv:2303.14261`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alexander Dukhovny, *"Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains"* (`arXiv:2303.14261`, `math.OC`, 2023), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical discrepancies between the compiled LaTeX source of Alexander Dukhovny, *"Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains"* (`arXiv:2303.14261`, `main.tex`), and the exact mathematical statements formalized in `Papers/arxiv_2303_14261/`.

### 1. Maximum Value Formula in Lemma 2 (`main.tex`, line 135)

- **Source text**: Lemma 2 (`main.tex`, lines 133–135) states that the maximum value of $\mathcal{D}(F \Vert I)\vert_W$ is
  $$\sum_{k=1}^K [\Delta_k M \Delta_k n) - \Delta_k M \ln \Delta_k n)].$$
- **Note**: Substituting the uniform interval increments $\Delta_i F = \Delta_k M / \Delta_k n$ ($i \in I_k$, $|I_k| = \Delta_k n$) into $-\sum_{i=1}^n (\Delta_i F)\ln(\Delta_i F)$ yields
  $$-\sum_{k=1}^K \Delta_k n \cdot \frac{\Delta_k M}{\Delta_k n}\ln\!\left(\frac{\Delta_k M}{\Delta_k n}\right) = \sum_{k=1}^K \left[\Delta_k M \ln(\Delta_k n) - \Delta_k M \ln(\Delta_k M)\right],$$
  which also matches the $K = 1$ specialization $M \ln n - M \ln M$ given immediately below at `main.tex` line 173.
- **Concrete counterexample to the literal formula**: Take $n = 2$, $K = 1$, $n_0 = 0$, $n_1 = 2$, $M_0 = 0$, $M_1 = 2$ ($\Delta_1 n = 2$, $\Delta_1 M = 2$), and $F(i) = i$. Then $\Delta_1 F = \Delta_2 F = 1$, so $\mathcal{D}(F \Vert I)\vert_W = -2 \cdot (1 \ln 1) = 0 = 2 \ln 2 - 2 \ln 2$, whereas the literal expression gives $2 \cdot 2 - 2 \ln 2 = 4 - 2 \ln 2 \ne 0$.
- **Formalization**: Amended in `chainRelDiv_piecewiseLinearGF` and `chainRelDiv_le_piecewiseLinearGF` (`Papers/arxiv_2303_14261/Basic.lean`).

### 2. Piecewise-Linear Intercept $a_k$ in Lemma 2 (`main.tex`, line 144)

- **Source text**: Lemma 2 (`main.tex`, lines 139–145) defines $F(i) = a_k + b_k i$ on $I_k = (n_{k-1}, n_k]$ with
  $$b_k = \frac{\Delta_k M}{\Delta_k n}, \qquad a_k = M_k - b_k n_{k-1}.$$
- **Note**: For $F(i) = a_k + b_k i$ to satisfy the boundary conditions $F(n_{k-1}) = M_{k-1}$ and $F(n_k) = M_k$, the intercept must be $a_k = M_{k-1} - b_k n_{k-1} = M_k - b_k n_k$. Using $a_k = M_k - b_k n_{k-1}$ shifts $F(i)$ upward by $\Delta_k M = M_k - M_{k-1} > 0$, giving $F(n_k) = 2 M_k - M_{k-1} \ne M_k$.
- **Concrete counterexample**: Take $n = 2$, $K = 1$, $n_0 = 0$, $n_1 = 2$, $M_0 = 0$, $M_1 = 2$. Then $b_1 = 1$, and $a_1 = M_1 - b_1 n_0 = 2 - 0 = 2$ gives $F(2) = 2 + 1 \cdot 2 = 4 \ne 2 = M_1$, whereas $a_1 = M_0 - b_1 n_0 = 0$ gives $F(0) = 0$ and $F(2) = 2$.
- **Formalization**: Amended in `piecewiseLinearGF`, `piecewiseLinearGF_knot`, and `piecewiseLinearGF_of_mem_Ioc` (`Papers/arxiv_2303_14261/Basic.lean`).

### 3. Vertex Count vs. Step Count $K$ in Chain Bundles (`main.tex`, lines 201, 220, 294, 298, 307, 316)

- **Source text**: Section 3 (`main.tex`, line 201) states that all maximal chains in $W = \prod_{r=1}^R \{0, \dots, n_r\}$ have the same number of elements $K = 1 + n_1 + \dots + n_R$, while line 220 indexes a maximal chain as $\{\vec{i}(k), k = 0, 1, \dots, K\}$ with $K$ increments ($k = 1, \dots, K$), and Section 4 (`main.tex`, lines 294, 298, 307, 316) writes $F(\vec{i}) = m + N(\vec{i})\frac{M - m}{K}$ and $\mathcal{D}(F \Vert N)\vert_{MC} = (M-m)\ln K - (M-m)\ln(M-m)$.
- **Note**: A sequence $\{\vec{i}(0), \vec{i}(1), \dots, \vec{i}(L)\}$ of adjacent vectors from $\vec{0}$ to $\vec{n}$ has $L = \sum_{r=1}^R n_r$ increments (steps) and $L + 1 = 1 + \sum_{r=1}^R n_r$ vertices. At the top element $\vec{n}$, $N(\vec{n}) = L$, so $m + N(\vec{n})\frac{M - m}{L} = M$, whereas dividing by $1 + L$ yields $m + \frac{L}{1 + L}(M - m) \ne M$.
- **Concrete counterexample**: For a single chain $R = 1, n_1 = 2$ ($W = \{0, 1, 2\}$), there are $3$ vertices and $L = 2$ steps. With $m = 0, M = 2$, $F(2) = 0 + 2 \cdot \frac{2}{2} = 2 = M$, whereas dividing by $K = 1 + 2 = 3$ gives $F(2) = \frac{4}{3} \ne 2$.
- **Formalization**: Repaired by distinguishing `totalSteps n` ($L = \sum_{r=1}^R n_r$) from the vertex index type `Fin (totalSteps n + 1)` across `ChainBundle.lean` and `HeightDependent.lean`.

### 4. Order-Monotonicity on Partial Orders & Corollary 1 Subscript (`main.tex`, lines 190, 394)

- **Source text & formalization notes**:
  - In Section 2 (`main.tex`, line 61), a grading function on a *totally* ordered set $(W, \prec)$ is characterized by $w \prec v \iff F(w) < F(v)$. In Section 3 (`main.tex`, line 190 & line 227), $W$ is a direct product poset (not linearly ordered when $R \ge 2$ and $n_r \ge 1$): on incomparable elements such as $(1, 0)$ and $(0, 1)$ in $\{0, 1\}^2$ with $F(i_1, i_2) = i_1 + 2 i_2$, $F(1, 0) = 1 < 2 = F(0, 1)$ holds even though $(1, 0) \not< (0, 1)$. Thus on general posets a grading function is strictly order-monotone (`StrictMono F`: $w < v \implies F(w) < F(v)$), which agrees with $w < v \iff F(w) < F(v)$ whenever $W$ is linearly ordered (`isGradingFunction_iff_of_linearOrder`).
  - In Corollary 1 (`main.tex`, line 394), the displayed equation prints `\mathcal{D}(F_r \Vert N_r)\vert_{W_R}` with an uppercase subscript `W_R` instead of `W_r` (or `X_r`); formalized with the component chain index `r : Fin R` in `bundleRelDiv_completelyAdditivelySeparable_natural`.

## Source & Attribution

- **Title**: *Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
- **Author(s)**: Alexander Dukhovny
- **Copyright**: Copyright © 2023 Alexander Dukhovny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14261 (`arXiv:2303.14261v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, property, lemma, proposition, corollary, and optimization derivation across Sections 2–6 of `arXiv:2303.14261` is formalized inside `namespace Papers.arxiv_2303_14261` under standard Lean axioms:

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2303_14261/Basic.lean` | `IsGradingFunction`, `chainRelDiv`, `countableRelDiv`, `chainRelDiv_add_const`, `chainRelDiv_smul_smul`, `chainRelDiv_smul_ordinal`, `chainRelDiv_ordinal_eq_disorderEntropy`, `shannonEntropy_le_log` (Lemma 1), `shannonEntropy_eq_log_iff`, `piecewiseLinearGF` (Lemma 2), `chainRelDiv_piecewiseLinearGF`, `chainRelDiv_le_piecewiseLinearGF`, `chainRelDiv_eq_piecewiseLinearGF_iff`, `chainRelDiv_linearGF` |
| Section 3 | `Papers/arxiv_2303_14261/ChainBundle.lean` | `ChainBundle`, `height`, `naturalGF`, `IsAdjacent`, `MaximalChain`, `canonicalMaximalChain`, `exists_maximalChain_through`, `relDivAlong`, `bundleRelDiv`, `singleChainLinearFeasibleInfeasible`, `singleChainLinearConstCoeff`, `singleChainLagrange_imp_exp`, `singleChainExpFamily_isMax`, `singleChainGeometric_specialCase` |
| Section 4 | `Papers/arxiv_2303_14261/HeightDependent.lean` | `linearHeightGF`, `bundleRelDiv_linearHeightGF`, `bundleRelDiv_le_linearHeightGF`, `IsHeightDependent`, `heightProfileGF`, `bundleRelDiv_heightProfileGF`, `heightDependent_unconstrained_mrdp`, `heightDependent_linearConstrained_mrdp` |
| Section 5 | `Papers/arxiv_2303_14261/AdditivelySeparable.lean` | `pairBundle`, `bundleProdOrderIso`, `IsAdditivelySeparable`, `spliceMaximalChains`, `projLeftMaximalChain`, `projRightMaximalChain`, `relDivAlong_addSeparable`, `bundleRelDiv_addSeparable` (Proposition 1) |
| Section 5 | `Papers/arxiv_2303_14261/CompletelySeparable.lean` | `bundleRelDiv_finOne`, `IsCompletelyAdditivelySeparable`, `bundleRelDiv_completelyAdditivelySeparable` (Corollary 1), `bundleRelDiv_completelyAdditivelySeparable_natural`, `completelyAddSeparable_decoupled_mrdp`, `bundleRelDiv_affineHeightAdjusted` |
| Section 6 | `Papers/arxiv_2303_14261/ParameterControlled.lean` | `paramControlledGF`, `bundleRelDiv_paramControlledGF`, `paramControlledLagrange_iff_exp`, `existsUnique_paramControlled_multiplier`, `paramControlled_globalMax`, `paramControlled_equalSpread`, `nonvacuous_twoChain_bundle_witness` |

## Statement Discrepancies

Four minor typographical discrepancies in `arXiv:2303.14261` (`main.tex`) are documented with concrete counterexamples in `## Formalization Notes` and repaired in the formalized statements:

1. **Lemma 2 (`main.tex` line 135)**: maximum relative divergence printed as $\sum_{k=1}^K [\Delta_k M \Delta_k n) - \Delta_k M \ln \Delta_k n)]$ instead of $\sum_{k=1}^K [\Delta_k M \ln(\Delta_k n) - \Delta_k M \ln(\Delta_k M)]$.
2. **Lemma 2 (`main.tex` line 144)**: piecewise-linear intercept printed as $a_k = M_k - b_k n_{k-1}$ instead of $a_k = M_{k-1} - b_k n_{k-1} = M_k - b_k n_k$.
3. **Sections 3–4 (`main.tex` lines 201, 220, 294, 298, 307, 316)**: conflation of vertex count $1 + \sum_{r=1}^R n_r$ and step count $L = \sum_{r=1}^R n_r$ under the single letter $K$.
4. **Section 3 (`main.tex` line 190) & Section 5 (`main.tex` line 394)**: biconditional vs. forward implication for grading functions on non-linear product posets, and the subscript `\vert_{W_R}` instead of `\vert_{W_r}` in Corollary 1.
