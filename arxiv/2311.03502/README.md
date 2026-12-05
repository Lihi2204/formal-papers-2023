# Cluster Formation in Iterated Mean Field Games (`arXiv:2311.03502v1`)

Lean 4 formalization of:

- **Title**: Cluster formation in iterated Mean Field Games
- **Authors**: P. Jameson Graber, Ellie Matter, Rafael Morales, Lindsay North
- **Source**: [arXiv:2311.03502v1](https://arxiv.org/abs/2311.03502) (`math.OC`, 2023-11-06)
- **Namespace**: `Papers.arxiv_2311_03502`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Scope & Formalization Summary

This development formalizes all analytical definitions, propositions, lemmas, theorems, and corollaries in Sections 1–3 of `arXiv:2311.03502v1` on canonical Wasserstein (`TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))`) and Euclidean inner-product space carriers (`EuclideanSpace ℝ (Fin n)`). Section 4 of the preprint (empirical numerical simulation tables and plots for four initial distributions) is outside the scope of this formalization.

### Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_03502/BumpPotential.lean` | Section 4, Eq. (4.1) | Smooth compactly supported interaction potential `bumpPotential` ($C^\infty$, even, global minimum at $0$, strictly increasing on $(0, 1)$, $\varphi''(0) = 2 > 0$, globally bounded derivatives) and `inflectionBumpPotential` for Theorem 3.3 sharpness. |
| `Papers/arxiv_2311_03502/LinearizedSpectrum.lean` | Section 3.1–3.2 (Prop. 3.2, Lemma 3.5, Cor. 3.6, Thm. 3.9) | Injectivity of strictly monotone maps on uniform empirical measures (`eq_self_of_map_uniformProbMeasure_eq_of_strictMono`); eigenvalues $1$ and $1 + t\varphi''(0)$ of `clusterMatrix`; orthogonal zero-mean decomposition (`zeroMeanSubspace`, `meanCoord`, `zeroMeanPart`); $C^2$ spectral stability criterion (`isDiscreteLocallyAsymptoticallyStable_of_contDiff_two_of_spectrum_lt_one`). |
| `Papers/arxiv_2311_03502/WellPosedness.lean` | Section 1–2 (Eqs. 1.3–1.8, Assump. 1.1, Thm. 2.1) | Regular final-cost structure `HasRegularFinalCost`; variational characterization of `bestResponse` (`bestResponse_spec`, `eq_bestResponse_of_critPt`, `lipschitzWith_bestResponse`); strict contraction of `mfgOperator` on `W1Space d` (`contractingWith_mfgOperator`); existence, uniqueness, and stability of `equilibriumMap` (`mfgOperator_equilibriumMap`, `lipschitzWith_equilibriumMap`, `tendsto_equilibriumMap`). |
| `Papers/arxiv_2311_03502/Discretization.lean` | Section 2.2 (Eqs. 2.6–2.10, Lemma 2.3, Density Remark) | Finite-particle `discreteBestResponse`, `discreteOperator`, and `discreteEquilibriumMap`; exact embedding `empiricalW1_discreteEquilibriumMap_eq_equilibriumMap`; approximate contraction error bounds (`tendsto_and_norm_sub_fixedPoint_le_of_approx_succ`, `tendsto_and_norm_sub_fixedPoint_le_of_approx`); $W_1$ convergence of uniform $N$-particle equilibria to continuous equilibria (`exists_uniformW1_dist_equilibriumMap_lt`). |
| `Papers/arxiv_2311_03502/ConvolutionRegularity.lean` | Section 3.1–3.2 (Prop. 3.1, Eq. 3.5) | $C^2$ regularity of `bestResponse` via inverse function theorem (`contDiff_bestResponse`); regularity of pairwise convolution costs `convolutionCost φ` (`hasRegularFinalCost_convolutionCost`, `hasRegularFinalCost_bumpPotential`); characterization and Lipschitz continuity of `discreteEquilibrium1D`; coercivity of `dphiMap1D` (`inner_dphiMap1D_ge`) and $C^2$ regularity of `discreteEquilibrium1D` (`contDiff_discreteEquilibrium1D`). |
| `Papers/arxiv_2311_03502/OneDimDynamics.lean` | Section 3.2 (Thm. 3.3, Def. 3.4, Prop. 3.7, Thm. 3.10, Cor. 3.11) | Characterization of 1D fixed points (`isFixedPt_discreteEquilibrium1D_iff`) and inflection counterexample (`inflectionBumpPotential_spurious_equilibrium`); spread-out configurations (`IsSufficientlySpreadOut`); translation equivariance (`discreteEquilibrium1D_add_smul_onesVec`) and center-of-mass conservation (`meanCoord_discreteEquilibrium1D`); single-cluster local asymptotic stability on `zeroMeanSubspace n` (`isDiscreteLocallyAsymptoticallyStable_singleCluster_zeroMean`) and Lyapunov stability with exponential convergence to the cluster mean on `EuclideanSpace ℝ (Fin n)` (`isDiscreteLyapunovStable_singleCluster`, `exists_tendsto_singleCluster_shifted`). |
| `Papers/arxiv_2311_03502/ClusterSplitting.lean` | Section 3.2 (Lemma 3.12, Thm. 3.13) | Block decoupling of `discreteEquilibrium1D` and its iterates near sufficiently spread-out equilibria (`discreteEquilibrium1D_eq_assembleClusters_of_separated`, `discreteEquilibrium1D_splits_near_spreadOut`, `iterate_discreteEquilibrium1D_splits_near_spreadOut`); multi-cluster local asymptotic stability on the cluster-centered slice (`isDiscreteLocallyAsymptoticallyStableIn_multiCluster`), Lyapunov stability and exponential convergence to `clusterMeanConfig` on `EuclideanSpace ℝ (Fin n)` (`isDiscreteLyapunovStable_multiCluster`, `exists_tendsto_multiCluster_shifted`), and two-cluster witness (`twoCluster_bumpPotential_stability_witness`). |
| `Papers/arxiv_2311_03502.lean` | Top-level export | Re-exports all seven modules above. |

See `## Formalization Notes` for mathematical clarifications and minor indexing/statement adjustments made during formalization.

## Formalization Notes

The notes below record mathematical discrepancies and minor indexing typos identified in the compiled LaTeX source of Graber, Matter, Morales, and North, *"Cluster formation in iterated Mean Field Games"* (`arXiv:2311.03502v1`, `main.tex`), together with the exact formalized statements and Lean counterexamples.

### 1. Best-Response Objective Argument in Equation (1.3)

- **Source location**: `arXiv:2311.03502v1`, `main.tex`, Section 1, Equation (1.3) (line 145).
- **Note**: Equation (1.3) writes
  $$J_t(x, y, m) = \frac{|x - y|^2}{2t} + G(x, m), \qquad y_t^m(x) := \operatorname{argmin} J_t(x, \cdot, m),$$
  evaluating $G$ at the initial state $x$ rather than the optimization variable $y$. Under $G(x, m)$, the minimizer over $y$ is identically $y = x$, which contradicts the first-order optimality condition $y + t D_y G(y, m) = x$ in Equation (2.2) used throughout Theorem 2.1 and Section 3.
- **Formalization**: `bestResponse` in `Papers/arxiv_2311_03502/WellPosedness.lean` minimizes $\frac{\|y - x\|^2}{2t} + G(y, m)$ over $y$, matching Equation (2.2) and Theorem 2.1.

### 2. Summation Upper Limit and Exponent in Lemma 2.3

- **Source location**: `arXiv:2311.03502v1`, `main.tex`, Section 2.2, Lemma 2.3 (lines 386–438).
- **Note**: In the proof of Lemma 2.3 (line 407), iterating $d(x_{j+1}, x^*) \le \alpha d(x_j, x^*) + \varepsilon_j$ for $k$ steps from $x_0$ to $x_k$ expands as
  $$d(x_k, x^*) \le \alpha^k d(x_0, x^*) + \sum_{j=0}^{k-1} \alpha^{k-1-j} \varepsilon_j,$$
  whereas line 407 writes the upper limit as $j = k$ with exponent $\alpha^{k-j}$. When $\varepsilon_j \le \alpha^j$ (so $\varepsilon_0 \le 1$), each term in the sum is bounded by $\alpha^{k-1}$, yielding $k \alpha^{k-1}$ rather than $k \alpha^k$ at $k = 1$ (for $x_0 = x^* = 0$, $T(x) = \alpha x$, and $x_1 = 1$, we have $d(x_1, x^*) = 1 > \alpha = 1 \cdot \alpha^1$).
- **Formalization**: `Papers/arxiv_2311_03502/Discretization.lean` proves both the exact finite-sum bound `tendsto_and_norm_sub_fixedPoint_le_of_approx_succ` ($\sum_{j=0}^{k-1} \alpha^{k-1-j} \varepsilon_j$) and the asymptotic geometric bound `tendsto_and_norm_sub_fixedPoint_le_of_approx` ($\varepsilon_j \le C \alpha^j \implies d(x_k, x^*) \le \alpha^k d(x_0, x^*) + C k \alpha^{k-1}$).

### 3. Strict Derivative Positivity in Theorem 3.3

- **Source location**: `arXiv:2311.03502v1`, `main.tex`, Section 3.2, Theorem 3.3 (line 590).
- **Note**: Theorem 3.3 states that $\varphi$ is "increasing on $(0, r)$" and concludes that every fixed point of $\tilde{E}_n^t$ satisfies $x_j = x_k$ or $|x_j - x_k| \ge r$. If $\varphi$ is merely non-decreasing on $(0, r)$ with a horizontal inflection point $\varphi'(x_0) = 0$ at some $x_0 \in (0, r)$, then the two-particle configuration $(0, x_0)$ satisfies $\varphi'(0 - x_0) = \varphi'(x_0 - 0) = 0$ and is therefore a spurious fixed point with $|0 - x_0| = x_0 < r$.
- **Formalization**: `IsAttractiveClusterPotential` in `Papers/arxiv_2311_03502/OneDimDynamics.lean` requires $\varphi'(x) > 0$ on $(0, r)$ (which holds for the bump potential in Equation (4.1)), under which `isFixedPt_discreteEquilibrium1D_iff` proves Theorem 3.3. The theorem `inflectionBumpPotential_spurious_equilibrium` constructs a $C^\infty$, even, compactly supported potential on $[-2, 2]$ strictly increasing on $(0, 2)$ with $\psi'(1) = 0$ for which $(0, 1)$ is a spurious fixed point at separation $1 < 2$.

### 4. Translation Non-Isolation and Ambient Stability in Corollary 3.11 and Theorem 3.13

- **Source location**: `arXiv:2311.03502v1`, `main.tex`, Section 3.2, Corollary 3.11 (line 872) and Theorem 3.13 (line 953).
- **Note**: By translation equivariance (Proposition 3.7), $\tilde{E}_n^t(x^* + \alpha (1, \dots, 1)) = x^* + \alpha (1, \dots, 1)$ for every $\alpha \in \mathbb{R}$ and every equilibrium $x^*$. Consequently, no equilibrium $x^*$ is isolated in $\mathbb{R}^n$, and trajectories starting at $x^* + \alpha (1, \dots, 1)$ with $\alpha \ne 0$ remain constant at distance $|\alpha|\sqrt{n} > 0$ rather than converging to $x^*$. Thus $x^*$ is not locally asymptotically stable to the fixed point $x^*$ on the full ambient space $\mathbb{R}^n$.
- **Formalization**: `not_isDiscreteLocallyAsymptoticallyStable_singleCluster_full` (`OneDimDynamics.lean`) proves that no single-cluster equilibrium is locally asymptotically stable on `EuclideanSpace ℝ (Fin n)`. The sharp ambient and subspace conclusions are formalized in `OneDimDynamics.lean` and `ClusterSplitting.lean`:
  1. `isDiscreteLyapunovStable_singleCluster` and `isDiscreteLyapunovStable_multiCluster`: Lyapunov stability of $x^*$ on all of `EuclideanSpace ℝ (Fin n)`.
  2. `exists_tendsto_singleCluster_shifted` and `exists_tendsto_multiCluster_shifted`: local exponential convergence of $(\tilde{E}_n^t)^k(x)$ to the shifted cluster-mean equilibrium `clusterMeanConfig e x` on `EuclideanSpace ℝ (Fin n)`.
  3. `isDiscreteLocallyAsymptoticallyStable_singleCluster_zeroMean` and `isDiscreteLocallyAsymptoticallyStableIn_multiCluster`: local asymptotic stability of $x^*$ on the cluster-centered zero-mean subspace.

### 5. Minor Indexing and Ordering Remarks in Section 3

- **Proposition 3.2 (`main.tex`, Section 3.1, lines 497–511)**: The proof on line 509 assumes distinct ordered support points $x_1 < x_2 < \dots < x_n$; in `LinearizedSpectrum.lean`, `eq_self_of_map_uniformProbMeasure_eq_of_strictMono` establishes $y(a) = a$ on $\operatorname{supp}(\mu)$ for arbitrary $x : \operatorname{Fin} n \to \mathbb{R}$ without requiring distinctness, and in `ConvolutionRegularity.lean`, `inner_dphiMap1D_ge` establishes coercivity $\langle v, D\Phi(y)v\rangle \ge (1 - t\lambda_1)\|v\|^2$ directly for all $y \in \mathbb{R}^n$ without any coordinate ordering assumption.
- **Matrix $B$ Off-Diagonal Indexing (`main.tex`, lines 580–585)**: In the display $A = I + \frac{t}{n} B$, the off-diagonal entries of $B$ are written $-\varphi''(y_j - y_i)$ for $(i, j)$ with $i \ne j$ (with row $2$, column $n$ printed as $-\varphi''(y_n - y_1)$ instead of $-\varphi''(y_n - y_2)$); since $\varphi''$ is even, $-\varphi''(y_j - y_i) = -\varphi''(y_i - y_j)$.
- **Lemma 3.12 (`main.tex`, Section 3.2, line 914)**: The statement indexes clusters $m = 1, \dots, i$ with sizes $k_m - k_{m-1}$ while writing $t_m = \frac{t(k_{m+1} - k_m)}{n}$ (0-indexed $m = 0, \dots, i-1$, as used in the proof on line 917). `ClusterSplitting.lean` uses 0-indexed `q : Fin m` with cluster sizes `s : Fin m → ℕ` and rescaled step `clusterTime t n (s q) = t * (s q : ℝ) / (n : ℝ)`.

## Source & Attribution

- **Title**: Cluster formation in iterated Mean Field Games
- **Authors**: P. Jameson Graber, Ellie Matter, Rafael Morales, Lindsay North
- **Source**: [https://arxiv.org/abs/2311.03502](https://arxiv.org/abs/2311.03502) (`arXiv:2311.03502v1`)
- **Copyright**: Copyright © 2023 P. Jameson Graber, Ellie Matter, Rafael Morales, and Lindsay North, retained under the license.
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2311_03502/` and `Papers/arxiv_2311_03502.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2311.03502v1` by translating and formalizing the mathematical definitions, statements, and proofs into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by P. Jameson Graber, Ellie Matter, Rafael Morales, or Lindsay North is implied.
