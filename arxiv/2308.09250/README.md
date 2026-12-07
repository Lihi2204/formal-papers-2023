# Capacity Bounds for Hyperbolic Neural Network Representations of Latent Tree Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical results in *"Capacity Bounds for Hyperbolic Neural Network Representations of Latent Tree Structures"* (`arXiv:2308.09250v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2308.09250v1`), together with the compiling Lean 4 counterexamples and amended statements proved in this formalization.

### 1. Section 2.1 — Hyperbolic Distance Formula Omits $\operatorname{arcosh}$

- **Source location**: `main.tex`, Section 2.1, lines 103–113.
- **Note**: The display defines the distance on $\mathbb{H}^d_{\kappa}$ as
  $$d_{\kappa}(x, y) := \frac{1}{\sqrt{|\kappa|}} \cosh\!\left(x_{d+1}y_{d+1} - \sum_{i=1}^d x_i y_i\right),$$
  omitting the inverse hyperbolic cosine $\operatorname{arcosh}$. On the diagonal $y = x \in \mathbb{H}^d_{\kappa}$, the defining hyperboloid relation gives $x_{d+1}^2 - \sum_{i=1}^d x_i^2 = 1$, so the literal formula evaluates to $\frac{1}{\sqrt{|\kappa|}} \cosh(1) \neq 0$, violating $d_{\kappa}(x, x) = 0$.
- **Lean counterexample**: `Papers.arxiv_2308_09250.literalCoshDist_self_ne_zero` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean).
- **Formalization**: Define $d_{\kappa}(x, y) = \frac{1}{\sqrt{|\kappa|}} \operatorname{arcosh}\!\big(x_{d+1}y_{d+1} - \sum_{i=1}^d x_i y_i\big)$ (`hyperbolicDist` and `CurvedHyperbolicSpace` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean)).

### 2. Section 2.1 — Time Coordinate of the Tangent Space $T_{\boldsymbol{1}_n}(\mathbb{H}^n)$

- **Source location**: `main.tex`, Section 2.1, lines 129–136, Equation (1).
- **Note**: The text states that $x \in T_{\boldsymbol{1}_n}(\mathbb{H}^n)$ only if $x = (x_1, \dots, x_n, 1)$, and defines $\pi_n, \iota_n$ using last coordinate $1$ instead of $0$. By the defining Lorentzian orthogonality condition $y_{n+1} x_{n+1} = \sum_{i=1}^n y_i x_i$ (`main.tex` lines 123–127) at the origin $\boldsymbol{1}_n = (0, \dots, 0, 1)$, every tangent vector $y \in T_{\boldsymbol{1}_n}(\mathbb{H}^n)$ satisfies $y_{n+1} = 0$.
- **Lean counterexamples**: `Papers.arxiv_2308_09250.not_mem_tangent_originPoint_one` and `Papers.arxiv_2308_09250.not_mem_tangent_originPoint_of_fst_one` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean).
- **Formalization**: Identify $T_{\boldsymbol{1}_n}(\mathbb{H}^n)$ with $\mathbb{R}^n$ via zero time coordinate (`piTangent` and `iotaTangent` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean)).

### 3. Section 2.1 — Sign in the Logarithmic Map $\operatorname{log}_x(y)$

- **Source location**: `main.tex`, Section 2.1, lines 168–180.
- **Note**: With the Minkowski bilinear form $\langle u | v \rangle_M := -u_{d+1}v_{d+1} + \sum_{i=1}^d u_i v_i$ (`main.tex` line 204), the display writes $y - \langle x | y \rangle_M x$ in the numerator and denominator of $\operatorname{log}_x(y)$. Because $\langle x | x \rangle_M = -1$ for $x \in \mathbb{H}^d$, Lorentzian orthogonality $\langle x \mid y + c x \rangle_M = 0$ requires $c = +\langle x | y \rangle_M$. At $x = (1, 0)$ and $y = (\cosh 1, \sinh 1)$ on $\mathbb{H}^1$, $y - \langle x | y \rangle_M x$ has time coordinate $2 \cosh 1 \neq 0$ and does not lie in $T_x(\mathbb{H}^1)$.
- **Lean counterexample**: `Papers.arxiv_2308_09250.literalLogFormula_notMem_tangent` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean).
- **Formalization**: Use $y + \langle x | y \rangle_M x$ in `logMap` (`val_logMap_of_ne` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean)).

### 4. Section 2.1 — Basepoint Factor and Norm Normalization in $\operatorname{exp}_x(v)$

- **Source location**: `main.tex`, Section 2.1, lines 186–203.
- **Note**: For $v \neq 0$, the display omits the basepoint $x$ multiplying $\cosh(\sqrt{\langle v | v \rangle_M})$ and divides the second term by $\langle v | v \rangle_M$ rather than $\sqrt{\langle v | v \rangle_M}$. At $x = (1, 0) \in \mathbb{H}^1$ and $v = (0, 2) \in T_x(\mathbb{H}^1)$ ($\langle v | v \rangle_M = 4$), dividing by $\langle v | v \rangle_M = 4$ yields $\cosh(2)(1, 0) + \frac{\sinh(2)}{4}(0, 2)$, whose Minkowski squared norm is $\cosh^2(2) - \frac{1}{4}\sinh^2(2) = 1 + \frac{3}{4}\sinh^2(2) \neq 1$.
- **Lean counterexamples**: `Papers.arxiv_2308_09250.literalExpFormula_notMem_hyperboloid` and `Papers.arxiv_2308_09250.literalExpFormula_spaceTimeTuple_notMem_hyperboloid` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean).
- **Formalization**: Use $\operatorname{exp}_x(v) = \cosh(\|v\|_M) x + \frac{\sinh(\|v\|_M)}{\|v\|_M} v$ (`expMap` and `val_expMap_of_ne` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean)).

### 5. Section 2.2 — Index Range, Readout Parenthesization, and Bias Parameter Count in Definition 2

- **Source location**: `main.tex`, Section 2.2, Definition 2, lines 295–350, and Section 5.3, Step 4 of the proof of Lemma 5.1.
- **Note**: In Definition 2, the prose specifies width indices $n = d_0, \dots, d_{I+2} = d$ with $A^{(i)}$ of size $d_{i+1} \times d_i$, $b^{(i)} \in \mathbb{R}^{d_i}$, and $c^{(i)} \in \mathbb{H}^{d_{i+1}}$ for $i = 1, \dots, I+1$, and parenthesizes the readout affine step as $A^{(I+1)}(\underline{\oplus}_{c^{(I)}} \circ \operatorname{log}_{c^{(I)}}[x^{(I)}] + b^{(I+1)})$. By contrast, the layer recursion $x^{(i)} = \mathcal{L}_{c^{(i-1)}, b^{(i)}, c^{(i)}, A^{(i)}}(x^{(i-1)})$ ($i = 1, \dots, I$) and the width definition $\max_{i=0,\dots,I+1} d_i$ use $I + 2$ layer widths $d_0, \dots, d_{I+1}$ (with $d_0 = n$ and $d_{I+1} = d$), weight matrices $A^{(i)} \in \mathbb{R}^{d_i \times d_{i-1}}$, biases $b^{(i)} \in \mathbb{R}^{d_i}$ added after $A^{(i)}$ (matching Equation (5) and Step 2 of the proof of Lemma 5.1), and $I + 2$ hyperbolic bias points $c^{(0)}, \dots, c^{(I+1)}$ with $c^{(i)} \in \mathbb{H}^{d_i}$. Correspondingly, in Step 4 of the proof of Lemma 5.1, setting $c^{(i)} = \boldsymbol{1}_{d_i}$ for $i = 0, \dots, I + 1$ contributes $I + 2$ (rather than $I + 1$) nonzero hyperbolic bias coordinates to $\operatorname{Par}(f)$.
- **Formalization**: `HNN`, `hnnReadoutLayer`, `HNN.paramCount`, and `HNN.ofReLUMLP_paramCount` in [`Papers/arxiv_2308_09250/HyperbolicSpace.lean`](Papers/arxiv_2308_09250/HyperbolicSpace.lean) use $I + 2$ layer widths $d_0, \dots, d_{I+1}$, the standard affine readout $A^{(I+1)} u + b^{(I+1)}$, and the exact $I + 2$ hyperbolic bias tally.

### 6. Section 4.1 — Universal vs. Bounded-Radius / Existential Quantifier in Theorem 4.1

- **Source location**: `main.tex`, Section 4.1, Theorem 4.1, lines 481–509.
- **Note**: Theorem 4.1 states $\operatorname{dist}(f) \ge \Omega(L^{1/d})$ universally over all combinatorial trees $\mathcal{T}$ on finite subsets $V \subset \mathbb{R}^n$ having $L > 2^d$ leaves. However, for any $L \ge 3$ and $n, d \ge 1$, a caterpillar tree on $2L$ vertices (a spine path of $L$ vertices with one pendant leaf attached to each spine vertex) has $L$ leaves and embeds into $\mathbb{R}^d$ via a depth-2 ReLU MLP with $(1, 3)$ bi-Lipschitz bounds and distortion at most $3$.
- **Lean counterexample**: `Papers.arxiv_2308_09250.caterpillar_counterexample_thm_lowerBound` in [`Papers/arxiv_2308_09250/LowerBound.lean`](Papers/arxiv_2308_09250/LowerBound.lean).
- **Formalization**: Formalized both the universal volume-packing lower bound $\operatorname{dist}(f) \ge (L^{1/d} - 1) / R$ for combinatorial trees whose leaves lie within tree distance $R \ge 1$ of a base vertex (`Papers.arxiv_2308_09250.mlp_distortion_lower_bound_of_radius`) and the existential lower bound $\operatorname{dist}(f) \ge \frac{1}{2} L^{1/d}$ witnessed by the combinatorial star tree $K_{1,L}$ (`Papers.arxiv_2308_09250.exists_tree_mlp_distortion_lower_bound`, matching Proposition 5.1 of Gupta, 2000) in [`Papers/arxiv_2308_09250/LowerBound.lean`](Papers/arxiv_2308_09250/LowerBound.lean).

### 7. Section 4.2 — Distortion Bound and Curvature Parameter Choice in Corollary 4.3

- **Source location**: `main.tex`, Section 4.2, Corollary 4.3, lines 540–548, and Section 5.2, lines 767–769.
- **Note**: Corollary 4.3 concludes $\operatorname{dist}(f) \le 1 / L^r$ for $d \ge 2$, $L > 2^d$, and $r > 0$, and its proof sets $\lambda = L^{-r/2}$ in Theorem 4.2. Since $L > 2^d \ge 4$ and $r > 0$, $L^{-r/2} < 1$ violates the hypothesis $\lambda > 1$ of Theorem 4.2, and every map $f$ on a latent tree with at least two vertices satisfies $\operatorname{dist}(f) = \beta / \alpha \ge 1 > 1 / L^r$.
- **Lean counterexamples**: `Papers.arxiv_2308_09250.not_distortion_le_inv_pow_of_two_le_card` in [`Papers/arxiv_2308_09250/LowerBound.lean`](Papers/arxiv_2308_09250/LowerBound.lean) and `Papers.arxiv_2308_09250.cor_lowerBound_comparable_literal_false` in [`Papers/arxiv_2308_09250/MainResults.lean`](Papers/arxiv_2308_09250/MainResults.lean).
- **Formalization**: Choosing $\lambda = \sqrt{1 + 1 / L^r} > 1$ in Theorem 4.2 yields $\operatorname{dist}(f) \le 1 + 1 / L^r$ (equivalently, excess distortion $\operatorname{dist}(f) - 1 \le 1 / L^r$); proved in `Papers.arxiv_2308_09250.cor_lowerBound_comparable` in [`Papers/arxiv_2308_09250/MainResults.lean`](Papers/arxiv_2308_09250/MainResults.lean).

### 8. Section 4.2 & Section 5.2 — Complexity-Table Width at $N = 1$ and $\log n$ Denominator at $n = 1$

- **Source location**: `main.tex`, Section 4.2, Table 1, lines 551–623, and Section 5.2, Lemma 5.1, lines 717–727 and 852–866.
- **Note**: Table 1 records the HNN width upper bound as $n(N - 1) + \max\{d, 12\}$ for all $N, n, d \in \mathbb{N}_+$ in Lemma 5.1. By Definition 2 (`main.tex` line 349), the width of an HNN $f : \mathbb{R}^n \to \mathbb{H}^d$ is $\max_{i=0,\dots,I+1} d_i \ge d_0 = n$. At $N = 1$ and $n > \max\{d, 12\}$ (e.g. $n = 13, d = 1$), the table formula evaluates to $12 < 13 \le \operatorname{width}(f)$. Second, Table 1 and Lemma 5.1 write the depth and parameter bounds in asymptotic $\mathcal{O}(\cdots)$ form without an explicit multiplicative constant, whereas every HNN has $I \ge 1$ hidden layers (hence depth $I + 1 \ge 2$ and $I + 2 \ge 3$ nonzero hyperbolic bias coordinates, exceeding the unscaled $N = 1$ values $1$ and $d + 1$). Third, Table 1 (`main.tex` lines 567, 590, 610) and Lemma 5.1 (`main.tex` lines 852, 866) write the multiplier $1 + \frac{\log(2)}{\log(n)} \big(C_n + \frac{\log(N^2 \operatorname{aspect}(V, \|\cdot\|_2))}{\log(2)}\big)_+$, whose denominator $\log(n) = \log(1) = 0$ vanishes at $n = 1$ (permitted by $n \in \mathbb{N}_+$ in Theorem 4.2, Corollary 4.3, and Lemma 5.1).
- **Lean counterexamples**: `Papers.arxiv_2308_09250.not_exists_hnn_width_le_table_at_one` and `Papers.arxiv_2308_09250.table_log_denom_zero_at_one` in [`Papers/arxiv_2308_09250/Memorization.lean`](Papers/arxiv_2308_09250/Memorization.lean).
- **Formalization**: In [`Papers/arxiv_2308_09250/Memorization.lean`](Papers/arxiv_2308_09250/Memorization.lean), `tableDepthFactor` guards `2 ≤ n` and equals `1` when $n \le 1$ (`tableDepthFactor_one`), avoiding division by $\log(1) = 0$ while keeping the ambient-dimension reduction factor unchanged for all $n \ge 2$ (`tableDepthFactor_of_two_le`). In `Papers.arxiv_2308_09250.memorization_interpolation`, the hidden-layer width bound holds for all $N \ge 1$, the full HNN width bound `f.width ≤ tableWidthBound n d N` holds for all $N \ge 2$ (which holds unconditionally in Theorem 4.2 `thm_main` since `2 ≤ T.maxDegree` implies `3 ≤ V.card`), and the depth and trainable-parameter bounds hold for all $N, n, d \ge 1$ with explicit constant $2$.

### 9. Section 5.2 — Strict Inequalities on Diagonal Pairs in Lemma 5.2

- **Source location**: `main.tex`, Section 5.2, Lemma 5.2, lines 744–755.
- **Note**: The displayed bi-Lipschitz bound in Lemma 5.2 states strict inequalities $\frac{1}{\lambda} d_{\mathcal{T}}(u, v) < d_{\kappa}(f^{\star}(u), f^{\star}(v)) < \lambda d_{\mathcal{T}}(u, v)$ for each $u, v \in V$, which fails when $u = v$ because both sides vanish.
- **Lean counterexample**: `Papers.arxiv_2308_09250.not_strict_bilipschitz_on_diag` in [`Papers/arxiv_2308_09250/LowerBound.lean`](Papers/arxiv_2308_09250/LowerBound.lean).
- **Formalization**: `Papers.arxiv_2308_09250.construction_embedding_at_infinity` and `construction_embedding_at_infinity_family` in [`Papers/arxiv_2308_09250/TreeEmbedding.lean`](Papers/arxiv_2308_09250/TreeEmbedding.lean) prove strict inequalities for all distinct vertices `u ≠ v` and non-strict inequalities for all `u, v : V`.

## Source & Attribution

- **Title**: *Capacity Bounds for Hyperbolic Neural Network Representations of Latent Tree Structures*
- **Author(s)**: Anastasis Kratsios, Ruiyang Hong, Haitz Sáez de Ocáriz Borde
- **Copyright**: Copyright © 2023 Anastasis Kratsios, Ruiyang Hong, Haitz Sáez de Ocáriz Borde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.09250 (`arXiv:2308.09250v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmata, theorems, and corollaries in Sections 2–5 of `arXiv:2308.09250v1` (`main.tex`), together with formal counterexamples and adjusted formulations for statement discrepancies documented in `## Formalization Notes`. The synthetic training experiments in Section 4.3 are empirical plots rather than mathematical claims and are outside the formal scope.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external theorem oracles.

## Module Architecture & Source Correspondence

| Module | Source Sections & Results | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers.arxiv_2308_09250.HyperbolicSpace`](Papers/arxiv_2308_09250/HyperbolicSpace.lean) | Section 2.1, Section 2.2 (Definition 2), Section 5.3 Steps 3–4 | Hyperboloid model `Hyperboloid`, tangent space identifications `piTangent` / `iotaTangent`, intrinsic `expMap` / `logMap` / `parallelTransport` (`val_parallelTransport_eq_log`), curvature-rescaled metric `CurvedHyperbolicSpace`, ReLU `HNN`, Euclidean `MLP`, exact lift `HNN.ofReLUMLP`, and Section 2.1 counterexamples |
| [`Papers.arxiv_2308_09250.LatentTree`](Papers/arxiv_2308_09250/LatentTree.lean) | Section 3.1, Section 3.2, Section 5.2, Section 5.3 Step 1 | Weighted tree structure `LatentTree`, shortest-path metric `treeDist`, combinatorial trees `IsCombinatorial`, `vertexDegree` / `maxDegree` / `leafCount`, bi-Lipschitz `distortion`, Euclidean `aspectRatio`, weighted $\mathbb{R}$-tree realization `WeightedTreeRealization`, and `pointValency` |
| [`Papers.arxiv_2308_09250.Memorization`](Papers/arxiv_2308_09250/Memorization.lean) | Section 4.2 (Table 1), Section 5.2 (Lemma 5.1), Section 5.3 | Dimensional constant `tableDimConst`, Table 1 complexity bounds (`tableDepthFactor`, `tableDepthBound`, `tableWidthBound`, `tableParamBound`), `N`-point HNN interpolation `memorization_interpolation`, and counterexamples `not_exists_hnn_width_le_table_at_one` & `table_log_denom_zero_at_one` |
| [`Papers.arxiv_2308_09250.TreeEmbedding`](Papers/arxiv_2308_09250/TreeEmbedding.lean) | Section 5.2 (Lemma 5.2), Section 5.3 | Isometric embedding `embed2ToHyperboloid` (`Hyperboloid 2 → Hyperboloid d`, `d ≥ 2`), rooted tree frame transport `walkFrame` / `treeEmbed2`, and curvature-rescaled embedding family `construction_embedding_at_infinity_family` & `construction_embedding_at_infinity` |
| [`Papers.arxiv_2308_09250.LowerBound`](Papers/arxiv_2308_09250/LowerBound.lean) | Section 4.1 (Theorem 4.1), Section 5.1 | Volume-packing MLP distortion lower bound `mlp_distortion_lower_bound_of_radius`, star-tree existential lower bound `exists_tree_mlp_distortion_lower_bound`, and counterexamples `caterpillar_counterexample_thm_lowerBound`, `not_distortion_le_inv_pow_of_two_le_card`, `not_strict_bilipschitz_on_diag` |
| [`Papers.arxiv_2308_09250.MainResults`](Papers/arxiv_2308_09250/MainResults.lean) | Section 4.2 (Theorem 4.2, Corollary 4.3), Section 5.2 | Main HNN representation theorem `thm_main`, `λ`-independent complexity theorem `thm_main_uniform`, repaired leaf-count corollary `cor_lowerBound_comparable`, literal disproof `cor_lowerBound_comparable_literal_false`, and concrete witness `exists_tree_hnn_main_witness` |
