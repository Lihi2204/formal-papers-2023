# Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems (`arXiv:2305.15653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all theoretical definitions, examples, lemmas, and convergence theorems in Hui Ouyang, *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems* (`ccspp_subgradient.tex`, `arXiv:2305.15653v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Hui Ouyang, *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems* (`ccspp_subgradient.tex`, `arXiv:2305.15653v1`).

### 1. Sign slip in the dual objective of Example 2.2(iii)

- **Compiled location**: Section 2, Example 2.2(iii), problem `(D₃)` (`ccspp_subgradient.tex`, lines 577–585).
- **Note**: In lines 554–574, the text expands the Lagrangian partial infimum
  $$\inf_{x \in \mathbf{R}^n,\, u \in \mathbf{R}^m} L(x, u, y) = -b^\top y + \inf_{x \in \mathbf{R}^n}\big((A^\top y)^\top x + \gamma \|x\|_1\big) + \inf_{u \in \mathbf{R}^m}\big(-y^\top u + \tfrac{1}{2}\|u\|_2^2\big)$$
  and correctly evaluates the two inner infima on $\|A^\top y\|_\infty \le \gamma$ as $0$ and $-\frac{1}{2}\|y\|_2^2$, respectively (lines 563 and 573). Combining them yields $-b^\top y - \frac{1}{2}\|y\|_2^2$, whereas lines 577–578 and the dual problem `(D₃)` in line 583 write $-b^\top y + \frac{1}{2}\|y\|_2^2$.
- **Counterexample**: Take $m = n = 1$, $A = (1)$, $b = (0)$, $\gamma = 1 > 0$, $(x^*, u^*) = (0, 0)$, and $y^* = (1)$. Then $(x^*, u^*)$ is primal optimal for `(P₃)` (objective $0$) and $y^*$ maximizes $-b^\top y + \frac{1}{2}\|y\|_2^2$ subject to $|A^\top y| \le 1$ (literal dual objective $\frac{1}{2}$). However, $\inf_{x, u} L(x, u, y^*) = -\frac{1}{2} \ne \frac{1}{2}$, and $((x^*, u^*), y^*)$ is not a saddle point of $L$ because $L((0, y^*), y^*) = -\frac{1}{2} < 0 = L((0, 0), y^*)$. Formalized in [`Papers.arxiv_2305_15653.exists_lassoLiteralDual_not_saddlePoint`](Papers/arxiv_2305_15653/LassoExample.lean).
- **Formalization**: Replacing $+ \frac{1}{2}\|y\|_2^2$ with $- \frac{1}{2}\|y\|_2^2$ (`IsLassoDualOptimal` in [`Papers/arxiv_2305_15653/LassoExample.lean`](Papers/arxiv_2305_15653/LassoExample.lean)) matches lines 554–574 and restores the partial infimum identity (`iInf_lassoSplitLagrangian`), strong duality (`lassoSplit_strong_duality`), saddle-point optimality (`isSaddlePointOn_lassoSplitLagrangian`), and minimax equality (`minimax_lassoSplitLagrangian`).

### 2. Incomplete specification of the descending-prefix step-size schedule in Section 4

- **Compiled location**: Section 4 (`ccspp_subgradient.tex`, lines 1198–1215).
- **Note**: Lines 1198 and 1206 define $t_k = \frac{1}{K+1-k}$ only for $k \in \{1, \ldots, K\}$, while lines 1207–1209 assert infinite-series properties over $k \in \mathbf{N}$ ($t_0 > 0$, $(\forall i \in \mathbf{N} \setminus \{0\})\, t_i \ge 0$, $\sum_{j=0}^\infty t_j = \infty$, and $\sum_{j=0}^\infty t_j^2 < \infty$).
- **Formalization**: `descendingPrefixStepSize` in [`Papers/arxiv_2305_15653/Applications.lean`](Papers/arxiv_2305_15653/Applications.lean) agrees with $\frac{1}{K+1-k}$ on $1 \le k \le K$ (`descendingPrefixStepSize_eq_of_mem_Icc`) and extends the finite prefix canonically to $\mathbb{N}$ via $t_0 = \frac{1}{K+1}$ and $t_k = \frac{1}{k}$ for $k > K$ (`descendingPrefixStepSize_eq_of_gt`), establishing strict positivity (`descendingPrefixStepSize_pos`), divergence of $\sum_{j=0}^\infty t_j$ (`tendsto_asmStepSum_descendingPrefixStepSize`), and square-summability (`summable_sq_descendingPrefixStepSize`).

### 3. Dimension-swap typo in the matrix-game domain of Subsection 4.4

- **Compiled location**: Section 4, Subsection 4.4 (`ccspp_subgradient.tex`, lines 1459–1469).
- **Note**: Lines 1459–1468 take $C \in \mathbf{R}^{m \times n}$, $X \subseteq \mathbf{R}^n$, and $Y \subseteq \mathbf{R}^m$, and define $f : \mathbf{R}^n \times \mathbf{R}^m \to \mathbf{R}$ by $f(x, y) = x^\top C y$. Whenever $m \ne n$, $x^\top C y$ is dimensionally ill-typed because $C : \mathbf{R}^n \to \mathbf{R}^m$ maps $y \in \mathbf{R}^n$ to $C y \in \mathbf{R}^m$, requiring $x \in \mathbf{R}^m$ and $y \in \mathbf{R}^n$.
- **Formalization**: `matrixGameKernel` in [`Papers/arxiv_2305_15653/Applications.lean`](Papers/arxiv_2305_15653/Applications.lean) repairs the domain types to $x \in \mathbb{R}^m$ and $y \in \mathbb{R}^n$ (`X ⊆ ℝ^m`, `Y ⊆ ℝ^n`) so $x^\top C y$ is well-typed, preserving $C \in \mathbb{R}^{m \times n}$, the formula $f(x, y) = x^\top C y$, and the $2 \times 2$ experiment on lines 1472–1485 (`isSaddlePointOn_twoByTwoGame`, `minimax_twoByTwoGame`).

## Source & Attribution

- **Title**: *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems*
- **Author(s)**: Hui Ouyang
- **Copyright**: Copyright © 2023 Hui Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15653 (`arXiv:2305.15653v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Every numbered fact, example, lemma, and theorem in Sections 1–4 of `arXiv:2305.15653v1` is formalized inside `namespace Papers.arxiv_2305_15653`. Empirical plots and Python/CVXPY numerical experiment outputs in Section 4 are outside theorem scope, while all analytical setups, step-size schedules, saddle-point verifications, and convexity-concavity properties in Section 4 are formalized.
- Three minor source discrepancies—the dual objective sign slip in Example 2.2(iii) (`ccspp_subgradient.tex`, lines 577–585, with a compiling counterexample and repaired strong-duality theorems), the finite-prefix step-size omission in Section 4 (`ccspp_subgradient.tex`, lines 1198–1215), and the domain dimension-swap typo in Subsection 4.4 (`ccspp_subgradient.tex`, lines 1459–1469)—are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2305_15653/Preliminaries.lean`](Papers/arxiv_2305_15653/Preliminaries.lean): Hilbert direct sum inner product (1.1) and norm (1.2), minimax equality at saddle points (1.3)–(1.4), Fact 2.1, Example 2.1, Example 2.2(i), and Example 2.2(ii).
- [`Papers/arxiv_2305_15653/LassoExample.lean`](Papers/arxiv_2305_15653/LassoExample.lean): Example 2.2(iii) (split $\ell_1$-regularized least-squares Lagrangian duality, counterexample to the literal dual objective sign slip, and repaired strong duality / saddle-point / minimax theorems) and Example 3.1 (coordinatewise sign subgradient oracle and explicit alternating subgradient step).
- [`Papers/arxiv_2305_15653/AlternatingSubgradient.lean`](Papers/arxiv_2305_15653/AlternatingSubgradient.lean): Section 3 alternating subgradient scheme (3.1), weighted ergodic averages, Lemma 3.1, Lemma 3.2, and Theorem 3.1.
- [`Papers/arxiv_2305_15653/IterateConvergence.lean`](Papers/arxiv_2305_15653/IterateConvergence.lean): Lemma 3.3, Lemma 3.4, Lemma 3.5, Theorem 3.2, and a joint non-vacuity witness on a non-degenerate saddle-point trajectory.
- [`Papers/arxiv_2305_15653/Applications.lean`](Papers/arxiv_2305_15653/Applications.lean): Section 4 descending-prefix step-size schedule (`ccspp_subgradient.tex`, lines 1198–1215), Section 4.4 matrix game saddle-point problem and exact `2 × 2` saddle point, and Section 4.5 robust Markowitz portfolio construction uncertainty sets and convexity-concavity.
