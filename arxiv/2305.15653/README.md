# Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems (`arXiv:2305.15653v1`)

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
- One sign slip in the dual objective of Example 2.2(iii) (`ccspp_subgradient.tex`, lines 577–585) is documented with a compiling counterexample and an amended theorem in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2305_15653.lean`](Papers/arxiv_2305_15653/): Root umbrella importing all paper modules.
- [`Papers/arxiv_2305_15653/Preliminaries.lean`](Papers/arxiv_2305_15653/Preliminaries.lean): Hilbert direct sum inner product (1.1) and norm (1.2), minimax equality at saddle points (1.3)–(1.4), Fact 2.1, Example 2.1, Example 2.2(i), and Example 2.2(ii).
- [`Papers/arxiv_2305_15653/LassoExample.lean`](Papers/arxiv_2305_15653/LassoExample.lean): Example 2.2(iii) (split $\ell_1$-regularized least-squares Lagrangian duality, counterexample to the literal dual objective sign slip, and repaired strong duality / saddle-point / minimax theorems) and Example 3.1 (coordinatewise sign subgradient oracle and explicit alternating subgradient step).
- [`Papers/arxiv_2305_15653/AlternatingSubgradient.lean`](Papers/arxiv_2305_15653/AlternatingSubgradient.lean): Section 3 alternating subgradient scheme (3.1), weighted ergodic averages, Lemma 3.1, Lemma 3.2, and Theorem 3.1.
- [`Papers/arxiv_2305_15653/IterateConvergence.lean`](Papers/arxiv_2305_15653/IterateConvergence.lean): Lemma 3.3, Lemma 3.4, Lemma 3.5, Theorem 3.2, and a joint non-vacuity witness on a non-degenerate saddle-point trajectory.
- [`Papers/arxiv_2305_15653/Applications.lean`](Papers/arxiv_2305_15653/Applications.lean): Section 4 descending-prefix step-size schedule (`ccspp_subgradient.tex`, lines 1198–1215), Section 4.4 matrix game saddle-point problem and exact `2 × 2` saddle point, and Section 4.5 robust Markowitz portfolio construction uncertainty sets and convexity-concavity.
