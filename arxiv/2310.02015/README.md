# On Fundamental Proof Structures in First-Order Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Baptiste Goujaud, Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order Optimization* (`arXiv:2310.02015`).

## Formalization Notes

### 1. Missing Exponent in the Complete NAG Lyapunov Potential (`arXiv:2310.02015`, Section 6)

- **Compiled location**: `arxiv_version.tex` (`arXiv:2310.02015`), Section 6, unnumbered display on lines 710–714:
  $$V_t = \lambda_t^2 (f_t - f_\star) + \frac{L}{2} \|\lambda_t (x_t - x_\star) + (1 - \lambda_t)(x_{t-1} - x_\star)\|^2 + \frac{1}{2L} \sum_{s=1}^{t-1} \left[\lambda_{s+1}^2 \|\nabla f(x_{s+1})\|^2 + \lambda_{s+1} \|\nabla f(y_s)\| + \lambda_s^2 \|\nabla f(y_s) - \nabla f(x_s)\|^2\right].$$
- **Note**: The middle summand inside the cumulative penalty is printed as $\lambda_{s+1} \|\nabla f(y_s)\|$ (linear in the gradient norm) instead of $\lambda_{s+1} \|\nabla f(y_s)\|^2$ (squared gradient norm). With the unsquared norm, $V_t$ fails to be homogeneous under rescaling $f \mapsto c f$ and is not monotonically non-increasing along NAG trajectories on $L$-smooth convex functions.
- **Counterexample**: Formalized in `Papers.arxiv_2310_02015.counterexample_paperUnsquaredCompleteLyapunov_not_antitone` (`Papers/arxiv_2310_02015/Lyapunov/Witnesses.lean`). On the $1$-smooth convex quadratic $f(u) = \frac{1}{4} u^2$ on $\mathbb{R}$ ($L = 1$, minimizer $x_\star = 0$, initial iterate $x_0 = 1$), the literal unsquared expression `paperUnsquaredCompleteLyapunov` strictly increases from $t = 1$ to $t = 2$.
- **Formalized statement**: Squaring the middle gradient norm gives `Papers.arxiv_2310_02015.completeLyapunov` (`Papers/arxiv_2310_02015/Lyapunov/Weights.lean`), for which global monotonicity (`completeLyapunov_antitone`) and the $O(1 / T^3)$ minimum squared-gradient-norm bound (`nag_min_grad_norm_sq_rate`, `nag_inf_grad_norm_sq_rate`) are proved in `Papers/arxiv_2310_02015/Lyapunov/Rates.lean`.

## Source & Attribution

- **Title**: *On Fundamental Proof Structures in First-Order Optimization*
- **Author(s)**: Baptiste Goujaud, Aymeric Dieuleveut, Adrien Taylor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.02015 (`arXiv:2310.02015v1`); arXiv math.OC (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`QuadraticPoly/Basic.lean`](Papers/arxiv_2310_02015/QuadraticPoly/Basic.lean) & [`QuadraticPoly/Spectral.lean`](Papers/arxiv_2310_02015/QuadraticPoly/Spectral.lean) (Section 2.1): explicit convex quadratic objectives `quadObj`, gradients `quadGrad`, first-order span condition `InFirstOrderSpan`, polynomial representation `HasStepwiseDegBound`, worst-case spectral-norm reduction on $\mu I \preceq H \preceq L I$, and tight $\mathbb{R}^2$ witnesses.
- [`Interpolation.lean`](Papers/arxiv_2310_02015/Interpolation.lean) (Sections 1 & 2.2): black-box first-order oracle trajectories, trajectory oracle equivalence $\sim_{(\mathcal{P})}$ and quotient reduction, equivalence of $L$-smooth $\mu$-strongly convex functions $\mathcal{F}_{\mu, L}$ with the quadratic upper/lower inequalities, and both necessity and constructive Moreau-envelope sufficiency of the $\mathcal{F}_{\mu, L}$ interpolation conditions.
- [`PEP/Lifting.lean`](Papers/arxiv_2310_02015/PEP/Lifting.lean), [`PEP/SlaterDuality.lean`](Papers/arxiv_2310_02015/PEP/SlaterDuality.lean), & [`PEP/ProofStructure.lean`](Papers/arxiv_2310_02015/PEP/ProofStructure.lean) (Sections 2.2, 3, 4.1, 4.2): SDP Gram lifting, primal and dual Performance Estimation Problems, generic proof certificates, weak duality, strong duality under Slater's condition, algorithm constraint grouping, extension to broader function classes, and online backtracking surrogates.
- [`HeavyBallQG.lean`](Papers/arxiv_2310_02015/HeavyBallQG.lean) (Section 4.2): worst-case optimal Heavy-Ball method on convex $L$-quadratically upper bounded ($L\text{-}\mathrm{QG}^+$) functions, strict inclusion of $\mathcal{F}_{0, L}$, and $O(1 / (T + 1))$ Lyapunov convergence rate.
- [`ExactLineSearchGD/Setup.lean`](Papers/arxiv_2310_02015/ExactLineSearchGD/Setup.lean) & [`ExactLineSearchGD/Convergence.lean`](Papers/arxiv_2310_02015/ExactLineSearchGD/Convergence.lean) (Section 5): gradient descent with exact line-search, first-order orthogonality conditions, exact $\mathbb{R}^3$ and $\mathbb{S}^5$ PEP formulation, dual multipliers, rank-2 positive semidefinite residual factorization, boxed decomposition, $((L - \mu) / (L + \mu))^2$ linear convergence rate (including the $\mu = L$ boundary case), extension to fixed step-size $2 / (L + \mu)$ gradient descent, and a tight $\mathbb{R}^2$ witness.
- [`Lyapunov/Weights.lean`](Papers/arxiv_2310_02015/Lyapunov/Weights.lean), [`Lyapunov/Rates.lean`](Papers/arxiv_2310_02015/Lyapunov/Rates.lean), & [`Lyapunov/Witnesses.lean`](Papers/arxiv_2310_02015/Lyapunov/Witnesses.lean) (Section 6): Nesterov Accelerated Gradient, naive and complete PEP Lyapunov potentials, $O(1 / T^2)$ function-value and $O(1 / T^3)$ minimum squared-gradient-norm convergence rates, an $\mathbb{R}^2$ witness, and the Section 6 formula counterexample documented in `## Formalization Notes`.
