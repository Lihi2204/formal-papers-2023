# ReSDF: Redistancing Implicit Surfaces using Neural Networks (`arXiv:2305.08174v1`)

## Formalization Notes

All citations refer to the compiled LaTeX source of `arXiv:2305.08174v1` (`main.tex` and `appendix.tex`). Compiling Euclidean counterexamples for items 1–4 are verified in `Papers/arxiv_2305_08174/Counterexamples.lean`.

1. **Proposition 2 (`prop:HJB`, `main.tex:352-357`) requires domain convexity (or ray containment in $\Omega$).**
   The compiled statement asserts that for any domain $\Omega \subset \mathbb{R}^n$, compact hypersurface $\Gamma \subset \Omega$, and differentiability point $x \in \Omega$ of $u$, the gradient $\nabla u$ is constant along $s(t) = x - t\,\mathrm{sgn}(u(x))\nabla u(x)$ for all $t \in [0, |u(x)|)$. For a non-convex open connected domain $\Omega$, the segment from $x$ to its closest point $x_\Gamma \in \Gamma$ can leave $\Omega$, so $s(t)$ need not lie in $\Omega$ (and $u$ need not be differentiable along $s(t)$ on $\Omega$).
   - *Counterexample*: `counterexample_prop_hjb_nonconvex` takes the open punctured disk $\Omega = B(0, 3) \setminus \overline{B((3/2, 0), 1/4)} \subset \mathbb{R}^2$ with $\Gamma = S^1(0, 2) \subset \Omega$ and $\phi(y) = \|y\| - 2$; at $x = (1, 0) \in \Omega$, $u$ is differentiable with $|u(x)| = 1$, yet $s(1/2) = (3/2, 0) \notin \Omega$.
   - *Amended theorems*: `differentiableAt_and_gradient_signedDistance_normalRaySigned` assumes only that the ray segment $\{s(r) \mid r \in [0, t]\}$ stays in $\Omega$, and `proposition_hjb` establishes full ray containment and gradient constancy when $\Omega$ is convex.

2. **The singularity-regularizing step $\mathcal{L}_{\mathrm{RS}}$ (`main.tex:303, 349, 358`) requires $0 \le \eta < 1$.**
   Equations `eq:total` (`main.tex:303`) and `eq:loss3` (`main.tex:349`) state only $\eta > 0$ (choosing $\eta = 0.99$ in practice at `main.tex:358`). For $\eta \ge 1$, the point $x - \eta u(x)\nabla u(x)$ crosses the interface $\Gamma$ (or leaves $\Omega$) and can cross the medial axis of $\Gamma$, reversing $\nabla u$.
   - *Counterexample*: `counterexample_eta_gt_one` takes $\Omega = B(0, 3) \subset \mathbb{R}^2$, $\Gamma = S^1(0, 1)$, $\eta = 5/2 > 0$, and $x = (2, 0) \in \Omega$, giving $x - \eta u(x)\nabla u(x) = (-1/2, 0)$ where $\nabla u(-1/2, 0) = (-1, 0) \ne (1, 0) = \nabla u(x)$.
   - *Amended theorem*: `gradient_signedDistance_eta_step` and `gradient_signedDistance_eta_eq` prove $\nabla u(x - \eta u(x)\nabla u(x)) = \nabla u(x)$ under $0 \le \eta < 1$ on convex open $\Omega$.

3. **Theorem 1 (`appen:analysis`, `appendix.tex:3-5`) determines only $|u^*(x)| = d(x, \Gamma)$ without the sign condition `eq:sign_cond` (`main.tex:212`).**
   The total loss $\mathcal{L}(u, V)$ in `eq:total` (`main.tex:298-302`) is invariant under the simultaneous negation $(u, V) \mapsto (-u, -V)$ (`totalLoss_neg_pair`), and the proof in `appendix.tex:6-46` concludes only $|u^*(x)| = d(x, \Gamma)$ (`appendix.tex:43`). Without $\mathrm{sgn}(u^*(x)) = \mathrm{sgn}(\phi(x))$ (`eq:sign_cond`), $-u$ is equally a zero-loss global minimizer.
   - *Counterexample*: `counterexample_theorem_one_sign_flip` shows that on $\Omega = B(0, 2) \subset \mathbb{R}^2$ with $\Gamma = S^1(0, 1)$, $(-u, -\nabla u)$ satisfies `totalLoss volume Ω φ (1 / 2) (-u) (-gradient u) = 0` while $(-u)(x) \ne u(x)$ everywhere on $\Omega \setminus \Gamma$.
   - *Amended theorem*: `theorem_one_totalLoss_minimizer` proves $|u^*(x)| = |\mathrm{signedDistance}\,\phi\,\Gamma\,x|$ a.e., and `theorem_one_totalLoss_minimizer_signed` recovers $u^*(x) = \mathrm{signedDistance}\,\phi\,\Gamma\,x$ a.e. under $\mathrm{sgn}(u^*(x)) = \mathrm{sgn}(\phi(x))$ a.e.

4. **Theorem 1 (`appen:analysis`, `appendix.tex:3-5`) requires `1`-Lipschitz/differentiability regularity of $u^*$ (and domain convexity or ray containment).**
   The compiled statement places no regularity assumption on $u^*$ and assumes in `appendix.tex:15` that $u^*$ is differentiable everywhere along rays with $\|\nabla u^*\| \le 1$, whereas $\mathcal{L}_{\mathrm{GM}} = 0$ enforces $\nabla u^* = V^*$ only a.e. in the weak/classical sense. Without Lipschitz or Sobolev regularity, a piecewise affine function with a jump discontinuity can match $V^*$ a.e. and satisfy the shortest-path and $\mathcal{L}_{\mathrm{RS}}$ constraints while failing $|u^*(x)| = d(x, \Gamma)$ on a set of positive measure.
   - *Counterexample*: `counterexample_theorem_one_discontinuous` constructs on $\Omega = (-2, 2) \subset \mathbb{R}$ with $\phi(x) = x^2 - 1$, $\Gamma = \{-1, 1\}$, and $\eta = 1/2$ a piecewise affine pair $(\tilde{u}, \tilde{V})$ with a jump at $x = 1/2$ such that $\tilde{u}|_\Gamma = 0$, $\|\tilde{V}\| = 1$ everywhere, and `totalLoss volume Ω φ (1 / 2) u_tilde V_tilde = 0`, yet $|\tilde{u}(x)| = x + 1 \ne 1 - x = d(x, \Gamma)$ for every $x \in (0, 1/2)$.
   - *Amended theorems*: `theorem_one_abs_ae_eq_infDist` and `theorem_one_totalLoss_minimizer_of_ray_deriv` verify Theorem 1 under `LipschitzOnWith 1 u Ω` (respectively segment differentiability with $\|\nabla u\| \le 1$) and $u|_\Gamma = 0$.

## Source & Attribution

- **Title**: *ReSDF: Redistancing Implicit Surfaces using Neural Networks*
- **Author(s)**: Yesom Park, Chang hoon Song, Jooyoung Hahn, Myungjoo Kang
- **Copyright**: Copyright © 2023 Yesom Park, Chang hoon Song, Jooyoung Hahn, Myungjoo Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.08174 (`arXiv:2305.08174v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, geometric propositions, variational optimality theorem, and numerical/analytical formulations in *ReSDF: Redistancing Implicit Surfaces using Neural Networks* (`arXiv:2305.08174v1`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical PDE training runs, GPU optimization trajectories, finite-difference/FMM mesh experiments, and visual contour plots in Section 4 are outside the scope of formal proof; the formalization verifies the mathematical properties of the normalization scheme, the $ABS_\infty$ smoothing, weight-clipped LeakyReLU network Lipschitz bounds, and exact analytical SDF benchmarks (2D circle and 3D sphere). Several omitted domain-geometry, step-size, sign, and regularity hypotheses in Proposition 2, the $\mathcal{L}_{\mathrm{RS}}$ invariance step, and Theorem 1 are explicitly documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2305_08174.lean`: public umbrella exporting all five formalization modules.
- `Papers/arxiv_2305_08174/Defs.lean`: implicit regions $\Omega^+, \Omega^-, \Gamma$, signed distance function `signedDistance`, local and convex `1`-Lipschitz bounds, smoothed sign function `smoothedSign`, shared-backbone augmented MLP (`augmentedSpec`, `augmentedSDF`, `augmentedGrad`) on `TauCeti.Neuromanifold.MLPSpec`, parameter-count comparison, and continuous/discrete ReSDF, variational HQS, and eikonal loss functionals.
- `Papers/arxiv_2305_08174/SignedDistanceGeometry.lean`: differentiability characterization of `Metric.infDist` via the unique-nearest-point locus `Metric.unpSet`, closest-point projection `proposition_sdf` (`prop:SDF`, `eq:condition1`), interface pullback equivalence `back_to_interface_iff` (`eq:back_to_interface`), and constant gradient along signed normal rays `proposition_hjb` (`prop:HJB`, `eq:condition2`, `appen:prop2`) plus the $\eta$-step invariance theorem `gradient_signedDistance_eta_step`.
- `Papers/arxiv_2305_08174/LossOptimality.lean`: global zero-loss optimality `totalLoss_signedDistance_eq_zero`, directional ray evaluation bounds (`eq:lem`), almost-everywhere recovery of the SDF (`theorem_one_totalLoss_minimizer`, `theorem_one_totalLoss_minimizer_signed`, `theorem_one_totalLoss_minimizer_of_ray_deriv`, `appen:analysis`), and everywhere recovery under open-positivity and continuity (`theorem_one_eqOn_signedDistance_of_lipschitzOnWith`).
- `Papers/arxiv_2305_08174/NumericalConsiderations.lean`: geometric-mean level-set normalization `normalizedLevelSet`, smooth absolute value `absSmooth` ($ABS_\infty$), `1`-Lipschitz LeakyReLU and weight-clipped MLP bounds, exact analytical circle/sphere benchmarks (`eq:cone`, `eq:circ_phi_exp`, `eq:circ_phi_oscill`, `eq:3d_sphere`), and intended-domain non-vacuity checks.
- `Papers/arxiv_2305_08174/Counterexamples.lean`: compiling Euclidean counterexamples supporting `## Formalization Notes`.

## Verification

Verified under standard Lean axioms using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2305_08174'`
- `lake exe axioms --module 'Papers.arxiv_2305_08174'`
