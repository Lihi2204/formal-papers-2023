# Radial Symmetry and Liouville Theorem for Master Equations (`arXiv:2306.11554`)

Lean 4 formalization of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`).

## Formalization Notes

Source: Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`).

1. **Theorem 1.1, Part 2 (Eq. (1.8), `main.tex:216-219` and `main.tex:466-479`) — Exterior regularity in strong zero propagation**:
   Theorem 1.1 assumes interior regularity $w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\Omega \times \mathbb{R}) \cap \mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ together with lower semicontinuity up to $\partial\Omega$, $w \ge 0$ on $(\Sigma_\lambda \setminus \Omega) \times \mathbb{R}$, and antisymmetry $w(x^\lambda, t) = -w(x, t)$. In the proof of Eq. (1.8) (`main.tex:468-476`), vanishing of the nonnegative kernel integral on $\Sigma_\lambda \times (-\infty, t_0)$ yields $w(y, \tau) = 0$ almost everywhere on $\mathbb{R}^n \times (-\infty, t_0]$, which implies pointwise vanishing on $(\Omega \cup \Omega^\lambda) \times (-\infty, t_0]$ by local parabolic Hölder continuity on $\Omega \times \mathbb{R}$, and on all of $\mathbb{R}^n \times (-\infty, t_0]$ whenever $w$ is continuous on $\Sigma_\lambda \times \mathbb{R}$ (as holds in every moving-plane step in Section 4). Without continuity of $w$ outside $\overline{\Omega}$, modifying $w \equiv 0$ on a Lebesgue-null antisymmetric pair of exterior points in $(\Sigma_\lambda \setminus \overline{\Omega}) \times (-\infty, t_0]$ preserves all hypotheses of Theorem 1.1 while violating pointwise vanishing outside $\Omega \cup \Omega^\lambda$:
   - Formal counterexample and witness: `Papers.arxiv_2306_11554.narrowRegionPrinciple_not_pointwise_zero_everywhere` and `Papers.arxiv_2306_11554.narrowRegionPrinciple_eq_zero_counterexample` (`Papers/arxiv_2306_11554/MaximumPrinciples.lean`).
   - Amended statement: `Papers.arxiv_2306_11554.narrowRegionPrinciple_eq_zero_of_zero` (`Papers/arxiv_2306_11554/MaximumPrinciples.lean`), establishing almost-everywhere vanishing on $\mathbb{R}^n \times (-\infty, t_0]$, pointwise vanishing on $(\Omega \cup \Omega^{\nu,\lambda}) \times (-\infty, t_0]$, and global pointwise vanishing on $\mathbb{R}^n \times (-\infty, t_0]$ under continuity on $\Sigma_{\nu,\lambda} \times \mathbb{R}$.

2. **Section 4.1 (`main.tex:703-715`) — Exclusion of $\partial B_1(0)$ in the moving-plane limit and boundary continuity for Theorem 1.2 (`main.tex:224-235`)**:
   In Step 2 of the proof of Theorem 1.2 (`main.tex:703-715`), passing to a subsequence $\bar{x}^k \to x^0$ from $\bar{x}^k \in \Omega_{\lambda_k} \subset B_1(0)$ yields $x^0 \in \overline{\Omega_{\lambda_0}}$; evaluating the interior limit equation Eq. (4.9) (`main.tex:700`, valid on $\Omega_{\lambda_0} \times \mathbb{R}$) at $(x^0, 0)$ requires excluding both $x^0 \in T_{\lambda_0}$ and $x^0 \in \partial B_1(0)$, whereas Theorem 1.2 assumes $u \in C^{2s+\epsilon, s+\epsilon}_{x,t}(B_1(0) \times \mathbb{R})$ with $u \equiv 0$ on $B_1(0)^c \times \mathbb{R}$ without prescribing boundary continuity across $\partial B_1(0) \times \mathbb{R}$ a priori. In `Papers/arxiv_2306_11554/BallBoundaryLimit.lean`, `Papers.arxiv_2306_11554.not_pos_on_sphere_of_ball_eq` supplies a quantitative blowup-barrier contradiction showing that any nonnegative bounded parabolic-Hölder solution vanishing outside $B_1(0)$ has continuous boundary trace $0$ on $\partial B_1(0) \times \mathbb{R}$. Combined with `u(\bar{x}^k, \bar{t}_k) \ge C_1 > 0` (Eq. (4.8), `main.tex:680`), this rules out $x^0 \in \partial B_1(0)$ in `moving_plane_ball` and yields global continuity `Papers.arxiv_2306_11554.continuous_of_isParabolicHolder_ball_pde` (`Papers/arxiv_2306_11554/BallUniformContinuity.lean`), so Theorem 1.2 (`Papers.arxiv_2306_11554.radialSymmetry_ball`) holds unconditionally as stated in `main.tex:224-235` under standard Lean axioms.

## Source & Attribution

- **Title**: *Radial symmetry and Liouville theorem for master equations*
- **Author(s)**: Lingwei Ma, Yahong Guo, Zhenqiu Zhang
- **Copyright**: Copyright © 2023 Lingwei Ma, Yahong Guo, Zhenqiu Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11554 (`arXiv:2306.11554`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary cutoff estimates, maximum principles, and main theorems of `arXiv:2306.11554` inside `namespace Papers.arxiv_2306_11554`. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

| Source item (`main.tex`) | Lean declaration |
|:--- |:--- |
| Section 1 (Eq. (1.3)), Section 2, Section 4.2 | `fractionalHeatConst`, `fractionalHeatKernel`, `fractionalHeatOp`, `marchaudLeftDeriv`, `marchaudRightDeriv`, `IsSlowlyIncreasing`, `IsOneSidedSlowlyIncreasing`, `IsParabolicHolder`, `IsParabolicHolderLoc`, `hyperplane`, `leftHalfSpace`, `ballCap`, `reflectAcross`, `reflectedFn`, `antisymmDiff`, `IsRadiallySymmetricOnBall`, `IsStrictlyRadiallyDecreasingOnBall` |
| Lemma 2.1 | `lemma_2_1_marchaud_cutoff_bound` |
| Lemma 2.2 | `lemma_2_2_fractionalHeat_cutoff_bound` |
| Theorem 1.1 | `narrowRegionPrinciple`, `narrowRegionPrinciple_eq_zero_of_zero` (with exterior-pointwise counterexample `narrowRegionPrinciple_eq_zero_counterexample`, `narrowRegionPrinciple_not_pointwise_zero_everywhere`; see `## Formalization Notes`) |
| Theorem 1.2 | `radialSymmetry_ball` |
| Theorem 1.3 | `maxPrincipleUnbounded` |
| Theorem 1.5 | `liouville_wholeSpace` (via `liouville_depends_only_on_time` and `liouville_marchaudLeftDeriv_zero`) |

## Module Map

- `Papers/arxiv_2306_11554.lean`: Root export umbrella importing all modules below.
- `Papers/arxiv_2306_11554/Definitions.lean`: Core definitions for $(\partial_t - \Delta)^s$, $D_{\mathrm{left}}^s$, $D_{\mathrm{right}}^s$, slowly increasing spaces $\mathcal{L}$ and $\mathcal{L}^-_s$, parabolic Hölder spaces $C^{2\alpha,\alpha}_{x,t}$ and $C^{2\alpha,\alpha}_{x,t,\mathrm{loc}}$, hyperplane reflections, and radial symmetry/monotonicity predicates.
- `Papers/arxiv_2306_11554/OperatorProperties.lean`: Scaling, translation, reflection covariance, time-only reduction, and proofs of Lemmas 2.1 and 2.2.
- `Papers/arxiv_2306_11554/KernelBounds.lean`: Gaussian/heat-kernel positivity, radial decrease across reflections, and half-space singular integral bounds.
- `Papers/arxiv_2306_11554/ParabolicHolderBounds.lean`: Continuity and second-order symmetric difference bounds on parabolic cylinders.
- `Papers/arxiv_2306_11554/RegularityIntegrals.lean`: Pointwise integrability and dominated convergence for $(\partial_t - \Delta)^s u$ under parabolic Hölder regularity.
- `Papers/arxiv_2306_11554/SlowIncreaseIntegrals.lean`: Integrability and antisymmetric extremum bounds in $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$.
- `Papers/arxiv_2306_11554/MaximumPrinciples.lean`: Proof of Theorem 1.1 (narrow region principle in bounded domains and strong zero propagation).
- `Papers/arxiv_2306_11554/UnboundedMaxPrinciple.lean`: Proof of Theorem 1.3 (maximum principle for antisymmetric functions in unbounded half-spaces).
- `Papers/arxiv_2306_11554/BallGeometryAndDerivs.lean`: Unit-ball reflection geometry, projection, and higher-order finite-difference derivative bounds.
- `Papers/arxiv_2306_11554/BallExtensions.lean`: Global parabolic Hölder extensions from $B_1(0) \times \mathbb{R}$ to $\mathbb{R}^n \times \mathbb{R}$.
- `Papers/arxiv_2306_11554/BallLimitHelpers.lean`: Equicontinuous subsequence extraction and passage to the limit for $(\partial_t - \Delta)^s$ on $B_1(0)$.
- `Papers/arxiv_2306_11554/BallBoundarySplit.lean`: Boundary kernel splitting and lower bounds near $\partial B_1(0)$.
- `Papers/arxiv_2306_11554/BallBoundaryLimit.lean`: Non-positivity of limiting profiles on $\partial B_1(0)$ in the moving-plane limit argument.
- `Papers/arxiv_2306_11554/RadialSymmetryHelpers.lean`: Step 2 coefficient lower bounds, strong zero slicing, and unit-ball second-difference estimates.
- `Papers/arxiv_2306_11554/BallUniformContinuity.lean`: Uniform continuity and uniform parabolic Hölder estimates on $B_1(0) \times \mathbb{R}$.
- `Papers/arxiv_2306_11554/RadialSymmetry.lean`: Proof of Theorem 1.2 (radial symmetry and strict radial decrease on $B_1(0) \times \mathbb{R}$).
- `Papers/arxiv_2306_11554/MarchaudFourier.lean`: Schwartz-space decay estimates and Fourier multiplier representation for $D_{\mathrm{right}}^s$.
- `Papers/arxiv_2306_11554/LiouvilleTheorem.lean`: Proof of Theorem 1.5 (Liouville theorem on $\mathbb{R}^n \times \mathbb{R}$).
