# Formalization of `arXiv:2303.10996v1`

## Formalization Notes

1. **Local vs. global stability of the interior equilibrium $E_2$ (Section 3.1, line 422 of `elsarticle-template-num_single_column.tex`)**:
   After showing that the Jacobian $J(E_2)$ has negative trace $\tau < 0$ and positive
   determinant $\delta > 0$ (hence eigenvalues with strictly negative real parts) whenever
   $b, c, d, r, s > 0$ and $0 < l < 1$, Section 3.1 concludes that $E_2$ is "a globally stable
   equilibrium point." On $\mathbb{R}^2$ (and on the nonnegative orthant $[0, \infty)^2$), $E_2$ is
   locally exponentially asymptotically stable (`locallyExpStable_E2` and
   `isLocallyAsymptoticallyStable_E2` in `Papers/arxiv_2303_10996/Stability.lean`), rather than
   globally asymptotically stable (`not_isGloballyAsymptoticallyStable_E2` and
   `not_isGloballyAsymptoticallyStable_E2_nonneg` in `Papers/arxiv_2303_10996/Stability.lean`):
   $E_1 = (-d/b, 0)$ is a distinct equilibrium (`isEquilibrium_equilibrium1`), and every
   trajectory starting on the invariant axis $\{z = 0\}$ with $y(0) > -d/b$ (in particular with
   positive initial output $y(0) = 1 > 0$) satisfies
   $y(t) = -d/b + (y(0) + d/b) e^{b t} \to +\infty$ as $t \to \infty$
   (`divergent_trajectory_on_z_eq_zero` and `divergent_trajectory_tendsto_atTop` in
   `Papers/arxiv_2303_10996/Stability.lean`).

## Source & Attribution

- **Title**: *An analysis of $\mathbb{P}$-invariance and dynamical compensation properties from a control perspective*
- **Author(s)**: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu, Torbjörn E. M. Nordling
- **Copyright**: Copyright © 2023 Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu, Torbjörn E. M. Nordling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10996 (`arXiv:2303.10996v1`); DOI: https://doi.org/10.1186/s12859-024-05718-5; BMC Bioinformatics. 25.1 (2024): 95
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical models, equilibrium and stability analysis,
$\mathbb{P}$-invariance and dynamical compensation (DC) proofs, and benchmark parameter
calculations from `arXiv:2303.10996v1`. All results are proved in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Models (`Papers/arxiv_2303_10996/Models.lean`)**: Formalizes Section 2, including the
  three-dimensional hormonal circuit model of Karin et al. (2016) (`KarinCircuit`,
  `IsKarinCircuitSol`), its two-dimensional simplification and rescaling invariance
  $\tilde{z}(t) = s z(t)$ (`simplified_dynamical_compensation_s`,
  `simplified_dynamical_compensation_rescale`), and the two-dimensional adaptive
  proportional-integral (PI) feedback system with control signal
  $u_c(t) = s z(t)(l r(t) - y(t))$ (`AdaptivePI`, `adaptivePIField`, `IsAdaptivePISol`).
- **Stability (`Papers/arxiv_2303_10996/Stability.lean`)**: Formalizes Section 3.1, proving
  complete equilibrium classification into $E_1 = (-d/b, 0)$ and
  $E_2 = (r, (d + br)/(sr(1 - l)))$ (`eq_equilibrium1_or_equilibrium2`,
  `eq_equilibrium1_of_l_eq_one`), exact Fréchet differentiability and Jacobian eigenvalues,
  saddle instability at $E_1$ (`not_isLyapunovStable_E1`), eigenvalue negativity across all
  three discriminant regimes $\tau^2 - 4\delta \lesseqgtr 0$ at $E_2$ when $0 < l < 1$, Hurwitz
  stability of $J(E_2)$, nonlinear local exponential asymptotic stability (`locallyExpStable_E2`,
  `isLocallyAsymptoticallyStable_E2`), and non-global asymptotic stability of $E_2$ on
  $\mathbb{R}^2$ and $[0, \infty)^2$ (`not_isGloballyAsymptoticallyStable_E2`,
  `not_isGloballyAsymptoticallyStable_E2_nonneg`).
- **Positive $\mathbb{P}$-Invariance (`Papers/arxiv_2303_10996/PInvariance.lean`)**: Formalizes
  Sontag's $\mathbb{P}$-invariance equivariance framework (`ParamControlODE`, `IsPEquivariantOn`,
  `IsPInvariantOn`), proves that $\mathbb{P}$-invariance implies dynamical compensation
  (`trajectory_invariance_of_isPInvariantOn`), and verifies $\mathbb{P}$-invariance and DC for
  $s \neq 0$ via $\eta_s(x_1, x_2) = (x_1/s, x_2)$ (`adaptivePI_isPInvariant_s`,
  `adaptivePI_dynamicalCompensation_s`, `adaptivePI_dynamicalCompensation_s_between`).
- **Non-$\mathbb{P}$-Invariance & Non-DC (`Papers/arxiv_2303_10996/NonInvariance.lean`)**: Proves
  non-$\mathbb{P}$-invariance and failure of dynamical compensation with respect to $b$ and $c$
  (`not_isPEquivariant_b_of_nonempty`, `not_dynamicalCompensation_b_any_init`,
  `not_isPEquivariant_c_zOutput_of_nonempty`, `not_isPEquivariant_c_yOutput_of_nonempty`,
  `not_dynamicalCompensation_c_any_init`).
- **Numerical Benchmarks (`Papers/arxiv_2303_10996/NumericalExamples.lean`)**: Formalizes
  Section 4, verifying the exact rational equilibria, saddle eigenvalues, Jacobian trace and
  determinant, Hurwitz and nonlinear stability of $E_2$, 3-decimal-place approximations, and
  positive-orthant invariance properties for all four parameter regimes ($s = 0.25$, $s = 1.5$,
  $b = 0.6$, and $c = 4$). Monte Carlo Gaussian-noise time-series plots and numerical
  phase-portrait graphics in Section 4 are not included as formal theorems; instead, the exact
  algebraic, stability, and invariance properties underlying those simulations are proved.

## Module Map

- `Papers/arxiv_2303_10996.lean` — Root export module for `Papers.arxiv_2303_10996`.
- `Papers/arxiv_2303_10996/Models.lean` — Hormonal circuit models and adaptive PI feedback ODEs.
- `Papers/arxiv_2303_10996/Stability.lean` — Equilibria, Jacobian eigenvalues, and local stability.
- `Papers/arxiv_2303_10996/PInvariance.lean` — $\mathbb{P}$-invariance framework and DC for `s`.
- `Papers/arxiv_2303_10996/NonInvariance.lean` — Non-$\mathbb{P}$-invariance and non-DC for `b` and `c`.
- `Papers/arxiv_2303_10996/NumericalExamples.lean` — Exact, rounded, and invariance verification of Section 4 benchmarks.
- `## Formalization Notes` — Mathematical notes on source statement scope.
