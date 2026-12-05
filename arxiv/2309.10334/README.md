# Information geometric bound on general chemical reaction networks (`arXiv:2309.10334v1`)

## Formalization Notes

The following minor constant-factor discrepancies were identified in `paper_speed-limit_CRN_000_001_main.tex` (`arXiv:2309.10334v1`) during formalization:

1. **Factor of 2 between the trust-region constraint in Eq. (4.3) and the Lagrangian in Eq. (4.9) (Section IV.A, lines 615 and 639–660)**:
   - Equation `(4.3)` states the constrained minimization over `\frac{1}{2} \Delta x^\intercal G_{\phi'}(x_t) \Delta x \le \epsilon`.
   - Equation `(4.9)` drops the factor `\frac{1}{2}` inside the parenthesis (`L(\Delta x, \lambda) \coloneqq \partial_x f(x_t)^\intercal \Delta x - \frac{\lambda}{2} (\Delta x^\intercal G_{\phi'}(x_t) \Delta x - \epsilon)`), so `\partial_\lambda L = 0` enforces `\Delta x^\intercal G_{\phi'}(x_t) \Delta x = \epsilon` rather than `\frac{1}{2} \Delta x^\intercal G_{\phi'}(x_t) \Delta x = \epsilon`.
   - **Formalization & repair**: In `Papers/arxiv_2309_10334/NaturalGradient.lean`, `naturalGradientStep_stationarity` formalizes the exact Lagrangian stationarity and quadratic constraint `\Delta x^\intercal G \Delta x = \epsilon` for `naturalGradientStep GInv g eps`, while `naturalGradientStep_global_optimality` proves the sharp global trust-region minimum over `\frac{1}{2} \Delta x^\intercal G \Delta x \le \epsilon` is attained at `naturalGradientStep GInv g (2 * eps)` with value `-\sqrt{2 \epsilon \, g^\intercal G^{-1} g}`.

2. **Factor of 2 in the `L^2` potential Hessian (Appendix B, lines 944–946)**:
   - Appendix B defines `\phi_{L^2}(x) \coloneqq \sum_{i=1}^{N_X} |x_i|^2` and writes `G_{\phi_{L^2}}(x_t) = \mathbb{1}` (identity matrix) without the customary `\frac{1}{2}` prefactor in `\phi_{L^2}`.
   - **Formalization & repair**: Because `\frac{d^2}{ds^2}(s^2) = 2`, the true Hessian of `\sum_i x_i^2` is `2 I`. In `Papers/arxiv_2309_10334/NaturalGradient.lean`, `bregmanDiv_l2Potential_step_indep_dir` proves direction-independence (`(\text{speed} \cdot \Delta t)^2`) directly from the exact Bregman identity `bregmanDiv_l2Potential_eq`, and `secondDeriv_l2Potential_eq` records `\mathrm{deriv}^{[2]}(u \mapsto u^2)(s) = 2`. (Also note the minor typographical reference `\mathcal{D}_{\mathrm{KL}}` instead of `\mathcal{D}_{\phi_{L^2}}` on line 946 when discussing the `L^2` constraint.)

## Source & Attribution

- **Title**: *Information geometric bound on general chemical reaction networks*
- **Author(s)**: Tsuyoshi Mizohata, Tetsuya J. Kobayashi, Louis-S. Bouchard, Hideyuki Miyahara
- **Copyright**: Copyright © 2023 Tsuyoshi Mizohata, Tetsuya J. Kobayashi, Louis-S. Bouchard, Hideyuki Miyahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10334 (`arXiv:2309.10334v1`); DOI: https://doi.org/10.1103/PhysRevE.109.044308; Phys. Rev. E 109, 044308 (Published 11 April, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, derivations, identities, inequalities, and counterexamples of Mizohata, Kobayashi, Bouchard, and Miyahara (`arXiv:2309.10334v1`) in Lean 4 on top of `Mathlib` and existing `PaperLib` canonical carriers (`ODE.MassActionNetwork`, `Optimization.klDivergenceScalar`, `Matrix.Norms.Frobenius`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Numerical ODE integration plots and empirical step-time comparisons in Section VI (Figures 2--5b) are not formalized as floating-point simulations; instead, the exact algebraic and analytic inequalities governing the upper-bound CRN system and entropy production are proved symbolically, together with a rigorous symbolic/analytic verification on the four-species quartic network `X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4` (Eq. (6.1a)) and the two-species counterexample `2 X_1 ⇌ 3 X_2` (Eq. (3.4) / Figure 1). See `## Formalization Notes` for minor constant-factor discrepancies noted during formalization.

## Module Map

- [`Papers/arxiv_2309_10334.lean`](Papers/arxiv_2309_10334/): Root umbrella re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2309_10334/Defs.lean): Reversible hypergraph mass-action CRN carrier `HypergraphCRN` (bridged to `ODE.MassActionNetwork`), stoichiometric/incidence/activity-exponent matrices, fluxes, thermodynamic force, frenetic activity, dissipation potential `\Psi^*_\omega`, Bregman/KL divergences, natural gradient and Newton updates, and upper-bound network matrices `(S_{\mathrm{ub}}, R_{\mathrm{ub}}, \omega_{\mathrm{ub}})`.
- [`Dynamics.lean`](Papers/arxiv_2309_10334/Dynamics.lean): Hypergraph incidence decomposition `B = B^+ - B^-`, `S = -\Gamma B`, `R_{j,e} = \gamma_{j,v_e^+} + \gamma_{j,v_e^-}`, Legendre duality `\partial_f \Psi^*_\omega(f) = j(x)`, mass-action force decomposition, detailed-balance characterization of `V_{\mathrm{eq}}`, geometric CRE dynamics, nonpositivity of KL dissipation, and Appendix A's parameterized Bregman derivation of the KL divergence.
- [`NaturalGradient.lean`](Papers/arxiv_2309_10334/NaturalGradient.lean): Diagonal KL Hessian inversion, Appendix B's squared Euclidean Bregman identity and direction-independence on unit vectors, Lagrangian stationarity and global trust-region optimality of the natural gradient step, specialization to Newton's method, and the Section III.B counterexample `2 X_1 ⇌ 3 X_2` proving both single-step Newton overshoot and that any continuous CRE trajectory from `x_{\mathrm{ini}} = [3/4, 11/8]^\intercal` achieves `D_{\mathrm{KL}}(x(1) \Vert \hat{x}) < D_{\mathrm{KL}}(x_{\mathrm{N},1} \Vert \hat{x})` at `t = 1`.
- [`SpeedLimit.lean`](Papers/arxiv_2309_10334/SpeedLimit.lean): Frobenius and Cauchy--Schwarz bounds on the stoichiometric matrix and drift `\|\dot{x}\|_{\mathrm{F}}`, monotonicity of `\|\partial_f \Psi^*_\omega(f)\|_{\mathrm{F}}`, spectral Rayleigh bound for `G_{\phi_{\mathrm{KL}}}(x)` (`(\min_i x_i)^{-1}`), class-uniform upper-bound inequality with `(S_{\mathrm{ub}}, R_{\mathrm{ub}}, \omega_{\mathrm{ub}})`, entropy-production identity, and joint instantiation on `X_1 + 4 X_2 ⇌ 4 X_3 + 4 X_4`.
