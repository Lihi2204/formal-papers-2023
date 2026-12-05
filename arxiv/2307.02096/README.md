# Adaptive Multi-Stage Integration Schemes for Hamiltonian Monte Carlo

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, analytical derivations, adaptive integration algorithms, and compartmental ODE model in *Adaptive multi-stage integration schemes for Hamiltonian Monte Carlo* (`arXiv:2307.02096v1`).

## Formalization Notes

1. **High-dimensional Gaussian acceptance-rate linearization (`Manuscript.tex:496, 500, 512`, `\eqref{eq:EdHBeskosApproach}`, `\eqref{eq:FittingFactorsExplicit}`)**:
   In Section 4.1, the high-dimensional Gaussian asymptotic formula relating the expected Metropolis acceptance probability $\mathbb{E}[\alpha]$ to the expected energy error $\mu = \mathbb{E}^D[\Delta H]$ is written as
   $$\mathbb{E}[\alpha] = 1 - \frac{1}{2\sqrt{\pi}}\sqrt{\mathbb{E}^D[\Delta H]} \qquad (\mathbb{E}^D[\Delta H] \to 0,\; D \to \infty),$$
   which is inverted to $\mathbb{E}^D[\Delta H] \approx 4\pi (1 - \mathbb{E}[\alpha])^2$. For a limiting Gaussian energy error $\Delta H \sim \mathcal{N}(\mu, 2\mu)$ ($\mu > 0$), the exact expected Metropolis acceptance probability is
   $$\mathbb{E}[\min(1, e^{-\Delta H})] = 2\Phi\!\left(-\sqrt{\frac{\mu}{2}}\right) = \mathrm{erfc}\!\left(\frac{\sqrt{\mu}}{2}\right) = 1 - \frac{1}{\sqrt{\pi}}\sqrt{\mu} + \mathcal{O}(\mu^{3/2})$$
   as $\mu \to 0^+$, so the leading coefficient is $\frac{1}{\sqrt{\pi}}$ rather than $\frac{1}{2\sqrt{\pi}}$, and inverting yields $\mathbb{E}^D[\Delta H] \approx \pi (1 - \mathbb{E}[\alpha])^2$ (scaling the fitting factors $S_\omega$ and $S$ by $2^{-1/3}$). In [`Papers/arxiv_2307_02096/GaussianAcceptance.lean`](Papers/arxiv_2307_02096/GaussianAcceptance.lean), `integral_min_one_exp_neg_gaussianReal` and `tendsto_one_sub_erfc_half_sqrt_div_sqrt` establish the exact $\mathrm{erfc}(\sqrt{\mu}/2)$ identity and small-$\mu$ limit $1/\sqrt{\pi}$, and `erratum_beskos_concrete_witness` provides a concrete verification at $\mu = 1/25$ where $\mathrm{erfc}(1/10) \in (0.88, 0.89)$ while $1 - \frac{1}{2\sqrt{\pi}}\sqrt{\mu} > 0.94$. In [`Papers/arxiv_2307_02096/AdaptiveAlgorithm.lean`](Papers/arxiv_2307_02096/AdaptiveAlgorithm.lean), both the paper formulas (`fittingFactorOmega`, `fittingFactorScalar`) and the corrected formulas (`fittingFactorOmegaCorrected`, `fittingFactorScalarCorrected`) are formalized.

2. **Stability interval endpoint for 2-stage Minimum Error (`Manuscript.tex:314`, Table 1 `\label{tab:IntegratorsTable}`)**:
   Table 1 lists the linear stability interval of the 2-stage Minimum Error (ME2) integrator ($b = 0.193183$) as $(0, 2.533)$. For a 2-stage palindromic splitting scheme with $0 < b < 1/4$, the connected linear stability limit is $\sqrt{2 / (1/2 - b)}$, which at $b = 0.193183$ evaluates to $\sqrt{2 / 0.306817} \approx 2.55314$. In [`Papers/arxiv_2307_02096/MultiStageSchemes.lean`](Papers/arxiv_2307_02096/MultiStageSchemes.lean), `twoStageStabilityLimit_me2_mem` proves that the stability limit lies in $(2.553, 2.554)$, and `erratum_tab1_me2_stability_limit` verifies at $h = 2.54 > 2.533$ that the stability denominator remains strictly positive and all harmonic-oscillator trajectories stay uniformly bounded for every iterate $I \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Adaptive multi-stage integration schemes for Hamiltonian Monte Carlo*
- **Author(s)**: Lorenzo Nagar, Mario Fernández-Pendás, Jesús María Sanz-Serna, Elena Akhmatskaya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2307.02096 (`arXiv:2307.02096v1`); DOI: https://doi.org/10.1016/j.jcp.2024.112800; Journal of Computational Physics, Volume 502, 1 April 2024, 112800
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Contents

This formalization covers all mathematical definitions, algebraic and analytical derivations, minimax optimization existence theorems, adaptive step-size algorithms, and ODE model properties in Sections 2–5, Tables 1–2, Figure 4, and Appendices A–D of `arXiv:2307.02096v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical Monte Carlo simulation outputs and benchmark tables in Section 5 (Figures 5–14 and Tables 3–4, generated via external `HaiCS` and `CVODES` runs) are experimental simulation reports outside formal theorem scope. Two minor formula discrepancies in `arXiv:2307.02096v1` are documented with counterexamples and repairs in `## Formalization Notes`.

### Module Map

- [`Papers/arxiv_2307_02096.lean`](Papers/arxiv_2307_02096/): Top-level module re-exporting all formalization modules in `namespace Papers.arxiv_2307_02096`.
- [`Papers/arxiv_2307_02096/PalindromicHMC.lean`](Papers/arxiv_2307_02096/PalindromicHMC.lean) (**Sections 2 and 3.1**):
  - Separable Hamiltonian $H(\theta, p) = \frac{1}{2} p^\top M^{-1} p + U(\theta)$, Boltzmann target density, Metropolis acceptance probability, and equivalence between $\Psi'^\top J^{-1} \Psi' = J^{-1}$ and symplectic linear maps.
  - Even ($k = 2k'$) and odd ($k = 2k' - 1$) palindromic $k$-stage splitting weight families, consistency characterizations, momentum-flip reversibility $(\Psi_h \circ \mathcal{F})^2 = \mathrm{id}$, Fréchet symplecticity, phase-space volume preservation, exact HMC target-measure invariance, First-Same-As-Last (FSAL) $kL + 1$ gradient-evaluation count, and cost-fair trajectory scaling $L = \hat{L}/k$ with step size $kh$.
- [`Papers/arxiv_2307_02096/MultiStageSchemes.lean`](Papers/arxiv_2307_02096/MultiStageSchemes.lean) (**Sections 3.2–3.3, Section 4.1, Table 1, and Appendix A**):
  - Two-stage and three-stage palindromic splitting schemes (`VV2`, `BCSS2`, `ME2`, `VV3`, `BCSS3`, `ME3`), three-stage hyperbola constraint $6ab - 2a - b + 1/2 = 0$, sixth-order truncation condition for `ME3`, closed-form energy-error bounds $\rho_2(h, b)$ and $\rho_3(h, b)$, and small-$h$ fourth-order asymptotics.
  - Stability interval enclosures for all six schemes in Table 1 (with counterexample witness at $h = 2.54$ for `ME2`), minimax optimal parameter existence for AIA and s-AIA (`eq:boptsAIA`, $k = 2, 3$), and stability abort theorems for $\bar{h} \ge 4$ ($k = 2$) and $\bar{h} \ge 6$ ($k = 3$).
- [`Papers/arxiv_2307_02096/GaussianAcceptance.lean`](Papers/arxiv_2307_02096/GaussianAcceptance.lean) (**Section 4.1 and Appendices B–C**):
  - Exact $L$-step harmonic-oscillator energy-error expectation $\mathbb{E}[\Delta H] = \sin^2(L\theta)\,\rho(h, \mathbf{z})$ and $L = 1$ identity $\mathbb{E}[\Delta H] = \frac{1}{2}(B_h + C_h)^2$ for palindromic $2 \times 2$ symplectic maps, specialized to one-stage Velocity Verlet $\mathbb{E}^1_{\mathrm{VV}}[\Delta H] = h_{\mathrm{VV}}^6 / 32$.
  - Equivalence of the arctangent acceptance formula $\mathbb{E}[\alpha] = 1 - \frac{2}{\pi}\arctan\sqrt{\mathbb{E}[\Delta H]/2}$ with `NumericalAnalysis.hmcAcceptanceFactor`, rigorous enclosure $0.920 < \alpha_{\mathrm{target}} < 0.921$ at $h = 1$, exact high-dimensional Gaussian acceptance $\mathbb{E}_{X \sim \mathcal{N}(\mu, 2\mu)}[\min(1, e^{-X})] = \mathrm{erfc}(\sqrt{\mu}/2)$, and small-$\mu$ asymptotic slope $1/\sqrt{\pi}$.
- [`Papers/arxiv_2307_02096/AdaptiveAlgorithm.lean`](Papers/arxiv_2307_02096/AdaptiveAlgorithm.lean) (**Sections 4.1–4.2, 5.3, Table 2, Figure 4, and Appendix B**):
  - Nonlinear resonance safety factors $\mathrm{SF}_m = 1 / \sin(\pi / m)$ for orders $m = 2, \dots, 6$ (Table 2).
  - Angular frequencies $\omega_j = \sqrt{\lambda_j}$, highest frequency $\tilde{\omega}$, Popoviciu dispersion bound $\sigma < \tilde{\omega}$, multivariate Gaussian energy error $\sum_{j=1}^D (S_f \omega_j \Delta t_{\mathrm{VV}})^6 / 32$, explicit fitting factors $S_\omega$ and $S$ (both printed and CLT-corrected forms), piecewise nondimensionalizations, small-$\sigma$ ratio convergence, stability-limit equivalences, three-branch s-AIA decision workflow (Figure 4), burn-in step-size tuning updates (Algorithm 2), and trajectory-length relation $\bar{L} h = \tau D$.
- [`Papers/arxiv_2307_02096/SIRModel.lean`](Papers/arxiv_2307_02096/SIRModel.lean) (**Section 5.2 and Appendix D**):
  - SIR compartmental ODE system with cumulative incidence compartment $C_I$, total-population conservation $S + I + R = P$, $S + C_I$ conservation, monotonicity, forward positivity/nonnegativity, under-reporting daily incidence scaling, Bayesian prior log-densities, and MCMC performance metrics (`AR`, `SE`, `MCSE`, and `SE ≤ MCSE` for $0 < \mathrm{ESS} \le N$).

### Reusable Library Modules

General, paper-independent definitions and theorems for three-stage palindromic splitting integrators, the three-stage hyperbola energy-error bound $\rho_3(h, b)$, sharp stability intervals, and harmonic-oscillator energy-error and HMC acceptance bounds are formalized in:

- [`PaperLib/NumericalAnalysis/TimeIntegration/ThreeStageSplitting/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/ThreeStageSplitting/Basic.lean)
- [`PaperLib/NumericalAnalysis/TimeIntegration/ThreeStageSplitting/Stability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/ThreeStageSplitting/Stability.lean)
