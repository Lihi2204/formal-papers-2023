# Directional Synchrony Among Self-Propelled Particles Under Spatial Influence (`arXiv:2312.09581v1`)

## Formalization Notes

Source: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh, Arnab Pal, *Directional synchrony among self-propelled particles under spatial influence*, `arXiv:2312.09581v1` (`chaos-clean.tex`).

### 1. Drift and Diffusion Identification in Appendix A (Line 394 vs. Eqs. 10, 15, 17)

- **Location**: Appendix A ("Derivation of the steady state in Eq. (17)"), `chaos-clean.tex`, lines 393–398, comparing the general steady-state Fokker–Planck equation (Eq. 2a),
  $$-\frac{d}{d\theta}\bigl[A(\theta)\rho_{\mathrm{st}}(\theta)\bigr] + \frac{1}{2}\frac{d^2}{d\theta^2}\bigl[B(\theta)\rho_{\mathrm{st}}(\theta)\bigr] = 0,$$
  with the angular Kuramoto steady-state Fokker–Planck equation (Eq. 10),
  $$\frac{d}{d\theta}\bigl[(Kr\sin\theta)\rho_{\mathrm{st}}(\theta)\bigr] + D\frac{d^2}{d\theta^2}\rho_{\mathrm{st}}(\theta) = 0.$$
- **Note**: On line 394 of `chaos-clean.tex`, the text identifies $A(\theta) = K r \sin\theta$ and $B(\theta) = -D/2$. Substituting those expressions into Eq. (2a) produces
  $$-\frac{d}{d\theta}\bigl[(Kr\sin\theta)\rho_{\mathrm{st}}(\theta)\bigr] - \frac{D}{4}\frac{d^2}{d\theta^2}\rho_{\mathrm{st}}(\theta) = 0$$
  and gives integrating-factor exponent $2 A(\theta) / B(\theta) = -4Kr\sin\theta / D$, which yields $\rho_{\mathrm{st}}(\theta) \propto \exp\bigl(\frac{4Kr}{D}\cos\theta\bigr)$ rather than Eq. (15) and Eq. (17).
- **Resolution & Lean verification**: Matching Eq. (10) term-by-term with Eq. (2a) requires $A(\theta) = -Kr\sin\theta$ and $B(\theta) = 2D$, for which $2 A(\theta)/B(\theta) = -Kr\sin\theta / D$ in agreement with Eq. (15) and the stationary von Mises density $\rho_{\mathrm{st}}(\theta) = \exp\bigl(\frac{Kr}{D}\cos\theta\bigr) / \bigl(2\pi I_0(Kr/D)\bigr)$ in Eq. (17). Both identities are formalized in [`Papers/arxiv_2312_09581/FokkerPlanck.lean`](Papers/arxiv_2312_09581/FokkerPlanck.lean) (`appendixA_drift_diffusion_ratio_note`, `kuramoto_steadyFokkerPlanckRes_eq`, and `stationaryDensity_solves_fp`).

### 2. Short-Range Cutoff Bound in Section III.B.2

- **Location**: Section III.B.2 ($\alpha < 0$: Short-range dominance of coupling), `chaos-clean.tex`.
- **Note**: The text states that the cutoff distance $\Delta(\alpha) = (0.1)^{1/|\alpha|}$ is chosen so that $|\vec{R}_j - \vec{R}_i|^{\alpha}$ always remains greater than $0.1$. For $\alpha < 0$, however, $x^{\alpha}$ decreases as $x$ grows (for example, at $L = 10$ and $\alpha = -2$, $(L/\sqrt{2})^{-2} = 0.02 < 0.1$), whereas preventing the short-range singularity as $x \to 0^+$ requires an upper bound on $x^{\alpha}$.
- **Resolution & Lean verification**: At $x = \Delta(\alpha) = (0.1)^{1/|\alpha|}$ with $\alpha < 0$, one has $\Delta(\alpha)^{\alpha} = 10$, and for all $x \ge \Delta(\alpha)$ the coupling factor satisfies the short-range upper bound $x^{\alpha} \le 10$. This intended bound is formalized in [`Papers/arxiv_2312_09581/EffectiveCoupling.lean`](Papers/arxiv_2312_09581/EffectiveCoupling.lean) via `cutoffDist`, `cutoffDist_rpow_self`, and `rpow_le_ten_of_cutoffDist_le`.

## Source & Attribution

- **Title**: *Directional synchrony among self-propelled particles under spatial influence*
- **Author(s)**: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh, Arnab Pal
- **Copyright**: Copyright © 2023 Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh, Arnab Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09581 (`arXiv:2312.09581v1`); arXiv nlin.AO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical derivations, equations, and mathematical claims in the compiled TeX source (`chaos-clean.tex`, `arXiv:2312.09581v1`) are formalized in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2312_09581` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Numerical integration trajectories and empirical curve-fitting figures (`fig1.jpg`–`fig6.jpg`, Heun time-stepping simulations) illustrate the analytical phase boundaries and scaling formulas formalized here.

## Module Map

- [`Papers/arxiv_2312_09581.lean`](Papers/arxiv_2312_09581/): Root umbrella module re-exporting all formalization submodules.
- [`Papers/arxiv_2312_09581/Model.lean`](Papers/arxiv_2312_09581/Model.lean): Self-propelled particle velocity (`sppVelocity`, Eq. 1), periodic torus minimum-image distance bound $d_{ij} \le L/\sqrt{2}$ (`torusMinImageDist_le_diag_half`, `torusMinImageDist_attained`, Section III.B), distance-weighted Kuramoto coupling (`spatialKuramotoDrift`, Eqs. 2–3), uniform white noise variance $2D = \eta^2 / 12$ (`noiseDiffusionCoeff`, `uniformNoise_second_moment`, Section II), mean-field trigonometric identity (`kuramoto_meanField_sin_identity`, Eqs. 4–6), and unit-disk area ratio $\pi/(L^2 - \pi) < 1$ (`unitDiskOutsideAreaRatio_lt_one`, Section III.B).
- [`Papers/arxiv_2312_09581/FokkerPlanck.lean`](Papers/arxiv_2312_09581/FokkerPlanck.lean): General 1D periodic steady-state Fokker–Planck integrating-factor derivation (`steadyFlux`, `steadyFokkerPlanckRes`, `fpIntegratingFactor`, `steadyState_eq_of_const_flux`, `steadyFlux_eq_of_periodic`, `steadyState_periodic_formula`, Appendix A Eqs. 1a–10a) and normalized von Mises stationary distribution (`stationaryDensity`, `stationaryDensity_solves_fp`, `stationaryDensity_integral_eq_one`, Section III.A Eqs. 10, 12, 15, 17).
- [`Papers/arxiv_2312_09581/OrderParameter.lean`](Papers/arxiv_2312_09581/OrderParameter.lean): Stationary order parameter integral $r = I_1(\kappa)/I_0(\kappa)$ (`integral_cexp_mul_vonMisesDensity`, `integral_cos_mul_vonMisesDensity`, `integral_sin_mul_vonMisesDensity`, Section III.A Eqs. 7 & 19), critical coupling threshold $K_c = 2D$ (`tendsto_besselIRatio_orderParam_slope`, `criticalCoupling_eq_two_mul_diffusion`, Eq. 20), subcritical uniqueness (`eq_zero_of_isSelfConsistentOrderParam_of_le`), supercritical synchronization existence (`exists_pos_isSelfConsistentOrderParam_of_gt`), and near-threshold square-root scaling (`criticalCouplingCurve_sub_critical_isBigO`, Section III.A).
- [`Papers/arxiv_2312_09581/EffectiveCoupling.lean`](Papers/arxiv_2312_09581/EffectiveCoupling.lean): Continuum distance-averaged coupling $K^{\mathrm{eff}}(\alpha)$ (`effectiveCoupling`, Eq. 23), long-range ($\alpha > 0$) and short-range ($\alpha < 0$) closed forms and critical curves (`effectiveCoupling_alpha_pos`, `isCriticalTransition_alpha_pos_iff`, `isCriticalTransition_one_iff`, `isCriticalTransition_two_iff`, `effectiveCoupling_neg_one`, `effectiveCoupling_alpha_ne_neg_one`, `isCriticalTransition_neg_one_iff`, `effectiveCoupling_neg_two`, `isCriticalTransition_neg_two_iff`, Eqs. 24–29 & Section III.B.2 Eqs. (B1)–(B2)), long-range vs. short-range synchrony comparison (`effectiveCoupling_neg_one_lt_one_at_ten`, `criticalNoise_neg_one_lt_one_at_ten`), and Binder's cumulant $U_4$ (`binderCumulant`, `binderCumulant_le_two_thirds`, `binderCumulant_eq_two_thirds_iff`, `binderCumulant_unbounded_below`, Section IV Eq. 31).
- [`Papers/arxiv_2312_09581/Main.lean`](Papers/arxiv_2312_09581/Main.lean): Unified summary theorems (`case_zero_complete_characterization`, `case_nonzero_effective_coupling_summary`, `critical_phase_boundaries_summary`, `binder_cumulant_summary`).
- `## Formalization Notes`: Record of source-text discrepancies identified during formalization.
