# Boundary-Preserving Lamperti-Splitting Schemes for Some Stochastic Differential Equations (`arXiv:2308.04075v2`)

Lean 4 (`v4.36.0`) formalization of Johan Ulander, *Boundary-preserving Lamperti-splitting schemes for some stochastic differential equations* (`arXiv:2308.04075v2`, `Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`).

## Formalization Notes

All line numbers and theorem/equation numbers below refer to the compiled LaTeX source of `arXiv:2308.04075v2`
(`Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`).

### 1. Omitted Exponent $p$ on $L_H$ in Appendix A, Lemma 13

- **Source location**: Appendix A, Lemma 13 (lines 871–877, proof at line 906), and the inline
  applications in Section 3.2 (line 414) and Section 4.2 (line 660) of `arXiv:2308.04075v2`.
- **Note**: In the concluding chain of inequalities in Appendix A (line 906), the factor
  $\bigl(\int_0^T |H'(Y(r))|^2 \Delta t^2\,\mathrm{d}r\bigr)^{p/2}$ is bounded by pulling
  $\sup_{x \in \mathbb{R}} |H'(x)|$ outside the $(\cdot)^{p/2}$ power without raising
  $(|H'(x)|^2)^{p/2} = |H'(x)|^p$ to the power $p$. Consequently, Lemma 13 states
  $$\mathbb{E}\left[\left|\int_0^T \int_{\ell(s)}^s H'(Y(r))\,\mathrm{d}B(r)\,\mathrm{d}s\right|^p\right]
    \le C(p)\, L_H\, T^{p/2}\, \Delta t^p$$
  with $L_H$ to the first power instead of $L_H^p$. When $p > 1$, the left-hand side scales
  homogeneously of degree $p$ in $H'$, whereas $L_H$ scales linearly, so no universal constant
  $C(p) > 0$ can make the unexponentiated bound hold across coefficients satisfying Assumptions 1–3.
- **Standing-assumption-compliant counterexample**: Formalized in
  `Papers.arxiv_2308_04075.exists_wienerSpace_counterexample_aux_unexponentiated` (for
  every constant $C > 0$) and specialized to `C = bdgConst 2` in
  `Papers.arxiv_2308_04075.exists_wienerSpace_counterexample_aux_bdgConst`
  (`Papers/arxiv_2308_04075/Benchmarks.lean`). On standard Wiener space
  $(\mathbb{N} \to C([0, 1], \mathbb{R}), \mathrm{stdWienerInfinitePi})$ with
  `gluedWienerProcess`, taking the polynomial family $f_k(x) = -(k + 1)(x - x^3)$ and
  $g(x) = 1 - x^2$ on $(-1, 1)$ (`IsLampertiCoeffs (-1) 1 f_k g`), anchor $w_0 = 0 \in (-1, 1)$,
  initial value $x_0 = 0 \in (-1, 1)$, strong solution `exactSolution`, $T = 1$, $M = 1$, $\mu = 0$,
  and $p = 2 \ge 1$, the transformed drift $\tilde{H}_k(y) = -k\tanh(y)$ satisfies $L_{H_k} \le 4k$
  while the $L^2(\Omega)$ double stochastic integral grows quadratically in $k$ and strictly exceeds
  $C \cdot L_{H_k} \cdot T^{2/2} \cdot \Delta t^2$ for sufficiently large $k > 0$.
- **Formalized statement**: Formalized in
  `Papers.arxiv_2308_04075.integral_abs_doubleInt_gridFloor_rpow_le`
  (`Papers/arxiv_2308_04075/StochasticBounds.lean`) and
  `Papers.arxiv_2308_04075.integral_abs_doubleInt_deriv_lampertiH_le`
  (`Papers/arxiv_2308_04075/SemiAnalyticScheme.lean`) with the sharp factor $L_H^p$:
  $$\mathbb{E}\left[\left|\int_{(0, T]} \int_{\ell(s)}^s H'(\Phi(X_\tau))\,\mathrm{d}B_\tau\,\mathrm{d}s\right|^p\right]
    \le C_{\mathrm{BDG}}(p)\, L_H^p\, T^{p/2}\, \Delta t^p.$$
  This leaves the order-$1$ convergence rates in Theorem 7 and Theorem 11 completely intact,
  refining only the algebraic dependence of the prefactor constants `semiAnalyticErrorConst` and
  `discreteErrorConst` on $L_H$.

### 2. Omitted $+\mu$ Shift in the Itô Drift Integrand Before Equations (20) and (30)

- **Source location**: Section 3.2 (display at lines 367–371 and Equation (20) at lines 373–377)
  and Section 4.2 (display at lines 607–611 and Equation (30) at lines 613–617) of
  `arXiv:2308.04075v2`.
- **Note**: Because the transformed process $Y$ satisfies
  $\mathrm{d}Y(t) = (H(Y(t)) + \mu)\,\mathrm{d}t + \mathrm{d}B(t) = \tilde{H}(Y(t))\,\mathrm{d}t + \mathrm{d}B(t)$
  (Equation (12)), Itô's formula applied to $H \in C^2(\mathbb{R})$ produces the drift integrand
  $(H(Y(r)) + \mu)\,H'(Y(r)) = \tilde{H}(Y(r))\,H'(Y(r))$, whereas lines 369 and 609 write
  $H(Y(r))\,H'(Y(r))$ without $+\mu$ (and Equations (20) and (30) reverse the sign on the left-hand
  side and print $\int_{t_{k+1}}^{t_{k+1}}$ as the outer limits of the second integral).
- **Standing-assumption-compliant counterexample**: Formalized in
  `Papers.arxiv_2308_04075.wienerSpace_counterexample_ito_omitting_mu`
  (`Papers/arxiv_2308_04075/Benchmarks.lean`). For the Allen–Cahn SDE $f(x) = x - x^3$,
  $g(x) = 1 - x^2$ on $(-1, 1)$ (`IsLampertiCoeffs (-1) 1 f g`) on standard Wiener space with
  $w_0 = x_0 = 0$ and nonzero splitting shift $\mu = 1$, we have $H'(y) = 2\,\mathrm{sech}^2(y) > 0$
  everywhere, so omitting $+\mu$ changes the drift integral by $\int_0^s H'(Y_r)\,\mathrm{d}r > 0$,
  and the unshifted identity fails strictly for every $s > 0$ almost surely.
- **Formalized statement**: Formalized in
  `Papers.arxiv_2308_04075.IsStrongSDESolution.ito_lampertiH_sub_ae` and
  `Papers.arxiv_2308_04075.ito_lampertiH_sub_ae`
  (`Papers/arxiv_2308_04075/ExactSolution.lean`) with the exact drift integrand
  $H'(Y_\tau)\,\tilde{H}(Y_\tau) + \frac{1}{2} H''(Y_\tau)$. Because
  $|\tilde{H}(y)| = |H(y) + \mu| \le L_H \le L_H + |\mu|$, all downstream upper bounds in Theorems 7
  and 11 remain valid unchanged.

### Minor Proof-Internal & Notation Notes (Non-Theorem-Altering)

- **Running-maximum step in the proof of Theorem 11 (lines 639–651)**: Line 639 replaces
  $\bigl|\int_0^{t_m} \int_{\ell(s)}^s H'(Y(r))\,\mathrm{d}B(r)\,\mathrm{d}s\bigr|$ at grid time
  $t_m$ by its terminal value at $T$; since the integral can change sign across subintervals, our
  proof of `discreteScheme_lp_error_le` (`Papers/arxiv_2308_04075/DiscreteScheme.lean`) bounds it
  soundly by its running maximum over $0 \le n \le M$ via
  `integral_finset_sup_sum_stochDoubleInt_rpow_le` (`Papers/arxiv_2308_04075/StochasticBounds.lean`),
  which obeys the exact same continuous-time BDG upper bound at horizon $T$.
- **Nagumo diffusion sign convention (Example 2 & Appendix B.2, lines 778, 954)**: Example 2 writes
  $g(x) = -\lambda x(1 - x) < 0$ on $(0, 1)$, whereas Assumption 2 specifies $g > 0$ on
  $\mathring{D}$. In `Papers/arxiv_2308_04075/Benchmarks.lean` (`isLampertiCoeffs_nagumoPos`,
  `isFilteredPreBrownianReal_neg`, `isItoProcess_neg_driver_iff`, `semiAnalyticX_nagumo_succ`), we
  verify Assumption 2 for the positive diffusion $+\lambda x(1 - x)$ and prove the exact equivalence
  with the Nagumo SDE driven by $-B$, recovering the identical Appendix B.2 one-step update formula.

## Source & Attribution

- **Title**: *Boundary-preserving Lamperti-splitting schemes for some stochastic differential equations*
- **Author**: Johan Ulander (Department of Mathematical Sciences, Chalmers University of Technology, Gothenburg, Sweden)
- **Copyright**: Copyright © 2023 Johan Ulander, retained under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
- **Source**: [https://arxiv.org/abs/2308.04075](https://arxiv.org/abs/2308.04075) (formalized version: `arXiv:2308.04075v2`, TeX header dated `29.02.24`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2308_04075/`, the umbrella module [`Papers/arxiv_2308_04075.lean`](Papers/arxiv_2308_04075/), and the documentation files [`README.md`](README.md) are an AI-generated mathematical formalization adapted from `arXiv:2308.04075v2` (translating informal definitions, assumptions, lemmas, propositions, theorems, corollaries, and benchmark formulas into machine-checked Lean 4 statements and proofs). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

- **Verification foundation**: Every declaration in `Papers.arxiv_2308_04075` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s, **zero** imported megatheorems, and **zero** open-conjecture hypotheses.
- **Covered theory and constructions**:
  - **Setting (Section 2)**: Standing coefficient conditions (`IsLampertiDrift`, `IsLampertiDiffusion`, `IsLampertiBoundaryDecay`, `IsLampertiCoeffs` for Assumptions 1–3), anchor-shift invariance (`isLampertiDiffusion_of_one_anchor`), open-interval Lamperti diffeomorphism $\Phi : (l, r) \to \mathbb{R}$ and its $C^4$, bounded, globally Lipschitz inverse $\Phi^{-1} : \mathbb{R} \to (l, r)$ (Proposition 1), $C^2(\mathbb{R})$ regularity and $\mu$-independent $C^2_b$ bounds on the modified drift $H = \tilde{H} - \mu$ (Proposition 2), the boundary-multiplicity polynomial criterion (`isLampertiCoeffs_of_poly_factors`), global strong existence and pathwise uniqueness for the scalar Itô SDE $\mathrm{d}X_t = f(X_t)\,\mathrm{d}t + g(X_t)\,\mathrm{d}B_t$ (`IsStrongSDESolution`, `isStrongSDESolution_exactSolution`, `IsStrongSDESolution.unique_indist`), and almost-sure / probability-one boundary unattainability $\mathbb{P}(\tau = \infty) = 1$ together with non-blowup equivalence (`boundaryHittingTime_eq_top_iff_bounded_lampertiTransform`, `prob_boundaryHittingTime_eq_top`).
  - **Semi-analytic integrator (Section 3, Appendix A)**: Lie–Trotter semi-analytic Lamperti-splitting scheme (`semiAnalyticY`, `semiAnalyticX`), telescoping integral representation, deterministic and almost-sure domain preservation $X^{\mathrm{LS}}_m \in (l, r)$ (Proposition 4), piecewise-grid stochastic Fubini + continuous-time Burkholder–Davis–Gundy $L^p(\Omega)$ double stochastic integral bound (Lemma 13), strong $L^p(\Omega)$ convergence of order $1$ with supremum inside the expectation for all $p \ge 1$ (Theorem 7), and almost-sure pathwise convergence of order $1 - \varepsilon$ for all $\varepsilon > 0$ via the Kloeden–Neuenkirch Borel–Cantelli lemma (Corollary 8).
  - **Fully discrete integrator (Section 4)**: Local order-$2$ deterministic ODE integrator condition (`IsLocalOrderTwoIntegrator`, Assumption 4), verification for both the exact autonomous ODE flow and explicit Euler (`eulerStep`), fully discrete Lamperti-splitting scheme (`discreteY`, `discreteX`), domain preservation $\hat{X}^{\mathrm{LS}}_m \in (l, r)$ (Proposition 9), $\mu$-independent uniform pathwise bound on $\sup_{m \le M} |\hat{Y}^{\mathrm{LS}}_m|$ (Proposition 10) together with all-order real $L^p(\Omega)$ moments of the Brownian running maximum, strong $L^p(\Omega)$ convergence of order $1$ under $K T \Delta t \le \gamma$ (Theorem 11) plus explicit-Euler specialization (`eulerDiscreteScheme_lp_error_le`), and almost-sure pathwise convergence of order $1 - \varepsilon$ (Corollary 12).
  - **Benchmark SDEs & comparison integrators (Section 5, Appendix B)**: Scaled-noise Lamperti transformations for $\mathrm{d}X_t = f(X_t)\,\mathrm{d}t + \lambda g(X_t)\,\mathrm{d}B_t$ ($\lambda > 0$), exact closed-form Lamperti transforms, Lambert-$W$ and radical ODE flows, and one-step update identifications for the SIS epidemic SDE on $(0, 1)$ (Example 1, Appendix B.1), the Nagumo SDE on $(0, 1)$ (Example 2, Appendix B.2, including the sign-flipped Brownian bridge $-B$ reconciling negative diffusion with Assumption 2), and the Allen–Cahn type SDE on $(-1, 1)$ (Example 3, Appendix B.3), stationary boundary points, non-stationarity of $0$ for Allen–Cahn, concrete Wiener-space realizations (`exists_wienerSpace_sis_eulerDiscreteScheme`, `exists_wienerSpace_allenCahn_closedFormScheme`), and positive-probability first-step boundary exit of the Euler–Maruyama, semi-implicit Euler–Maruyama, and tamed Euler comparison schemes.
- **Numerical simulation outputs**: Empirical Monte Carlo sample proportions and log-log error plots in Section 5 (Tables 1–3 and Figures 1–6) are numerical experiments illustrating the proved theorems rather than formal mathematical statements.
- **Source statement discrepancies**: Documented with Wiener-space counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2308_04075` and are re-exported by [`Papers/arxiv_2308_04075.lean`](Papers/arxiv_2308_04075/).

| Module | Paper sections (`arXiv:2308.04075v2`) | Principal declarations |
|:--- |:--- |:--- |
| [`Lamperti.lean`](Papers/arxiv_2308_04075/Lamperti.lean) | §2.1 (Assumptions 1–3, Propositions 1–2, polynomial class) | `IsLampertiDrift`, `IsLampertiDiffusion`, `IsLampertiBoundaryDecay`, `IsLampertiCoeffs`, `lampertiInvOn`, `lampertiOrderIsoOn`, `bijOn_lampertiInvOn`, `contDiff_lampertiInvOn_four`, `lipschitzWith_lampertiInvOn`, `lampertiTildeH`, `lampertiH`, `lampertiHConst`, `contDiff_lampertiH`, `lipschitzWith_lampertiH`, `lipschitzWith_deriv_lampertiH`, `isLampertiCoeffs_of_poly_factors`, `isLampertiCoeffs_sis`, `isLampertiCoeffs_allenCahn` |
| [`ExactSolution.lean`](Papers/arxiv_2308_04075/ExactSolution.lean) | §§2.1–2.2 (Equations (3) and (11), boundary classification), §§3.2 & 4.2 (Equations (20) and (30)) | `transformedProcess`, `exactSolution`, `IsStrongSDESolution`, `isStrongSDESolution_exactSolution`, `IsStrongSDESolution.isItoProcess_lampertiTransform`, `IsStrongSDESolution.unique_indist`, `exactSolution_anchor_indist`, `IsStrongSDESolution.ito_lampertiH_sub_ae`, `boundaryHittingTime`, `prob_boundaryHittingTime_eq_top`, `boundaryHittingTime_eq_top_iff_bounded_lampertiTransform`, `exists_wienerSpace_strongSDESolution` |
| [`StochasticBounds.lean`](Papers/arxiv_2308_04075/StochasticBounds.lean) | §§3–4 uniform time grid, Brownian running-supremum moments, Kloeden–Neuenkirch lemma, Appendix A (Lemma 13) | `gridStep`, `gridTime`, `gridFloor`, `gridTailWeight`, `integral_sSup_itoIntegral_rpow_le_bdg`, `sum_integral_Ioc_itoIntegral_sub_ae_eq`, `integral_finset_sup_sum_stochDoubleInt_rpow_le`, `integral_abs_doubleInt_gridFloor_rpow_le`, `brownianSupMomentConst`, `integral_sSup_abs_brownian_rpow_le`, `exists_ae_bound_of_lp_rate` |
| [`ODEIntegrators.lean`](Papers/arxiv_2308_04075/ODEIntegrators.lean) | §4 (Assumption 4), discrete Grönwall lemma, Appendix B closed-form calculus (Appendices B.1–B.3) | `IsLocalOrderTwoIntegrator`, `isLocalOrderTwoIntegrator_exact`, `eulerStep`, `isLocalOrderTwoIntegrator_euler`, `le_mul_exp_of_le_add_sum`, `sisPhi`, `sisPhiInv`, `sisODE`, `sisPhiInv_oneStep_eq`, `nagumoPhi`, `nagumoPhiInv`, `nagumoODE`, `nagumoPhiInv_oneStep_eq`, `allenCahnPhi`, `allenCahnPhiInv`, `allenCahnODE`, `allenCahnV`, `allenCahnPhiInv_oneStep_eq` |
| [`SemiAnalyticScheme.lean`](Papers/arxiv_2308_04075/SemiAnalyticScheme.lean) | §3 (Proposition 4, Theorem 7, Corollary 8) & Appendix A (Lemma 13) | `lampertiODEFlow`, `semiAnalyticY`, `semiAnalyticLocalODE`, `semiAnalyticX`, `semiAnalyticY_sum_integral_ae`, `semiAnalyticX_mem_Ioo`, `ae_semiAnalyticX_mem_Ioo`, `integral_abs_doubleInt_deriv_lampertiH_le`, `semiAnalyticErrorConst`, `semiAnalyticScheme_lp_error_le`, `semiAnalyticScheme_ae_conv` |
| [`DiscreteScheme.lean`](Papers/arxiv_2308_04075/DiscreteScheme.lean) | §4 (Propositions 9–10, Theorem 11, Corollary 12) | `discreteY`, `discreteX`, `discreteY_sum_representation`, `discreteX_mem_Ioo`, `ae_discreteX_mem_Ioo`, `sup_abs_discreteY_le_of_continuous`, `ae_sup_abs_discreteY_le`, `discreteErrorConst`, `discreteScheme_lp_error_le`, `eulerDiscreteScheme_lp_error_le`, `discreteScheme_ae_error_le`, `exists_wienerSpace_sis_eulerDiscreteScheme` |
| [`Benchmarks.lean`](Papers/arxiv_2308_04075/Benchmarks.lean) | §5 (Equation (33)) & Appendix B, plus `## Formalization Notes` counterexamples | `lampertiInvOn_const_mul`, `isLampertiCoeffs_nagumoPos`, `isItoProcess_neg_driver_iff`, `semiAnalyticX_sis_succ`, `semiAnalyticX_nagumo_succ`, `semiAnalyticX_allenCahn_succ`, `allenCahnSchemeX`, `exists_wienerSpace_allenCahn_closedFormScheme`, `eulerMaruyamaX`, `IsSemiImplicitEMStep`, `tamedEulerX`, `prob_sis_comparisonSchemes_exit_pos`, `prob_nagumo_comparisonSchemes_exit_pos`, `prob_allenCahn_comparisonSchemes_exit_pos`, `isItoProcess_const_of_stationary`, `exists_wienerSpace_counterexample_aux_unexponentiated`, `wienerSpace_counterexample_ito_omitting_mu` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2308_04075
lake exe axioms --module Papers.arxiv_2308_04075
```
