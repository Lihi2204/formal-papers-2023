# Formalization of `arXiv:2311.15283`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source
`main.tex` (`arXiv:2311.15283`) relative to the paper's stated
definitions and standing assumptions, together with formalized counterexamples and adjusted formulations in
`Papers/arxiv_2311_15283/`.

1. **Section 3.2 Hessian integrands (`\sigma^2 d` vs. `\sigma^2 I`, `main.tex` lines 118, 132, 150)**
   - **Compiled statement**: Equations (6), (9), and (13) (`main.tex`, lines 118,
     132, and 150) write $\delta \delta^{\mathrm{T}} - \sigma^2 d$ inside the vanilla, antithetic,
     and $K$-sample Monte Carlo Hessian estimators, whereas Section 4.5 (lines 310 and 317) writes
     $\delta \delta^{\mathrm{T}} - \sigma^2 I$.
   - **Counterexamples (`Papers/arxiv_2311_15283/RandomizedSmoothing.lean`)**: On
     $\mathbb{R}^{d+2}$ with $\sigma > 0$:
     - Interpreting $-\sigma^2 (d + 2)$ as $-\sigma^2 (d + 2) I_{d+2}$: on the constant model
       $f \equiv 1$, the vanilla expectation equals $\frac{1 - (d+2)}{\sigma^2} I_{d+2} \neq 0$
       (`integral_hessianVanillaScalarDimIntegrand_const_erratum`); on the quadratic model
       $f(y) = \frac{1}{2}\|y\|^2$ at $x = 0$, the $(0,0)$ diagonal entry of the antithetic
       expectation equals $1 - \frac{(d+2)(d+1)}{2} \neq 1$
       (`integral_hessianAntitheticScalarDimIntegrand_halfNormSq_erratum`).
     - Interpreting $-\sigma^2 (d + 2)$ entrywise as $\delta_i \delta_j - \sigma^2 (d + 2)$: on
       $f(y) = \frac{1}{2}\|y\|^2$ at $x = 0$, the $(0,1)$ off-diagonal entry of the antithetic
       expectation equals $-\frac{(d+2)^2}{2} \neq 0$
       (`integral_hessianAntitheticEntrywiseDimMatrix_halfNormSq_offDiag_erratum`).
   - **Formalization**: Using $\delta \delta^{\mathrm{T}} - \sigma^2 I$ (`hessianDeltaVanilla`,
     `hessianDeltaAntithetic`, `mcHessianVanilla`, and `mcHessianAntithetic` in `Defs.lean`), exact
     Hessian unbiasedness is proved in `hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla`,
     `hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic`, `integral_mcHessianVanilla_eq`,
     and `integral_mcHessianAntithetic_eq` (`RandomizedSmoothing.lean`).

2. **Section 5.2 Cole-Hopf horizon specialization (`main.tex` line 446)**
   - **Compiled statement**: The LQG HJB equation (`main.tex`, lines 440–441) is posed on
     $t \in [0, T]$ with terminal condition $u(x, T) = g(x)$, but the Cole-Hopf expectation formula
     (line 446) writes $\sqrt{2(1 - t)}$ instead of $\sqrt{2(T - t)}$.
   - **Counterexample (`Papers/arxiv_2311_15283/FokkerPlanckHJB.lean`)**: For terminal horizon
     $T = 2$, $d = 1$, $t = 1$, $x = 0$, and $g(z) = \|z\|^2$, the $T = 1$ specialization gives
     $0$, whereas the exact $T = 2$ quadratic-cost HJB solution `hjbQuadraticExact 1 2 0 1` equals
     $\frac{1}{2} \log 5 \neq 0$ (`hjb_unit_horizon_formula_erratum`).
   - **Formalization**: `hjbColeHopfSol T g x t` using $\sqrt{2(T - t)}$, proved to satisfy the terminal
     trace `hjbColeHopfSol_terminal`, the exact quadratic identity
     `hjbColeHopfSol_norm_sq_eq_hjbQuadraticExact`, and the HJB PDE `hjbResidual_hjbQuadraticExact`
     (`FokkerPlanckHJB.lean`).

3. **Section 5.2 HJB terminal boundary augmentation (`main.tex` line 463)**
   - **Compiled statement**: Line 463 of `main.tex` writes the boundary-augmented HJB ansatz as
     $u_\theta^{\mathrm{RS}}(x, t) = u_\theta(x, t) t + g(x)$, matching the initial-time ansatz at
     $t = 0$ from Section 5.1 rather than the terminal condition $u(x, T) = g(x)$ at $t = T$.
   - **Counterexample (`Papers/arxiv_2311_15283/FokkerPlanckHJB.lean`)**: For every nonzero
     terminal horizon $T \neq 0$, constant network output $u_\theta \equiv 1$, and arbitrary $g, x$,
     `hardInitialAnsatz` evaluates at $t = T$ to $T + g(x) \neq g(x)$ (`hjb_terminal_ansatz_erratum`).
   - **Formalization**: `hardTerminalAnsatz T uθ g x t = (T - t) * uθ x t + g x`, which satisfies
     `hardTerminalAnsatz_terminal` identically at $t = T$ and realizes `hjbQuadraticExact` on
     $t < T$ (`hardTerminalAnsatz_hjbQuadraticExact` in `FokkerPlanckHJB.lean`).

4. **Appendix A.1 Proof of Theorem 4.1: squaring–expectation interchange (`main.tex` line 659)**
   - **Compiled statement**: In the gradient proof of Theorem 4.1 (`main.tex`, lines 657–659), the
     penultimate step asserts
     $2\mathbb{E}_\delta[f(x + \delta; \theta) - g(x)]\,\mathbb{E}_\delta[\partial_\theta(f(x + \delta; \theta) - g(x))] = \mathbb{E}_\delta[\partial_\theta(f(x + \delta; \theta) - g(x))^2]$.
   - **Counterexample (`Papers/arxiv_2311_15283/Debiasing.lean`)**: On $E = \mathbb{R}^1$,
     $\Theta = \mathbb{R}$, $f(y; \theta) = \theta y_0$, $x = 0$, $g = 0$, $\sigma = 1$, and
     $\theta = 1$, both the product of expectations and $\partial_\theta L_b(1)$ vanish, whereas
     $\mathbb{E}_\delta[\partial_\theta (f(\delta; \theta))^2|_{\theta = 1}] = 2 \neq 0$
     (`appendix_a1_interchange_sq_erratum`).
   - **Formalization**: Theorem 4.1 (`integral_fderiv_debiasedBoundaryLoss_eq` and
     `integral_gradient_debiasedBoundaryLoss_eq` in `Debiasing.lean`) holds unconditionally by
     applying the chain rule directly to $L_b(\theta) = (\mathbb{E}_\delta[f(x + \delta; \theta)] - g(x))^2$.

5. **Appendix B.3 Viscous Burgers' nonlinearity order (`main.tex` line 778)**
   - **Compiled statement**: Appendix B.3 (`main.tex`, line 778) states that "the nonlinearity
     order of the viscous Burgers' PDE is three", conflicting with Subsection 4.3 (line 273) and
     the four-group `unbiased2` loss formula in Appendix B.3 (lines 803–808), which both treat the
     order as two.
   - **Counterexample (`Papers/arxiv_2311_15283/NonlinearTradeoff.lean`)**: The Burgers
     nonlinearity $B(u)(x) = u(x)\sum_{i=1}^d \partial_{x_i} u(x)$ is homogeneous of degree $2$
     under scalar rescaling $u \mapsto c \cdot u$ (`burgersNonlin_homog_two`), giving a counterexample to degree-$3$
     scaling at $c = 2$ whenever $B(u)(x) \neq 0$, exhibited explicitly on $u(y) = y_0$ at
     $x = (1)$ in $\mathbb{R}^1$ where $B(u)(x) = 1$ and $B(2u)(x) = 4 \neq 8 = 2^3 B(u)(x)$
     (`burgersNonlin_not_homog_three_erratum`).
   - **Formalization**: `fullDebiasedBurgersLoss` is an order-$2$ (four-group) instantiation of
     `fullDebiasedOrderNLoss`, proved unbiased in `integral_fullDebiasedBurgersLoss_eq` and
     `integral_fderiv_fullDebiasedBurgersLoss_eq` (`NonlinearTradeoff.lean`).

## Source & Attribution

- **Title**: *Bias-Variance Trade-Off in Physics-Informed Neural Networks with Randomized Smoothing for High-Dimensional PDEs*
- **Author(s)**: Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George E. Karniadakis, Kenji Kawaguchi
- **Copyright**: Copyright © 2023 Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George E. Karniadakis, Kenji Kawaguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.15283 (`arXiv:2311.15283v1`, preprint 2023; journal version published 2025); DOI: https://doi.org/10.1137/23m1621356; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, theorems, proofs, analytical PDE benchmarks, and bias-variance analyses of Hu, Yang, Wang, Karniadakis, and Kawaguchi (`main.tex`, `arXiv:2311.15283`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Empirical neural-network training curves, GPU wall-clock measurements, and numerical accuracy tables in Section 5 (Figures 1–5 and Tables 1–5) are computational experiments rather than mathematical theorems; all underlying analytical PDEs, exact solutions, boundary-augmented ansätze, loss formulations, and bias/variance scaling laws from Sections 3–5 and Appendices A–B are formalized.

## Module Map

- **`PaperLib.Probability.GaussianConvolution.MultivariateStein`**: Paper-independent multivariate Gaussian smoothing bridges on `Optimization.gaussianSmooth` and second-order Stein identities (gradient, Hessian operator/matrix, Laplacian, antithetic variance-reduction identities, and second-moment scaling laws).
- **`Papers.arxiv_2311_15283.Defs`**: Core randomized smoothing model, centered Gaussian law, $K$-sample vanilla/antithetic Monte Carlo derivative estimators, multi-group i.i.d. predicates and product-measure realizations, and Section 4 / Appendix B loss definitions.
- **`Papers.arxiv_2311_15283.RandomizedSmoothing`**: Section 3.1–3.2 unbiasedness and variance identities for RS-PINN derivative estimators, Section 4.5 decoupled space-time Hessian variance reduction, and Note 1 counterexamples and repairs.
- **`Papers.arxiv_2311_15283.Debiasing`**: Section 4.1 and Appendix A.1 — Theorem 4.1 (unbiased two-group MSE loss and parameter-gradient estimation, strict bias of the single-group estimator, linear PDE debiasing) and Note 4 counterexample and repair.
- **`Papers.arxiv_2311_15283.HjbDebiasing`**: Section 4.2, Appendix A.2, and Appendix B.1 — Theorem 4.2 (four-group unbiased HJB residual loss and parameter gradient for vanilla and antithetic estimators, strict bias witnesses for `biased` and `unbiased1`, and joint non-vacuity).
- **`Papers.arxiv_2311_15283.NonlinearTradeoff`**: Section 4.3 and Appendices B.2–B.3 — general order-$n$ polynomial nonlinearity debiasing (`fullDebiasedOrderNLoss`), six-group Allen-Cahn and four-group viscous Burgers debiasing, strict bias witnesses, and Note 5 counterexample and repair.
- **`Papers.arxiv_2311_15283.SineGordon`**: Section 4.3 (Sine-Gordon), Subsection 5.4, Table 5, and Appendix B.4 — `unbiased1` MSE debiasing, $O(1/\sqrt{K})$ residual bias decay and $K \to \infty$ convergence, residual bias witness, and impossibility of finite-order polynomial `unbiased2` factorization.
- **`Papers.arxiv_2311_15283.HybridTradeoff`**: Section 4.4 — sample-group complexity (`nonlinDebiasGroups`), exact independent-product variance identity, equal-budget loss and gradient variance comparison between biased and debiased estimators, $\Theta(d)$ and $\Theta(d^2)$ dimensional variance scaling, and hybrid two-stage SGD (`hybridSgdIter`) almost-sure, $O(1/n)$ $L^2$, and $L$-smooth nonconvex descent guarantees with a concrete biased-plateau separation witness.
- **`Papers.arxiv_2311_15283.FokkerPlanckHJB`**: Sections 5.1–5.2 — isotropic and anisotropic Fokker-Planck exact quadratic PDE solutions, LQG and Rosenbrock HJB benchmarks, Cole-Hopf transformation identity, and Formalization notes 2–3 counterexamples and repairs.
- **`Papers.arxiv_2311_15283.BurgersUnitBall`**: Sections 5.3–5.4 — viscous Burgers exact traveling-wave solution and unit-ball anisotropic Allen-Cahn and Sine-Gordon exact solutions and boundary-augmented PINN losses.
- **`Papers.arxiv_2311_15283`**: Top-level umbrella importing all modules above.
