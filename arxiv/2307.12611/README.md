# Formalization of *Fourier series for nonperiodic functions* (`arXiv:2307.12611v1`)

Lean 4 formalization of Rodrigo López Pouso's preprint *Fourier series for nonperiodic functions* (`arXiv:2307.12611v1`), proving every definition, theorem, worked example, and partial-differential-equation separation-of-variables argument in Sections 1–3 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The following notes record four typographical or boundary discrepancies found in the compiled source `Fourier_antiperiodic-arxiv.tex` (`arXiv:2307.12611v1`), together with the corresponding compiling counterexamples and amended statements in `Papers/arxiv_2307_12611/`.

1. **Section 2, Jordan's convergence test (lines 320–343): $2L$-periodic vs. $2L$-antiperiodic extension at interval endpoints**
   - **Source statement**: Theorem 2.4 (Jordan's convergence test) takes $f \in L^1(-L, L)$ ($L > 0$), lets $\bar{f}$ denote its $2L$-periodic extension ($\bar{f} = f$ a.e. on $(-L, L)$ and $\bar{f}(x + 2L) = \bar{f}(x)$ for a.e. $x \in \mathbb{R}$), and asserts that whenever $\bar{f}$ has bounded variation on a neighborhood of $x_0 \in \mathbb{R}$,
     $$AS\,f(x_0) = \frac{\bar{f}(x_0^+) + \bar{f}(x_0^-)}{2}.$$
     The proof assumes "without loss of generality, that $f$ is antiperiodic (so $\gamma = 0$ in Definition 2.2)" and applies Jordan's test to $\bar{f}_c(x) = \bar{f}(x)\cos(\pi x/(2L))$ and $\bar{f}_s(x) = \bar{f}(x)\sin(\pi x/(2L))$.
   - **Note**: Shifting $f$ by $\gamma = (f(-L) + f(L))/2$ makes $F(x) = f(x) - \gamma$ antiperiodic, so the natural extension of $F$ to $\mathbb{R}$ is $2L$-*antiperiodic* ($\widetilde{F}(x + 2L) = -\widetilde{F}(x)$), not $2L$-periodic: only when $\widetilde{F}$ is $2L$-antiperiodic are $\widetilde{F}_c$ and $\widetilde{F}_s$ $2L$-periodic. At interior points $x_0 \in (-L, L)$, the $2L$-periodic extension $\bar{f}$ agrees locally with $\widetilde{F} + \gamma$, so the stated formula holds on $(-L, L)$, whereas at endpoints $x_0 = \pm L$ it fails even when $f$ is already antiperiodic ($\gamma = 0$) and smooth.
   - **Counterexample and formalization**: `Papers.arxiv_2307_12611.FourierSeries.literal_jordan_periodic_extension_fails_at_endpoint` (in `Papers/arxiv_2307_12611/AntiperiodicSeries.lean`) exhibits $f(x) = x$ on $[-\pi, \pi]$ ($\gamma = 0$), whose $2\pi$-periodic extension $\bar{f}$ has bounded variation on $[\pi - 1, \pi + 1]$ with $(\bar{f}(\pi^+) + \bar{f}(\pi^-))/2 = (-\pi + \pi)/2 = 0$, whereas $AS\,f(\pi) = \pi \neq 0$. The repaired general theorem `Papers.arxiv_2307_12611.FourierSeries.tendsto_antiperiodicPartialSum_of_ae_antiperiodic` proves $AS\,f(x_0) = \gamma + (\widetilde{F}(x_0^+) + \widetilde{F}(x_0^-))/2$ for every $x_0 \in \mathbb{R}$ using the $2L$-antiperiodic extension $\widetilde{F}$ of $f - \gamma$, and `Papers.arxiv_2307_12611.FourierSeries.tendsto_antiperiodicPartialSum_of_ae_periodic_of_mem_Ioo` recovers the $2L$-periodic formula for every $x_0 \in (-L, L)$.

2. **Section 3, Equations (3.16) (line 363) and (3.21) (line 390): boundary flux evaluated at $t = 0$ instead of $t \ge 0$**
   - **Source statement**: Equations (3.16) and (3.21) print $u_x(-\pi, 0) + u_x(\pi, 0) = 0, \, t \ge 0$ and $v_x(-\pi, 0) + v_x(\pi, 0) = 0, \, t \ge 0$, evaluating the spatial partial derivative at $t = 0$ rather than $t$.
   - **Note**: In the physical description (line 370), the energy-method uniqueness reference (line 374), and the separated spatial boundary condition $X'(-\pi) = -X'(\pi)$ in Equation (3.22) (line 397), the endpoint flux balance is imposed for all $t \ge 0$, i.e. $u_x(-\pi, t) + u_x(\pi, t) = 0$. When imposed only at $t = 0$, uniqueness fails.
   - **Counterexample and formalization**: `Papers.arxiv_2307_12611.FourierSeries.exists_ne_isLiteralHeatFluxAtZeroSolution` (in `Papers/arxiv_2307_12611/SeparationOfVariables.lean`) constructs two distinct classical solutions for $k = 1$, $f \equiv 1$—namely $u_1(x, t) = 1$ and $u_2(x, t) = 1 + H(x - 2\pi, t) - H(x + 2\pi, t)$ where $H(z, t) = t^{-1/2} e^{-z^2/(4t)}$ for $t > 0$—that both satisfy $u(-\pi, t) + u(\pi, t) = 2$ for all $t \ge 0$ and $u_x(-\pi, 0) + u_x(\pi, 0) = 0$ while disagreeing at $(\pi/2, 1)$. Imposing $u_x(-\pi, t) + u_x(\pi, t) = 0$ for all $t \ge 0$ restores uniqueness (`Papers.arxiv_2307_12611.FourierSeries.IsHeatAntiperiodicSolution.unique`).

3. **Section 3, Equation (3.23) (line 402): omitted diffusivity factor $k$ in the temporal ODE**
   - **Source statement**: Separating variables $v(x, t) = X(x) T(t)$ in $v_t - k v_{xx} = 0$ leads to Equation (3.22) ($X''(x) = \lambda X(x)$) and Equation (3.23), which prints $T'(t) = \lambda T(t)$ ($t \ge 0$) instead of $T'(t) = k \lambda T(t)$.
   - **Note**: For $k \neq 1$, $X'' = \lambda X$ and $T' = \lambda T$ yield $v_t - k v_{xx} = (1 - k)\lambda X(x) T(t) \neq 0$; line 418 subsequently restores $k$ in $T_n(t) = e^{-(n + 1/2)^2 k t}$.
   - **Counterexample and formalization**: `Papers.arxiv_2307_12611.FourierSeries.literal_temporal_ode_fails_heat_eq` (in `Papers/arxiv_2307_12611/SeparationOfVariables.lean`) verifies that for $k = 2$ and $\lambda_0 = -1/4$, $e^{-t/4} \cos(x/2)$ fails the heat equation at $(0, 1)$, whereas `Papers.arxiv_2307_12611.FourierSeries.separation_of_variables_ode` derives $T'(t) = (k \lambda) T(t)$ and `isHomogHeatAntiperiodicSolution_temporalMode_mul_spatialCosMode` verifies $T_n(t) X_n(x)$.

4. **Section 3, line 426: $\cos$ printed instead of $\sin$ in the formula for $B_n$**
   - **Source statement**: Line 426 prints $B_n = \frac{1}{\pi}\int_{-\pi}^{\pi} (f(x) - 1)\cos(nx + x/2)\,dx$, duplicating the cosine integrand of $A_n$ on line 424.
   - **Formalization**: As in Section 2 (line 232), the sine coefficient uses $\sin(nx + x/2)$, formalized in `Papers.arxiv_2307_12611.FourierSeries.antiperiodicSinCoeff` and `Papers.arxiv_2307_12611.FourierSeries.heatAntiperiodicSeriesSolution`.

## Source & Attribution

- **Title**: *Fourier series for nonperiodic functions*
- **Author(s)**: Rodrigo López Pouso
- **Copyright**: Copyright © 2023 Rodrigo López Pouso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.12611 (`arXiv:2307.12611v1`, submitted 2023-07-24; `arXiv math.CA (2023)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results are proved unconditionally from Mathlib, TauCeti, and the reusable Dirichlet–Jordan convergence modules in `PaperLib.Analysis.Fourier.JordanTest.*` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Reusable Dirichlet–Jordan theory (`PaperLib/Analysis/Fourier/JordanTest/`)**:
  - `PaperLib.Analysis.Fourier.JordanTest.Basic`: local one-sided limits (`Function.rightLim`, `Function.leftLim`) for functions of bounded variation, continuity and uniform subinterval modulus of cumulative variation, standard regularity criteria (absolute continuity, Lipschitz continuity, $C^1$, finite-partition glueing, and piecewise $C^1$), single-point modification stability, the punctured differentiability criterion for local bounded variation, and the Bonnet–Dirichlet oscillatory integral bound.
  - `PaperLib.Analysis.Fourier.JordanTest.Convergence`: symmetric Dirichlet integral representation, regularized cosecant remainder estimates on $[0, T/2]$, and the Dirichlet–Jordan pointwise and uniform convergence theorems on `AddCircle T`.
  - `PaperLib.Analysis.Fourier.JordanTest.Interval`: symmetric-interval Euler–Fourier coefficients and partial sums on $[-L, L]$, periodic and almost-everywhere periodic Jordan convergence tests, uniform convergence on $[-L, L]$ under periodic endpoints, and jump-midpoint / endpoint-mismatch sharpness results.
- **Paper formalization (`Papers/arxiv_2307_12611/`)**:
  - `Papers.arxiv_2307_12611`: root export module importing all paper modules below.
  - `Papers.arxiv_2307_12611.Defs`: classical and antiperiodic Fourier coefficients ($\alpha_n, \beta_n$), endpoint mean $\gamma = (f(-L)+f(L))/2$, partial sums, infinite series on $[-L, L]$ and $[-\pi, \pi]$, auxiliary periodic functions $f_c, f_s$, algebraic partial-sum reduction identities, Riemann–Lebesgue coefficient decay, pointwise and uniform convergence transfer theorems, and exact closed-form coefficients for $f(x) = x$, $f(x) = x^2 + 2x + 1$, and $f(x) = (x/\pi)^2$.
  - `Papers.arxiv_2307_12611.AntiperiodicSeries`: classical Theorem 1.1 and sufficient regularity criteria (i)–(iv) (Section 1); uniform and pointwise convergence theorems for antiperiodic and general continuous functions of bounded variation on $[-\pi, \pi]$ and $[-L, L]$ (Theorems 2.1 and 2.3), worked examples ($x$ on $[-\pi, \pi]$ and $x^2 + 2x + 1$ on $[-1, 1]$), Jordan's convergence test (repaired for $2L$-antiperiodic extensions together with the interior $2L$-periodic case and a boundary counterexample at $x_0 = \pi$), Remark 2.5 (Section 2); and the superposition series solution for the antiperiodic heat problem with uniform long-time convergence to steady state $1$ (Section 3).
  - `Papers.arxiv_2307_12611.SeparationOfVariables`: classical solution predicates for the inhomogeneous and homogeneous antiperiodic heat initial-boundary value problems on $[-\pi, \pi] \times [0, \infty)$, homogenization equivalence $u(x, t) = v(x, t) + 1$, energy-method uniqueness for $k > 0$, complete Sturm–Liouville eigenvalue and eigenmode classification $\lambda_n = -(n + 1/2)^2$, separation-of-variables ODE deduction, basic separated modes $T_n(t) X_n(x)$ and $T_n(t) \tilde{X}_n(x)$, and counterexamples for the Section 3 typographical discrepancies (see `## Formalization Notes`).

Figures 1–8 in the source preprint are Maple numerical plots illustrating partial sums and the presence or absence of the Gibbs phenomenon for $f(x) = x$, $f(x) = x^2 + 2x + 1$, and the heat-equation series solution for $f(x) = (x/\pi)^2$; all mathematical statements about those examples are formalized directly.

## Statement Notes

Four minor typographical or boundary statement discrepancies in `Fourier_antiperiodic-arxiv.tex` (`arXiv:2307.12611v1`) are documented in `## Formalization Notes`, together with compiling counterexamples and amended formulations.
