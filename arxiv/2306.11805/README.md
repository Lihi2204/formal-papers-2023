# Formalization of `arXiv:2306.11805`

Lean 4 formalization of Alexander Medvedev, *Closed-form expressions for the pure time delay in terms of the input and output Laguerre spectra* (`arXiv:2306.11805`). All definitions and theorems live inside `namespace Papers.«arxiv-2306.11805»` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record mathematical and notational discrepancies identified in the compiled LaTeX source `closed_delay.tex` (Alexander Medvedev, *Closed-form expressions for the pure time delay in terms of the input and output Laguerre spectra*, `arXiv:2306.11805`) during formalization, together with the repaired Lean 4 statements and machine-checked counterexamples.

### 1. Discrete Convolution Index Order (Equation (10))

- **Location**: Section 4, Proposition 4.1, Equation (10) (`closed_delay.tex`, lines 280--281).
- **Source statement**:
  $$y_j = \sum_{k=0}^{j-1} h_k u_{j-k} + h_0 u_j.$$
- **Note**: For $j \ge 1$, the $k = 0$ summand $h_0 u_j$ is added twice and the $k = j$ term $h_j u_0$ is omitted. Earlier equations (6) (line 183) and (8) (lines 204--205) write $\sum_{k=0}^{j-1} h_{j-k} u_k + h_0 u_j$, and the proof's matrix equation $Y_N = T(U_N) H_N$ in Equation (12) (line 311) uses $y_j = \sum_{k=0}^j h_k u_{j-k}$.
- **Formalization**: `Papers.«arxiv-2306.11805».discreteConvolution` defines $\sum_{k=0}^j h_k u_{j-k}$, `discreteConvolution_eq_paper_sum` proves equality with $\sum_{k=0}^{j-1} h_{j-k} u_k + h_0 u_j$, and `deconvolve_markov_params` proves Proposition 4.1 (Equation (11)).

### 2. Sign, Normalization, and $n = 0$ Domain of Weighted Orthogonality (Proposition B.1, Equation (B.1))

- **Location**: Appendix B, Proposition B.1, Equation (B.1) (`closed_delay.tex`, lines 566--574, 590--594).
- **Source statement**: For $\mathrm{L}_n(x) \triangleq \mathrm{L}_n(-x; -1)$ (`closed_delay.tex`, line 175) and all $n, m \in \mathbb{N}_0$,
  $$\int_0^\infty \frac{e^{-x}}{x} \mathrm{L}_n(x)\mathrm{L}_m(x)\,\mathrm{d}x = \begin{cases} 0, & n \ne m, \\ \dfrac{1}{n!}, & n = m. \end{cases}$$
- **Note**: Three adjustments are needed for Equation (B.1) to hold on $(0, \infty)$:
  1. **Argument sign**: $\mathrm{L}_n(x) = \mathrm{L}_n(-x; -1) = \sum_{j=1}^n \frac{1}{j!}\binom{n-1}{n-j} x^j$ has strictly positive coefficients, so $\frac{e^{-x}}{x}\mathrm{L}_n(x)\mathrm{L}_m(x) > 0$ on $(0, \infty)$ for all $n, m \ge 1$. Orthogonality with weight $e^{-x}/x$ on $(0, \infty)$ holds instead for $\mathrm{L}_n(-x) = \mathrm{L}_n(x; -1) = -\frac{x}{n}\mathrm{L}_{n-1}^{(1)}(x)$.
  2. **Diagonal squared norm**: Using $\int_0^\infty x e^{-x} (\mathrm{L}_{n-1}^{(1)}(x))^2\,\mathrm{d}x = \frac{\Gamma(n+1)}{(n-1)!} = n$, the squared norm for $n = m \ge 1$ is $\frac{1}{n^2} \cdot n = \frac{1}{n}$ rather than $\frac{1}{n!}$ (these agree for $n = 1, 2$ and differ for $n \ge 3$, e.g. $\frac{1}{3} \ne \frac{1}{6}$ at $n = 3$).
  3. **Boundary index $n = 0$**: Since $\mathrm{L}_0(-x) = 1$, the integrand $e^{-x}/x$ is not integrable near $x = 0$ (as implicitly noted in the paper's proof at line 590: "$n \ne 0, m \ne 0$").
- **Formalization & Counterexamples** (`Papers/arxiv-2306.11805/LaguerrePolynomials.lean`):
  - `integral_laguerreNegOne_neg_orthog` proves the amended identity $\int_0^\infty \frac{e^{-x}}{x} \mathrm{L}_n(-x)\mathrm{L}_m(-x)\,\mathrm{d}x = \delta_{n,m}/n$ for all $1 \le n, m$.
  - `integral_laguerreNegOne_pos_one_two` proves $\int_0^\infty \frac{e^{-x}}{x} \mathrm{L}_1(x)\mathrm{L}_2(x)\,\mathrm{d}x = 2 \ne 0$.
  - `integral_laguerreNegOne_neg_three` proves $\int_0^\infty \frac{e^{-x}}{x} \mathrm{L}_3(-x)^2\,\mathrm{d}x = \frac{1}{3} \ne \frac{1}{3!}$.
  - `not_integrableOn_laguerreNegOne_zero` proves that $x \mapsto \frac{e^{-x}}{x}\mathrm{L}_0(-x)^2$ is not integrable on $(0, \infty)$.

### 3. Hankel Matrix Rank in Continuous and Discrete Time (Proposition 3.1)

- **Location**: Section 3, Proposition 3.1 (`closed_delay.tex`, lines 223--241).
- **Source statement**: For the unshifted Hankel matrix $(\mathcal{H}_n)_{i,j} = h_{i+j}$ ($0 \le i, j < n$), $\operatorname{rank} \mathcal{H}_n = n$ for all $n$ in continuous time, and $\operatorname{rank} \mathcal{H}_n = \min(n, \tau)$ in discrete time.
- **Note**:
  1. **Continuous time**: For $h_k(\kappa) = e^{-\kappa/2}\mathrm{L}_k(\kappa)$ with $\kappa = 2p\tau$, we have $h_0(\kappa) = e^{-\kappa/2}$, $h_1(\kappa) = e^{-\kappa/2}\kappa$, and $h_2(\kappa) = e^{-\kappa/2}(\kappa + \frac{1}{2}\kappa^2)$, so $\det \mathcal{H}_2(\kappa) = h_0(\kappa)h_2(\kappa) - h_1(\kappa)^2 = e^{-\kappa}\kappa(1 - \kappa/2)$. This determinant vanishes both at $\kappa = 0$ ($\tau = 0$, which is included by Equation (5), line 179: $\tau \ge 0$) and at $\kappa = 2$ (e.g. $p > 0$, $\tau = 1/p > 0$), giving $\operatorname{rank} \mathcal{H}_2(\kappa) = 1 < 2$. (Orthogonality of $\mathrm{L}_n(-x)$ against $e^{-x}/x$ implies nonsingularity—full rank $n$—of the shifted Hankel matrix $(\mathcal{H}_n^{(1)}(\kappa))_{i,j} = h_{i+j+1}(\kappa)$ starting at $h_1$ for $\kappa > 0$, rather than the unshifted matrix starting at $h_0$.)
  2. **Discrete time**: The $\tau$-dimensional state-space realization $(F, G, H, J)$ in Equation (9) (lines 254--269) satisfies $J = h_0 = \sqrt{p}^\tau$ and $H F^{k-1} G = h_k$ for $k \ge 1$. Because the unshifted Hankel matrix $\mathcal{H}_n$ includes $h_0 = J$ and $J - H F^{-1} G = \sqrt{p}^{-\tau} \ne 0$, its rank is $\min(n, \tau + 1)$ rather than $\min(n, \tau)$: for $\tau = 1$, $n = 2$, and $0 < p < 1$, $\det \mathcal{H}_2 = -(1 - p) \ne 0$ and $\operatorname{rank} \mathcal{H}_2 = 2 \ne 1$. By contrast, the shifted Hankel matrix $(\mathcal{H}_n^{(1)})_{i,j} = h_{i+j+1}$ starting at $h_1 = H G$ has rank $\min(n, \tau)$.
- **Formalization & Counterexamples** (`Papers/arxiv-2306.11805/MarkovHankel.lean`):
  - `rank_shiftedHankelMatrix_contDelayMarkov` proves $\operatorname{rank} \mathcal{H}_n^{(1)}(\kappa) = n$ for all $\kappa > 0$ and $n \in \mathbb{N}$.
  - `rank_shiftedHankelMatrix_discDelayMarkov` proves $\operatorname{rank} \mathcal{H}_n^{(1)} = \min(n, \tau)$ for all $0 < p < 1$, $\tau \ge 1$, and $n \in \mathbb{N}$.
  - `rank_hankelMatrix_contDelayMarkov_two_zero_counterexample` proves $\det \mathcal{H}_2(0) = 0 \wedge \operatorname{rank} \mathcal{H}_2(0) \ne 2$.
  - `rank_hankelMatrix_contDelayMarkov_two_pos_counterexample` proves $\det \mathcal{H}_2(2) = 0 \wedge \operatorname{rank} \mathcal{H}_2(2) \ne 2$.
  - `rank_hankelMatrix_discDelayMarkov_one_two_counterexample` proves $\det \mathcal{H}_2 = -(1 - p) \wedge \operatorname{rank} \mathcal{H}_2 = 2$ for $\tau = 1$, $n = 2$, and $0 < p < 1$.

### 4. Leading Sign in Continuous-Time Delay Formula (Equation (13) and Section 5)

- **Location**: Section 4, Proposition 4.2, Equation (13) (`closed_delay.tex`, line 334) and Section 5 (`closed_delay.tex`, line 403).
- **Source statement**:
  $$\kappa = -\frac{(m+1)h_{m+1} + (m-1)h_{m-1} - 2mh_m}{h_m}.$$
- **Note**: The paper's own three-term recurrence (15) (`closed_delay.tex`, line 356) states
  $$\mathrm{L}_{m+1}(\kappa) = \frac{1}{m+1}(\kappa + 2m)\mathrm{L}_m(\kappa) - \frac{m-1}{m+1}\mathrm{L}_{m-1}(\kappa).$$
  Multiplying by $(m+1)e^{-\kappa/2}$ yields $(m+1)h_{m+1}(\kappa) + (m-1)h_{m-1}(\kappa) - 2mh_m(\kappa) = +\kappa h_m(\kappa)$. Since $h_m(\kappa) > 0$ and $\kappa > 0$, solving for $\kappa$ produces a **positive** sign:
  $$\kappa = +\frac{(m+1)h_{m+1} + (m-1)h_{m-1} - 2mh_m}{h_m}.$$
  (The author appears to have copied the leading minus sign from Equation (14) on line 340, and used alternating-sign numerical values $h_1 = -0.7318, h_2 = -0.0732, h_3 = 0.1903$ in Section 5.)
- **Formalization** (`Papers/arxiv-2306.11805/MarkovHankel.lean` & `DelayRecovery.lean`):
  - `contDelayMarkov_three_term` proves $(m+1)h_{m+1}(\kappa) + (m-1)h_{m-1}(\kappa) - 2mh_m(\kappa) = \kappa h_m(\kappa)$.
  - `contDelay_kappa_formula`, `contDelay_tau_formula`, and `section_five_example_kappa` prove the repaired positive-sign formula for $\kappa$ and $\tau$.

### 5. Non-Vanishing of $h_m$ in the Closed-Form Delay Expressions (Proposition 4.2, Equations (13) and (14))

- **Location**: Section 3 (Equation (5), line 179) and Section 4, Proposition 4.2 (Equations (13) and (14), lines 328--344, 359--360, 376).
- **Source statement**: Equation (5) permits $\tau \ge 0$, and lines 359--360 and 376 state that all roots of $L_m^{(\tau)}(\xi) = 0$ lie outside $(-1, 1)$ so that $h_m \ne 0$ for every $0 < p < 1$ and $m \ge 1$.
- **Note**:
  1. In continuous time, at $\tau = 0$ ($\kappa = 0$), $h_m(0) = 0$ for all $m \ge 1$, so Equation (13) requires $\tau > 0$ ($\kappa > 0$).
  2. In discrete time, for $\tau = 2$ and $m = 2$, $L_2^{(2)}(\xi) = 1 - 3\xi^2$ vanishes at $\xi = \pm 1/\sqrt{3} \in (-1, 1)$, so $h_2 = 0$ at $p = 1/3 \in (0, 1)$. Thus Equation (14) requires $h_m \ne 0$ (which holds unconditionally for $\tau = 1$ and away from the finite root set of $L_m^{(\tau)}(\sqrt{p}) = 0$ in general), whereas the cleared-denominator identity holds for all $0 < p < 1$.
- **Formalization & Counterexample** (`Papers/arxiv-2306.11805/DelayRecovery.lean`):
  - `contDelay_kappa_formula` and `contDelay_tau_formula` prove Equation (13) for $p > 0, \tau > 0$.
  - `discDelay_tau_linear_identity` proves the cleared-denominator identity for all $0 < p < 1$, `discDelay_tau_formula` proves Equation (14) under $h_m \ne 0$, `discDelay_tau_one_formula` proves Equation (14) unconditionally for $\tau = 1$, and `discDelay_root_in_unit_interval_counterexample` proves $0 < 1/3 < 1 \wedge L_2^{(2)}(\sqrt{1/3}) = 0 \wedge h_2 = 0$.

## Source & Attribution

- **Title**: *Closed-form expressions for the pure time delay in terms of the input and output Laguerre spectra*
- **Author**: Alexander Medvedev (Information Technology, Uppsala University)
- **Copyright**: Copyright (c) 2023 Alexander Medvedev
- **arXiv Identifier & URL**: `arXiv:2306.11805` (`https://arxiv.org/abs/2306.11805`)
- **Compiled Source**: `closed_delay.tex` (lines 1--600)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), `https://creativecommons.org/licenses/by/4.0/` (legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`). The original work is provided without warranties; see the legal code for details.
- **Adaptation & Non-Endorsement Notice**: This directory contains an adapted, AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, lemmas, propositions, and proofs of the source paper. No endorsement by the original author is implied.

## Scope & Upstream Carriers

This formalization covers Sections 2--5 and Appendices A--B of `closed_delay.tex`, building directly on canonical upstream carriers from `Mathlib` and `PaperLib`:

- `Polynomial.genLaguerre` (`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`) and `Polynomial.genLaguerre_mul_succ_of_one_le`, `Polynomial.integral_genLaguerre_mul`, `Polynomial.integrableOn_poly_mul_laguerreWeight` (`PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic`) for generalized Laguerre polynomials, three-term recurrences, and $(0, \infty)$ weighted orthogonality.
- `Matrix.toeplitz` (`PaperLib.Analysis.Toeplitz.Basic`) for finite Toeplitz matrices.
- `Matrix.markovParam` (`PaperLib.Optimization.Control.TransferFunction`) for discrete-time state-space Markov parameters.

### Scope Notes & Source Discrepancies

Five minor mathematical and notational discrepancies in the compiled LaTeX source (`closed_delay.tex`) are amended in the formalization and accompanied by machine-checked counterexamples in `## Formalization Notes`:

1. **Discrete convolution index order (Equation (10))**: Equation (10) writes $\sum_{k=0}^{j-1} h_k u_{j-k} + h_0 u_j$; consistent with Equations (6), (8), and (12), the causal convolution is $\sum_{k=0}^j h_k u_{j-k} = \sum_{k=0}^{j-1} h_{j-k} u_k + h_0 u_j$.
2. **Weighted orthogonality of $\mathrm{L}_n$ (Proposition B.1, Equation (B.1))**: On $(0, \infty)$ with weight $e^{-x}/x$, orthogonality holds for $\mathrm{L}_n(-x) = \mathrm{L}_n(x; -1)$ (for $n, m \ge 1$) with squared norm $\Gamma(n)/n! = 1/n$, rather than for $\mathrm{L}_n(x) = \mathrm{L}_n(-x; -1)$ with squared norm $1/n!$ and $n = 0$ included.
3. **Hankel matrix rank (Proposition 3.1)**: In continuous time, $\det \mathcal{H}_2(\kappa) = e^{-\kappa}\kappa(1 - \kappa/2)$ vanishes at $\kappa = 0$ and $\kappa = 2$ ($\operatorname{rank} \mathcal{H}_2 = 1 < 2$). In discrete time ($0 < p < 1$, $\tau \ge 1$), the unshifted Hankel matrix starting at $h_0 = \sqrt{p}^\tau$ has $\operatorname{rank} \mathcal{H}_n = \min(n, \tau + 1)$ (e.g. $\operatorname{rank} \mathcal{H}_2 = 2 \ne 1$ at $\tau = 1$), whereas the shifted Hankel matrix starting at $h_1$ has $\operatorname{rank} \mathcal{H}_n^{(1)} = \min(n, \tau)$.
4. **Sign in continuous-time delay formula (Equation (13), `closed_delay.tex:334, 403`)**: Solving the paper's own three-term recurrence (15) ($\mathrm{L}_{m+1}(\kappa) = \frac{1}{m+1}(\kappa + 2m)\mathrm{L}_m(\kappa) - \frac{m-1}{m+1}\mathrm{L}_{m-1}(\kappa)$) for $\kappa$ gives $\kappa = +((m+1)h_{m+1} + (m-1)h_{m-1} - 2mh_m)/h_m$, without the inaccurate leading minus sign printed in Equation (13) and Section 5.
5. **Non-vanishing of denominator $h_m$ (Proposition 4.2, Equations (13) and (14))**: In continuous time, $\tau > 0$ ($\kappa > 0$) is required so $h_m(\kappa) > 0$ for $m \ge 1$. In discrete time, $L_2^{(2)}(\sqrt{p}) = 1 - 3p$ vanishes at $p = 1/3 \in (0, 1)$, so $h_m \ne 0$ is included as an explicit hypothesis in Equation (14) (and verified unconditionally for $\tau = 1$), alongside the unconditional cleared-denominator recurrence.

## Module Structure

- `Papers/arxiv-2306.11805.lean`: Root module re-exporting all formalized components.
- `Papers/arxiv-2306.11805/LaguerreDomain.lean`: Continuous and discrete Laguerre shifts $T_c(s), T_d(z)$, Laplace/$Z$/time-domain Laguerre bases, Hardy inner products (Equations (1) and (3)), unimodularity on the imaginary axis and unit circle, $L^2(0, \infty)$ orthonormality, and the finite Parseval energy identity.
- `Papers/arxiv-2306.11805/LaguerrePolynomials.lean`: Associated Laguerre polynomials (Equation (4)), continuous-delay polynomials $\mathrm{L}_m(\xi) = \mathrm{L}_m(-\xi; -1)$, strict positivity on $(0, \infty)$ for $m \ge 1$, three-term recurrence (Equation (15)), amended Proposition B.1 (Equation (B.1)) with counterexamples, and discrete-delay polynomials $L_m^{(\tau)}(\xi)$ with three-term recurrence (Equation (16)).
- `Papers/arxiv-2306.11805/ToeplitzConvolution.lean`: Lower triangular Toeplitz matrix representation $T(U_N)$, recursive inverse $G(U_N) = T^{-1}(U_N)$ (Lemma A.1), and Markov parameter deconvolution (Proposition 4.1, Equation (11)).
- `Papers/arxiv-2306.11805/MarkovHankel.lean`: Continuous and discrete Laguerre-domain Markov parameters (Equations (6) and (8)), discrete Laguerre state-space realization $(F, G, H, J)$ (Equation (9)), $H F^k G = h_{k+1}$ for all $k \ge 0$, and Proposition 3.1 unshifted Hankel counterexamples.
- `Papers/arxiv-2306.11805/HankelRank.lean`: Repaired continuous-time shifted Hankel rank theorem ($\operatorname{rank} \mathcal{H}_n^{(1)}(\kappa) = n$, Proposition 3.1).
- `Papers/arxiv-2306.11805/DiscHankelRank.lean`: Repaired discrete-time shifted Hankel rank theorem ($\operatorname{rank} \mathcal{H}_n^{(1)} = \min(n, \tau)$, Proposition 3.1).
- `Papers/arxiv-2306.11805/DelayRecovery.lean`: Closed-form continuous and discrete delay formulas (Proposition 4.2, Equations (13) and (14)), root counterexample at $p = 1/3$, logarithmic $h_0$ identities, Laguerre-domain causality and additive disturbance invariance, and Section 5 analytical benchmarks.
