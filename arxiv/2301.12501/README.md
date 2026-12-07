# Formalization of "G-fractional diffusion on bounded domains in $\mathbb{R}^d$" (`arXiv:2301.12501v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Strict Ordering of Dirichlet Laplacian Eigenvalues in Dimension $d \ge 2$

- **Source location**: `Angelani_Garra.tex`, Section 2, line 133 (`arXiv:2301.12501v2`):
  > "The eigenvalue problem (2.6) — with boundary conditions (2.4) — is solved by an infinite sequence of pairs $(\lambda_n,\phi_n)$, with $n\geq 1$ ($\lambda_1<\lambda_2 < \dots$) and $\phi_n(\mathbf{r})$ is a sequence of functions that form a complete orthonormal set in $L^2(\Omega)$"
- **Note**: In spatial dimension $d \ge 2$, the Dirichlet Laplacian $-\Delta_D$ on a bounded open domain $\Omega \subset \mathbb{R}^d$ can have eigenvalues of multiplicity greater than $1$, so an orthonormal eigenbasis $(\phi_n)_{n \ge 1}$ of $L^2(\Omega)$ has eigenvalues ordered nondecreasingly ($\lambda_1 \le \lambda_2 \le \cdots$ with $\lambda_n \to +\infty$), rather than strictly increasing ($\lambda_1 < \lambda_2 < \cdots$). In particular, on the planar unit square $\Omega = (0, 1)^2$ (which also appears in Section 4, Figure 1), the orthogonal sine modes $\phi_{1,2}(x_1, x_2) = 2\sin(\pi x_1)\sin(2\pi x_2)$ and $\phi_{2,1}(x_1, x_2) = 2\sin(2\pi x_1)\sin(\pi x_2)$ share the degenerate eigenvalue $\lambda = 5\pi^2$, so no orthonormal $H^1_0(\Omega)$ eigenbasis of $L^2((0, 1)^2)$ can have strictly increasing eigenvalues.
- **Counterexample (`Papers/arxiv_2301_12501/DirichletEvolution.lean`)**:
  `Papers.arxiv_2301_12501.not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare` proves
  $$\neg\,\exists (\text{basis} : \text{HilbertBasis }\mathbb{N}\;\mathbb{R}\;L^2((0, 1)^2))\,(\kappa : \mathbb{N} \to \mathbb{R}),\; \text{IsDirichletLaplacianEigenbasis basis }\kappa \;\wedge\; \text{StrictMono }\kappa.$$
- **Sharp formulation**: Ordering the Dirichlet eigenvalues nondecreasingly (`Monotone κ` with `0 < κ 0` and `Tendsto κ atTop atTop`, as in `Papers.arxiv_2301_12501.exists_nat_isDirichletLaplacianEigenbasis_monotone`) and stating the spectral propagator, evolution, survival probability, and first-passage time series over arbitrary weak $H^1_0(\Omega)$ Dirichlet eigenbases `IsDirichletLaplacianEigenbasis basis κ` (without assuming distinct eigenvalues) preserves every result in Sections 2–5 unconditionally.

## Source & Attribution

- **Title**: *G-fractional diffusion on bounded domains in $\mathbb{R}^d$*
- **Author(s)**: L. Angelani, R. Garra
- **Copyright**: Copyright © 2023 L. Angelani, R. Garra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12501 (`arXiv:2301.12501v2`; *Fractal Fract.* 2023, 7, 235)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results in Sections 2–5 of `arXiv:2301.12501v2` on
bounded open domains $\Omega \subseteq \mathbb{R}^{d+1}$ ($d \in \mathbb{N}$, so spatial dimension
$d + 1 \ge 1$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (General $g$-fractional Dirichlet problem)**: Admissible time-scale functions $g$
  ($g(0) = 0$, $g \in C([0, \infty)) \cap C^1((0, \infty))$, $g'(t) > 0$ for $t > 0$), weak
  $H^1_0(\Omega)$ Dirichlet Laplacian eigenbases, basis-independence of the Mittag-Leffler modal
  propagator, canonical $L^2(\Omega)$ Dirichlet evolution $u(\cdot, t)$, initial condition
  $u(\cdot, 0) = u_0$, instantaneous $H^1_0(\Omega)$ absorbing-boundary regularity for $t > 0$,
  separated-variables temporal eigen-equation, weak $H^1_0(\Omega)$ variational PDE for
  arbitrary $u_0 \in L^2(\Omega)$, and strong $L^2(\Omega)$ operator PDE
  $({}^C\partial_{0^+}^{\alpha, g} u)(\cdot, t) = D\,\Delta_{D,2} u(\cdot, t)$ for
  $u_0 \in \mathrm{dom}(\Delta_{D,2})$.
- **Section 3 (Survival probability, FPTD, and MFPT)**: Spatial mode integrals $\Phi_n$,
  unconditional series for $\mathbb{P}(t) = \int_\Omega u(x, t)\,dx$, asymptotic absorption
  $\lim_{t \to \infty} \mathbb{P}(t) = 0$ when $g(t) \to +\infty$, term-by-term differentiability
  and exact modal series for $\varphi(t) = -\mathbb{P}'(t)$, long-time asymptotic scaling
  $\varphi(t) \sim -(D\Gamma(-\alpha))^{-1} g'(t) g(t)^{-(\alpha + 1)} \sum_n u_{0, n}\Phi_n / \lambda_n$,
  general finite/divergent MFPT criteria, and the exact power-law threshold $\beta > 1/\alpha$
  for $g(t) = (\max(t, 0))^\beta$ (including divergence in the classical Caputo case $\beta = 1$).
- **Section 4 (Rectangular domains & 2D Erdélyi–Kober example)**: Separable product sine
  eigenbasis and eigenvalues $\lambda_n = \sum_{i=1}^{d+1} \pi^2 (n_i + 1)^2 / L_i^2$ on
  $\Omega = \prod_{i=1}^{d+1} (0, L_i)$, closed-form product evaluation of $\Phi_n$ (vanishing
  whenever any frequency $n_i + 1$ is even), point-source series (Eq. (4.8)), point-source
  survival probability and its exact negative time derivative yielding the odd-mode FPTD series
  (`rectBoxPointFptd`, Eq. (4.11)), unconditional multi-dimensional summability, principal-mode
  positivity of the asymptotic FPTD prefactor $S$, and the exact power-law decay exponent
  $\delta = 1 + 2\alpha$ ($\delta > 2 \iff \alpha > 1/2$) for the 2D unit-square Erdélyi–Kober
  process $g(t) = t^2$.
- **Section 5 (Fractional Dodson diffusion & bounded scales)**: Fractional Dodson derivative
  ${}^C(e^{\beta t}\partial_t)^\alpha$ for $g(t) = (1 - e^{-\beta t}) / \beta$, classical
  Dodson limit $e^{\beta t} f'(t)$ as $\alpha \to 1^-$, $d$-dimensional fractional Dodson
  Dirichlet evolution, strong $L^2(\Omega)$ convergence to the frozen stationary limit
  $u_{\mathrm{st.}}$ for any bounded scale $\lim_{t \to \infty} g(t) = g_\infty \in (0, \infty)$,
  convergence $\mathbb{P}(t) \to \mathbb{P}_\infty$, non-vanishing of $\lim_{t \to \infty}\mathbb{P}(t)$
  and defective cumulative absorption $\mathbb{P}(0) - \mathbb{P}_\infty$ when $\mathbb{P}_\infty \ne 0$,
  divergence of $\int_0^\infty \mathbb{P}(t)\,dt$, and a strictly positive $\mathbb{P}_\infty$
  witness on a rectangular box.

Note on localized point sources: in Section 4 (Eqs. (4.6)–(4.8)), the paper formally expands the
distributional Dirac initial datum $u_0(\mathbf{r}) = \delta(\mathbf{r} - \mathbf{r}_0)$ in the
sine eigenbasis to obtain `rectBoxPointEvolution` (Eq. (4.8)), whose formal spatial integral
`rectBoxPointSurvivalProb` differentiates term-by-term (`neg_deriv_rectBoxPointSurvivalProb_eq_rectBoxPointFptd`)
to yield the odd-mode FPTD series `rectBoxPointFptd` (Eq. (4.11)), proven unconditionally
convergent in all dimensions $d + 1 \ge 1$, while the general evolution $u(\cdot, t)$ is formulated
for $u_0 \in L^2(\Omega)$ (and $u_0 \in \mathrm{dom}(\Delta_{D,2})$ for the strong operator
equation).

## Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Eqs. (2.1)–(2.10)) | [`Papers/arxiv_2301_12501/Defs.lean`](Papers/arxiv_2301_12501/Defs.lean) | `IsAdmissibleScale`, `modalGFractionalPropagator`, `modalGFractionalPropagator_reindex` |
| Section 2 (Eqs. (2.1)–(2.10)) | [`Papers/arxiv_2301_12501/DirichletEvolution.lean`](Papers/arxiv_2301_12501/DirichletEvolution.lean) | `IsDirichletLaplacianEigenbasis`, `dirichletGFractionalEvolution`, `exists_w1p0_dirichletGFractionalEvolution`, `scaleCaputoDeriv_modal_eigenmode`, `scaleCaputoDeriv_inner_dirichletGFractionalEvolution`, `scaleCaputoDeriv_dirichletGFractionalEvolution`, `not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare` |
| Section 3 (Eqs. (3.1)–(3.10)) | [`Papers/arxiv_2301_12501/FirstPassage.lean`](Papers/arxiv_2301_12501/FirstPassage.lean) | `modeIntegral`, `survivalProb`, `tendsto_survivalProb_zero_atTop`, `fptd`, `mfpt`, `hasDerivAt_survivalProb`, `fptd_eq_tsum`, `tendsto_fptd_div_atTop`, `integrableOn_mul_fptd_Ioi_of_tail`, `not_integrableOn_mul_fptd_Ioi_of_liminf_pos`, `integrableOn_mul_fptd_max_rpow_iff`, `not_integrableOn_mul_fptd_max_one`, `integrableOn_mul_fptd_Ioc`, `integrableOn_mul_fptd_Ioi`, `tendsto_sq_mul_fptd_zero_atTop` |
| Section 4 (Eqs. (4.1)–(4.11), Fig. 1) | [`Papers/arxiv_2301_12501/RectangularDomain.lean`](Papers/arxiv_2301_12501/RectangularDomain.lean) | `rectBox`, `rectBoxEigenvalue`, `rectBoxEigenbasis`, `hasSum_dirichletGFractionalEvolution_rectBox`, `modeIntegral_rectBoxEigenbasis`, `rectBoxPointEvolution`, `rectBoxPointSurvivalProb`, `neg_deriv_rectBoxPointSurvivalProb_eq_rectBoxPointFptd`, `fptd_rectBox_eq_odd_tsum`, `rectBoxPointFptd`, `summable_rectBoxPointFptd_series`, `rectBox_principal_asymptotic_coeff_pos`, `erdelyiKoberSquareFptd`, `tendsto_erdelyiKoberSquareFptd_mul_rpow_atTop` |
| Section 5 (Eqs. (5.1)–(5.10)) | [`Papers/arxiv_2301_12501/FractionalDodson.lean`](Papers/arxiv_2301_12501/FractionalDodson.lean) | `dodsonScale`, `fractionalDodsonDeriv`, `tendsto_fractionalDodsonDeriv_nhdsLT_one`, `dodsonDirichletEvolution`, `stationaryLimitEvolution`, `tendsto_dirichletGFractionalEvolution_boundedScale_atTop`, `asymptoticSurvivalProb`, `tendsto_survivalProb_boundedScale_atTop`, `not_tendsto_survivalProb_zero_of_asymptoticSurvivalProb_ne_zero`, `tendsto_integral_fptd_Icc_atTop`, `not_integrableOn_survivalProb_Ioi_of_asymptoticSurvivalProb_ne_zero`, `asymptoticSurvivalProb_rectBox_principal_pos` |
| Reusable Scale Calculus | `PaperLib/Analysis/FractionalCalculus/ScaleCaputo.lean` | `MeasureTheory.scaleRiemannLiouvilleIntegral`, `MeasureTheory.scaleCaputoDeriv`, `MeasureTheory.scaleCaputoDeriv_mittagLefflerOne_rpow`, `MeasureTheory.tendsto_scaleCaputoDeriv_nhdsLT_one`, `Real.tendsto_sq_mul_mittagLeffler_self_neg_atTop` |
