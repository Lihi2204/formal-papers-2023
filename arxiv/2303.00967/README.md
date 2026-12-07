# Stability Switching in Lotka–Volterra and Ricker-Type Predator–Prey Systems (`arXiv:2303.00967v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical results in Shamika P. Kekulthotuwage Don, Kevin Burrage, Kate J. Helmstedt, and Pamela M. Burrage, *"Stability switching in Lotka–Volterra and Ricker–type predator–prey systems with arbitrary step size"* (`arXiv:2303.00967v1`).

## Formalization Notes

Four minor statement discrepancies in `arXiv:2303.00967v1` were identified and resolved during formalization, with compiling counterexamples in [`ParameterSwitching.lean`](Papers/arxiv_2303_00967/ParameterSwitching.lean) and exact repaired characterizations in [`DiscreteStability.lean`](Papers/arxiv_2303_00967/DiscreteStability.lean) and [`ParameterSwitching.lean`](Papers/arxiv_2303_00967/ParameterSwitching.lean):

1. **Swapped saddle-point parameter comparisons at $E_2 = (K, 0)$ for $\theta < 0$ (Section 3, p. 6, items (i)–(ii), and Table 1, p. 7)**:
   - For $\theta < 0$, the discrete Ricker-type Jacobian at $E_2$ has eigenvalues $1 - hr$ and $1 + h(e^\theta - 1)$, whereas the discrete Lotka–Volterra Jacobian has eigenvalues $1 - hr$ and $1 + h\theta$. Consequently, the order between $\frac{2}{r}$ and the second stability threshold is governed by $1 - e^\theta \lessgtr r$ (i.e., $\theta \gtrless \ln(1 - r)$ when $r < 1$) for the discrete Ricker-type map, and by $\theta \lessgtr -r$ for the discrete Lotka–Volterra map. In Section 3 (p. 6) and Table 1 (p. 7), these two threshold conditions were swapped between the two models.
   - Compiling counterexamples are formalized in `erratum_eq2_ricker_saddle_counterexample` (`(r, K, α, γ, c, h) = (1/2, 1, 2/5, 1, 7/5, 7/2)`, where $\theta = -1 < -r = -1/2$ and $E_2$ is a saddle for the discrete Ricker-type map) and `erratum_eq2_lv_saddle_counterexample` (`(r, K, α, γ, c, h) = (1/2, 1, 1, 1, 7/5, 9/2)`, where $\theta = -2/5 > \ln(1 - 1/2)$ and $E_2$ is a saddle for the discrete Lotka–Volterra map). The exact biconditional characterizations are proved in `isPlanarSaddleFixedPt_discreteRickerMap_eq2_of_neg` and `isPlanarSaddleFixedPt_discreteLVMap_eq2_of_neg`.

2. **Sign guard in Table 1 for discrete Ricker-type saddle at $E_2 = (K, 0)$ when $\theta > 0$ (Table 1, p. 7)**:
   - Table 1 lists $h < \left\{\frac{2}{r}, \frac{2}{1 - e^\theta}\right\}$ for a discrete Ricker-type saddle at $E_2$ when $\theta > 0$. Since $\theta > 0$ implies $1 - e^\theta < 0$ and hence $\frac{2}{1 - e^\theta} < 0$, the condition $h < \min\!\left(\frac{2}{r}, \frac{2}{1 - e^\theta}\right)$ cannot hold for any positive step size $h > 0$. Because $1 + h(e^\theta - 1) > 1$ automatically holds for all $h > 0$ when $\theta > 0$, $E_2$ is a saddle for $h > 0$ and $\theta > 0$ if and only if $h < \frac{2}{r}$ (`isPlanarSaddleFixedPt_discreteRickerMap_eq2_of_pos`).

3. **Reciprocal step-size bound at $E_3$ in the repeated-root case $T = 4\theta$ (Section 3, p. 6, item (i), and Table 1, p. 7)**:
   - When $\theta > 0$ and $T = 4\theta$, the continuous-time Jacobian at $E_3$ has repeated eigenvalue $\lambda_1 = \lambda_2 = -T/2$, so $|1 + h\lambda_j| < 1$ holds for $h > 0$ if and only if $h < \frac{4}{T} = \frac{1}{\theta}$, rather than $h < \frac{T}{4}$.
   - A compiling counterexample is formalized in `erratum_eq3_repeated_root_counterexample` (`(r, K, α, γ, c, h) = (4/3, 1, 1, 1, 3/4, 1)`, where $\theta = 1/4 > 0$, $T = 1 = 4\theta$, and $E_3$ is asymptotically stable at $h = 1$ even though $h \not< T/4 = 1/4$), and the exact bound is proved in `isPlanarAttractingFixedPt_discreteRickerMap_eq3_iff` and `isPlanarAttractingFixedPt_discreteLVMap_eq3_iff`.

4. **Arithmetic evaluation at $\alpha = 0.04$ and missing $1/K$ factor in stability boundary captions (Section 4, pp. 8–9, Figures 2 and 3)**:
   - In Section 4 (p. 8), for $\alpha = 0.04$, $\gamma = 0.01$, $K = 2500$, and $c = 0.2$, the text writes $\theta = \alpha\gamma K - c = \frac{1}{20}$, whereas $\alpha\gamma K - c = 1 - 0.2 = \frac{4}{5}$ (the subsequent equilibrium coordinates $E_3 = (500, 10)$ and stability conclusion $h = 1 < \frac{1}{\theta}$ remain valid; formalized in `alpha_stable_attracting`).
   - In the captions of Figures 2 and 3 (Section 4, p. 9), the upper stability boundary $\theta = \beta K - c = \frac{1}{h}$ (with $\beta = \alpha\gamma$) is written as $\beta = \frac{c}{K} + \frac{1}{h}$, omitting the factor $1/K$ present in the plotted curves ($\beta = 4.8 \times 10^{-4}$ at $c = 0.2, K = 2500, h = 1$). The exact equivalence $h < \frac{1}{\theta} \iff \beta < \frac{c}{K} + \frac{1}{hK}$ is proved in `inv_stabilityThreshold_gt_iff_beta_lt`.

## Source & Attribution

- **Title**: *Stability switching in Lotka–Volterra and Ricker–type predator–prey systems with arbitrary step size*
- **Author(s)**: Shamika P. Kekulthotuwage Don, Kevin Burrage, Kate J. Helmstedt, Pamela M. Burrage
- **Copyright**: Copyright © 2023 Shamika P. Kekulthotuwage Don, Kevin Burrage, Kate J. Helmstedt, Pamela M. Burrage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00967 (`arXiv:2303.00967v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations are contained inside `namespace Papers.arxiv_2303_00967` and are proved unconditionally under standard Lean axioms without custom axioms or `sorry`:

1. **[`ModelsAndEquilibria.lean`](Papers/arxiv_2303_00967/ModelsAndEquilibria.lean)** (Section 1, Section 2, and Section 3 matrix identities):
   - Defines the per-capita growth/predation rates $X(N, P)$ and $Y(N, P)$, the unit-step and arbitrary-step discrete Ricker-type maps, the arbitrary-step discrete Lotka–Volterra map, and the continuous-time Ricker-type and logistic Lotka–Volterra ODE vector fields.
   - Proves the forward-Euler correspondence between discrete and continuous systems, characterizes the shared equilibrium set $\{E_1, E_2, E_3\}$, characterizes positivity of the interior coexistence equilibrium $E_3$ via $\theta = \alpha\gamma K - c > 0$, and establishes Fréchet differentiability and explicit $2 \times 2$ Jacobian matrices for all four systems.
2. **[`ContinuousStability.lean`](Papers/arxiv_2303_00967/ContinuousStability.lean)** (Section 2 and Table 1 continuous columns):
   - Evaluates the continuous-time Jacobians and complex eigenvalue spectra at $E_1 = (0, 0)$, $E_2 = (K, 0)$, and $E_3$.
   - Establishes local asymptotic stability (`ODE.IsLocallyAsymptoticallyStable`), saddle instability (`¬ ODE.IsLyapunovStable`), non-hyperbolicity at $\theta = 0$, and the oscillatory spiral frequency bound $\omega = \frac{1}{2}\sqrt{T(4\theta - T)} \le \theta$ attained at $T = 2\theta$.
3. **[`DiscreteStability.lean`](Papers/arxiv_2303_00967/DiscreteStability.lean)** (Section 3 and Table 1 discrete columns):
   - Proves the forward-Euler eigenvalue correspondence $\mu = 1 + h\lambda$ and bridges planar Jacobian spectral attractiveness (`Dynamics.IsPlanarAttractingFixedPt`) to topological local asymptotic stability (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`).
   - Proves complete step-size characterizations of attracting, saddle, repelling, and non-hyperbolic behavior at $E_1$, $E_2$, and $E_3$ for both discrete systems across all parameter regimes in Table 1.
4. **[`ParameterSwitching.lean`](Papers/arxiv_2303_00967/ParameterSwitching.lean)** (Section 4 parameter regimes and formalization notes resolutions):
   - Formalizes the stability region boundaries $\beta = c/K$ and $\beta = c/K + 1/(hK)$ in $(\beta, h)$ and $(\beta, c)$ parameter space, step-size monotonicity of the convergence window, all exact parameter specializations in Section 4, and compiling counterexamples for the four statement discrepancies documented in `## Formalization Notes`.

Numerical time-series trajectory plots in Section 4 (`Figures 1–5`) are illustrative simulations rather than formal theorems; all analytical formulas, parameter-space boundaries, and stability classifications in Section 4 are formalized.
