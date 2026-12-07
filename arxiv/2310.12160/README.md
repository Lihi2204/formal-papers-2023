# On geometric interpretation of Euler's substitutions (`arXiv:2310.12160v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Jan L. Cieśliński and Maciej Jurgielewicz, *On geometric interpretation of Euler's substitutions* (`arXiv:2310.12160v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Missing coefficient $a$ in the numerator of $y$ in Eq. `(xy gen)` (Section 3.4, `CJ-Euler-substitutions-arxiv.tex`, line 304)**:
   - **Printed statement**: Equation `(xy gen)` writes
     $$y = \frac{- y_0 t^2 + (2 x_0 + b) t - a y_0}{t^2 - a}.$$
   - **Mathematical resolution**: Solving the preceding linear system (lines 296–300)
     $$t (y + y_0) = a (x + x_0) + b, \qquad y - y_0 = t (x - x_0)$$
     for $t^2 \neq a$ gives
     $$y = \frac{- y_0 t^2 + (2 a x_0 + b) t - a y_0}{t^2 - a},$$
     with $(2 a x_0 + b) t$ in place of $(2 x_0 + b) t$. (When $a = 1$ the two expressions agree, whereas for $a \neq 1$ and $x_0 t \neq 0$ the printed expression leaves the curve $Q_{abc}$ and violates the secant-line equation $y - y_0 = t(x - x_0)$.)
   - **Formalization**: `Papers.arxiv_2310_12160.generalPencilY` uses the exact formula with $(2 a x_0 + b) t$, and `Papers.arxiv_2310_12160.paper_xy_gen_y_formula_counterexample` (`GeneralPencil.lean`) verifies on the non-degenerate hyperbola $y^2 = 2 x^2 - 1$ ($a = 2, b = 0, c = -1$) with base point $P_0 = (1, 1) \in Q_{abc}$ and slope $t = 3$ that the printed formula yields $y = -5/7$, failing both $(x(t), y(t)) \in Q_{abc}$ and $y(t) - y_0 = t(x(t) - x_0)$, whereas `generalPencilY` yields $y = 1/7$ and satisfies both.

2. **Missing factor $b$ in the $\tau$-reparameterization formula for $x$ (Section 4.2, `CJ-Euler-substitutions-arxiv.tex`, line 476)**:
   - **Printed statement**: Under $\tau = 2 t \sqrt{a} - b$, line 476 writes
     $$x = - \frac{1}{4 a} \left(\tau + \frac{\Delta}{\tau} + 2\right).$$
   - **Mathematical resolution**: Substituting $t = (\tau + b) / (2 \sqrt{a})$ into the first Euler substitution $x = (t^2 - c)/(b - 2 t \sqrt{a})$ and using $\Delta = b^2 - 4 a c$ yields
     $$x = - \frac{1}{4 a} \left(\tau + \frac{\Delta}{\tau} + 2 b\right),$$
     with $+ 2 b$ in place of $+ 2$. (When $b = 1$ the two expressions agree, whereas for $b \neq 1$ the printed formula omits the horizontal shift $-b/(2a)$.)
   - **Formalization**: `Papers.arxiv_2310_12160.tauEulerX` uses the exact formula with $+ 2 b$, and `Papers.arxiv_2310_12160.paper_tau_euler_x_counterexample` (`ClassicalEuler.lean`) verifies on the non-degenerate hyperbola $y^2 = x^2 + 4 x + 3$ ($a = 1, b = 4, c = 3, \Delta = 4$) at $\tau = 2$ ($t = 3$) that the printed formula yields $x = -3/2$ (for which $a x^2 + b x + c = -3/4 < 0$, outside $Q_{abc}$), whereas `tauEulerX` yields $x = -3$, lies on $Q_{abc}$, and agrees with `firstEulerX 1 4 3 1 3`.

## Source & Attribution

- **Title**: *On geometric interpretation of Euler's substitutions*
- **Author(s)**: Jan L. Cieśliński, Maciej Jurgielewicz
- **Copyright**: Copyright © 2023 Jan L. Cieśliński, Maciej Jurgielewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12160 (`arXiv:2310.12160v1`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Map

The formalization models irrational integrals $\int R(x, \sqrt{a x^2 + b x + c})\,dx$ via bivariate polynomial quotients $P(x, y)/Q(x, y)$ (`MvPolynomial (Fin 2) ℝ`) over the quadratic curve $Q_{abc} = \{(x, y) \in \mathbb{R}^2 \mid y^2 = a x^2 + b x + c\}$, reducing them via `intervalIntegral` change of variables to univariate rational functions in `RatFunc ℝ`:

1. **[`ConicGeometry.lean`](Papers/arxiv_2310_12160/ConicGeometry.lean)** (Sections 3.1–3.3 and Section 4):
   - Completing-the-square canonical forms `quadraticPoly_eq_vertex_form`, `elliptic_canonical_form`, and `hyperbolic_canonical_form` in terms of $p = -b/(2a)$ and $q = -\Delta/(4a)$ ($\Delta = b^2 - 4ac$).
   - Geometric classification of $Q_{abc}$ across elliptic ($a < 0$), parabolic ($a = 0, b \neq 0$), and hyperbolic ($a > 0$) regimes (`conicCurve_eq_empty_of_neg_of_discrim_neg`, `conicCurve_eq_singleton_of_neg_of_discrim_zero`, `conicCurve_ellipse_characterization`, `conicCurve_parabola_iff`, `conicCurve_hyperbola_vertical_of_pos_of_discrim_neg`, `conicCurve_pair_lines_of_pos_of_discrim_zero`, `conicCurve_hyperbola_horizontal_of_pos_of_discrim_pos`).
   - Characteristic points $V_{1,2} = (0, \pm\sqrt{c})$, $R_{1,2} = (x_{1,2}, 0)$, and $M_{1,2} = (p, \pm\sqrt{q})$ on $Q_{abc}$, including global and branchwise vertical extremality (`verticalExtrema_ellipse_bounds`, `verticalExtrema_hyperbola_bounds`).

2. **[`RationalReduction.lean`](Papers/arxiv_2310_12160/RationalReduction.lean)** (Section 1 and Section 2.4):
   - Real evaluation `bivariateRatEval`, reduced-denominator well-definedness `ratFuncDefinedAt` and evaluation `ratFuncEval` on `RatFunc ℝ`, and algebraic substitution `bivariateRatCompose`.
   - General change-of-variables reduction `intervalIntegral_sqrt_quadratic_eq_ratFunc` (and lower-branch counterpart `intervalIntegral_sqrt_quadratic_eq_ratFunc_of_nonpos`) transforming $\int_{x(t_0)}^{x(t_1)} R(x, \sqrt{a x^2 + b x + c})\,dx$ into $\int_{t_0}^{t_1} \tilde{R}(t)\,dt$.
   - The degenerate $\Delta = 0$ reduction `bivariateRatEval_sqrt_eq_ratFunc_of_discrim_zero`.

3. **[`GeneralPencil.lean`](Papers/arxiv_2310_12160/GeneralPencil.lean)** (Section 3.4):
   - The secant-line rational parameterization `(generalPencilX, generalPencilY)` through any base point $P_0 = (x_0, y_0) \in Q_{abc}$, unique solution of the linear incidence system (`generalPencil_system_unique`), curve membership (`generalPencil_mem_conicCurve_and_line`), and rational recovery on non-degenerate conics (`generalPencil_of_mem_conicCurve_ne`).
   - Corollary `cor_infinite_euler_like_substitutions`: infinitude of admissible base coordinates $x_0$ on every non-degenerate conic $Q_{abc}$ and rational integral reduction for each choice.
   - Asymptotic limit `generalPencil_tendsto_firstEuler` sending $x_0 \to +\infty$ with fixed $y$-intercept $s$ to the first Euler substitution.

4. **[`ClassicalEuler.lean`](Papers/arxiv_2310_12160/ClassicalEuler.lean)** (Sections 2.1–2.4, 3.4, 4, and 4.2):
   - First, second, and third Euler substitutions (`firstEulerX`/`Y`, `secondEulerX`/`Y`, `thirdEulerX`/`Y`), their inverses, exact specialization from `generalPencil` at $P_0 = V_{1,2}$ and $P_0 = R_{1,2}$ (`secondEuler_eq_generalPencil`, `thirdEuler_eq_generalPencil`), and integral reductions (`integral_firstEuler_eq_ratFunc`, `integral_secondEuler_eq_ratFunc`, `integral_thirdEuler_eq_ratFunc`).
   - Leonhard Euler's original two substitutions (`eulerOriginalModifiedX`/`Y`, `eulerOriginalModified_eq_firstEuler`, `pos_c_of_pos_of_discrim_neg`).
   - The $\tau = 2 t \sqrt{a} - b$ reparameterization (`tauEulerX`/`Y`, `tauEuler_eq_firstEuler`, `tauEuler_mem_conicCurve_and_asymptote`).

5. **[`FourthEulerAndTrig.lean`](Papers/arxiv_2310_12160/FourthEulerAndTrig.lean)** (Section 4.1 and Section 5):
   - The fourth Euler substitution `(fourthEulerX, fourthEulerY)` anchored at the vertical vertices $M_{1,2} = (p, \pm\sqrt{q})$, specialization from `generalPencil` (`fourthEuler_eq_generalPencil`), curve membership and inverse (`fourthEuler_mem_conicCurve_and_inverse`), integral reduction (`integral_fourthEuler_eq_ratFunc`), and complementarity on ellipses and vertical hyperbolas (`fourthEuler_complementarity`).
   - Normalized conic coordinates $(\xi, \eta)$ satisfying $\eta^2 = (\mathrm{sgn}\,a)\,\xi^2 + \mathrm{sgn}\,q$ (`mem_conicCurve_iff_norm_sign_eq`), the four sign regimes, Weierstrass half-angle rational reductions $t = \tan(\theta/2)$ and $t = \tanh(\theta/2)$ (`integral_bivariateRatEval_cos_sin_eq_ratFunc`, `integral_bivariateRatEval_sinh_cosh_eq_ratFunc`), and coincidence with the fourth Euler substitution (`weierstrassHyp_eq_fourthEuler`).

## Scope & Formalization Notes

- **Axioms**: Every theorem in `Papers.arxiv_2310_12160` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies**: Two algebraic typos in `arXiv:2310.12160v1` (a missing coefficient $a$ in Eq. `(xy gen)` for $y$ and a missing factor $b$ in the $\tau$-parameterization formula for $x$) are corrected in the main definitions and accompanied by explicit counterexamples in `## Formalization Notes`.
