# Hanging Cables and Spider Threads (`arXiv:2302.09054v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled mathematical statements and proofs in Christoph Börgers, *Hanging cables and spider threads* (`arXiv:2302.09054v1`, compiled source `hanging_chains.tex`) hold as stated.

## Source & Attribution

- **Title**: *Hanging cables and spider threads*
- **Author(s)**: Christoph Börgers
- **Copyright**: Copyright © 2023 Christoph Börgers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09054 (`arXiv:2302.09054v1`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, derivations, and propositions in Christoph Börgers, *Hanging cables and spider threads* (`arXiv:2302.09054v1`, compiled source `hanging_chains.tex`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven assumptions. (Numerical MATLAB plots and iteration counts in Section 4.7 and the open questions explicitly left unproved in Section 5.2 are outside the proved mathematical claims.)

## Formalized Content

1. **`Papers/arxiv_2302_09054/NewtonConvex.lean`** — *Scalar Newton iteration for twice-differentiable convex functions*:
   - Defines scalar Newton steps (`newtonStep`) and iterates (`newtonIter`).
   - Proves strict tangent-line lower bounds via Cauchy's mean value theorem (`tangent_lt_of_convex_left`, `tangent_lt_of_convex_right`).
   - Establishes global monotone convergence of Newton's method for right-sided initial guesses above a simple root (`tendsto_newtonIter_of_convex_right`), left-sided initial guesses (`tendsto_newtonIter_of_convex_left`), and inflection-point initial guesses for decreasing functions that are strictly convex on $(-\infty, x_0)$ (`tendsto_newtonIter_of_convex_inflection`).

2. **`Papers/arxiv_2302_09054/SymmetricCatenary.lean`** — *Inelastic cable with endpoints at equal height* (Section 2, `\ref{sec:catenary}`):
   - Derives the tangent slope relation (`force_balance_tan`), minimal tension at the lowest point (`tension_ge_min`, `force_balance_tan_of_mem_Ico`), and the second-order catenary ODE from static force balance and arc length (`catenary_ode_of_arcLength_integral`).
   - Defines `catenaryCurve`, verifies its derivatives, arc-length slope integral equation (`catenaryCurve_satisfies_arcLength_integral`), and differential equation, and proves uniqueness of the second-order initial value problem (`eq_catenaryCurve_of_ode`).
   - Characterizes symmetric endpoint placement (`symmetric_catenary_params`), computes the exact arc length (`catenaryCurve_arcLength`), proves existence and uniqueness of the positive shape parameter $\lambda$ and dimensionless parameter $\xi = (B - A) / (2\lambda)$, and proves strictly decreasing convergence of Newton's method starting from $\sqrt{6 L / (B - A)}$ (`existsUnique_pos_xiResidual`, `existsUnique_pos_symmetric_lambda`, `tendsto_newtonIter_xiResidual`).
   - Establishes unique existence of the complete parameter triple $(\lambda, x_{\min}, y_{\min})$ (`existsUnique_symmetric_catenary`, concrete witness `symmetric_catenary_witness`) and the taut-cable asymptotics $\xi(L) \to 0^+$, $\lambda(L) \to +\infty$, $T_{\min}(L) \to +\infty$ as $L \to (B - A)^+$ (`tendsto_symmetric_xi_and_lambda_as_length_tendsto_span`).

3. **`Papers/arxiv_2302_09054/AsymmetricCatenary.lean`** — *Inelastic cable with endpoints at different heights* (Sections 3.1–3.6, `\ref{sec:different_heights}`):
   - Establishes equivalence between the asymmetric boundary/length conditions and the coupled hyperbolic system (`asymmetric_catenary_system_iff`).
   - Proves the algebraic decoupling eliminating $x_{\min}$ to yield the scalar equation for $\lambda$ (`decouple_cosh_sinh_sq`, `asymmetric_lambda_eq_of_coupled`, `asymmetric_lambda_sinh_iff`), along with existence/uniqueness of $\lambda > 0$ and monotone Newton convergence (`existsUnique_pos_asymmetric_lambda`, `tendsto_newtonIter_asymmetric_xi`).
   - Analyzes $g(x) = \cosh((B - x)/\lambda) - \cosh((A - x)/\lambda) - (K - H)/\lambda$ (`horizontalShiftFn`), proving strict antitonicity, asymptotic limits $\pm\infty$, unique root $x_{\min} \le (A + B)/2$, strict convexity on $(-\infty, (A + B)/2)$, and convergence of Newton's method from the midpoint $(A + B)/2$ (`strictAnti_horizontalShiftFn`, `existsUnique_horizontalShiftFn_root`, `horizontalShiftFn_root_le_midpoint`, `second_deriv_horizontalShiftFn_pos`, `tendsto_newtonIter_horizontalShiftFn`).
   - Establishes unique existence of $(\lambda, x_{\min}, y_{\min})$ (`existsUnique_asymmetric_catenary`), the midpoint bound for $H \le K$ (`asymmetric_catenary_xMin_le_midpoint`), an explicit sagging example with $x_{\min} < A$ (`exists_asymmetric_catenary_xMin_lt_left`), a concrete Figure 6 witness (`asymmetric_catenary_fig6_witness`), and the taut-cable limit $\xi(L) \to 0^+$ and $\lambda(L) \to +\infty$ as $L \to \sqrt{(B - A)^2 + (K - H)^2}^+$ (`tendsto_asymmetric_xi_and_lambda_as_length_tendsto_dist`, `tendsto_asymmetric_lambda_as_length_tendsto_dist`).

4. **`Papers/arxiv_2302_09054/CatenaryGeometry.lean`** — *Arc-length parametrization, segment force balance, and non-catenary scaling* (Sections 1, 2.5, 2.6, and 3.7):
   - Formalizes the arc-length parametrization of the inelastic catenary (`arcLengthOfX`, `sMin`, `inelasticXOfS`, `inelasticYOfS`, `arcLengthOfX_eq_integral`, `inelasticXOfS_arcLengthOfX`, `arcLengthOfX_inelasticXOfS`, `cosh_arsinh_eq_sqrt`, `catenaryCurve_inelasticXOfS`) and identifies it with the $\gamma = 0$ elastic catenary (`elasticX_zero_eq_inelasticXOfS`, `elasticY_zero_eq_inelasticYOfS`).
   - Proves horizontal and vertical force balance on an arbitrary segment $[x_1, x_2]$ of a catenary (Section 2.5 Afterthought 1, `catenaryCurve_segment_force_balance`).
   - Proves that differently scaled hyperbolic cosines (such as $y = \cosh(2x)$ in Section 1 and weighted catenaries in Section 2.6) cannot represent hanging cables (`not_catenaryCurve_of_ne_scale`, `cosh_two_mul_not_catenaryCurve`, `not_neg_catenaryCurve_of_ne_scale`), and verifies the inverted catenary arch ODE (`second_deriv_neg_catenaryCurve`).

5. **`Papers/arxiv_2302_09054/ElasticCatenary.lean`** — *Elastic cable discrete spring-mass model, explicit parametrization, and boundary system* (Sections 4.1–4.3, 4.5–4.6, `\ref{sec:elastic}`):
   - Formalizes Hooke's law, compliance, series compliance addition $c = c_1 + c_2$ (`series_compliance_add`), the dimensionless elasticity parameter $\gamma = q \rho L g$ (`elasticDimensionlessParam`), and total discrete string mass and compliance (`discrete_string_total_mass_and_compliance`).
   - Formalizes the discrete string of $N + 1$ mass points connected by $N$ linear springs, proves equivalence between discrete static force balance and the finite-difference equilibrium equations (`discrete_vertical_force_balance_iff`, `discrete_horizontal_force_balance_iff`), and provides a non-degenerate discrete witness (`discrete_force_balance_witness`).
   - Defines the explicit unstretched-arc-length parametrization (`elasticX`, `elasticY`), computes its derivatives and stretch factor $R(s) > 1$ (`elasticStretch_eq`, `elasticStretch_gt_one`), verifies that it solves both the integrated and differentiated continuum equilibrium equations (`elastic_satisfies_hori_integrated`, `elastic_satisfies_verti_integrated`, `deriv_elastic_hori_ode`, `deriv_elastic_verti_ode`), proves convergence to the inelastic catenary as $\gamma \to 0$ or $q \to 0$ (`tendsto_elasticX_zero_compliance`, `tendsto_elasticY_zero_compliance`), and derives the boundary-value equations for $(\lambda, s_{\min}, x_{\min}, y_{\min})$ (`elastic_left_endpoint_iff`, `elastic_boundary_system_iff`).

6. **`Papers/arxiv_2302_09054/ElasticCatenaryODE.lean`** — *Derivation and uniqueness of the elastic catenary from continuum equilibrium ODEs* (Sections 4.4–4.5):
   - Derives the stretch identity $R(s) - 1 = \sqrt{\mu^2 + ((\gamma / L)(s - s_{\min}))^2}$ (`elastic_stretch_sub_one_eq`) and the explicit first-order differential equations (\ref{eq:dxds})–(\ref{eq:dyds}) (`elastic_deriv_eq_of_integrated_ode`).
   - Proves uniqueness of `(elasticX, elasticY)` for both the integrated first-order system (`eq_elasticX_elasticY_of_integrated_ode`) and the second-order continuum equilibrium ODEs (`eq_elasticX_elasticY_of_second_order_ode`), together with an unconditional non-vacuity witness (`elastic_ode_witness`).

## Minor LaTeX Typographical Notes

1. **Subscript typo in the arc-length difference equation (`hanging_chains.tex`, line 474)**:
   In Section 3.2, the LaTeX source writes `x_{\rm xmin}` instead of `x_{\rm min}` in $\frac{B - x_{\rm min}}{\lambda}$ and $\frac{A - x_{\rm min}}{\lambda}$.
2. **Omitted function name in limit (`hanging_chains.tex`, line 522)**:
   In Proposition 2(a), the LaTeX source writes `\lim_{x \rightarrow -\infty} = \infty` omitting `g(x)`.
3. **Duplicate LaTeX `\label` (`hanging_chains.tex`, lines 971 and 976)**:
   In Section 4.6, both the formula for $x_{\min}$ and the formula for $y_{\min}$ carry .
