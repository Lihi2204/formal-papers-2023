# Geometry Preserving Numerical Methods for Physical Systems with Finite-Dimensional Lie Algebras

Lean 4 formalization of the mathematical definitions, constructions, propositions, theorems, and examples in L. Blanco, F. Jiménez Alburquerque, J. de Lucas, and C. Sardón, *"Geometry preserving numerical methods for physical systems with finite-dimensional Lie algebras"* (`arXiv:2308.00820v2`).

## Formalization Notes

The following typographical and indexing discrepancies appear in the compiled LaTeX source `name.tex` of `arXiv:2308.00820v2`. Each discrepancy is paired with a compiling counterexample and an amended statement in [`ErrataCounterexamples.lean`](Papers/arxiv_2308_00820/ErrataCounterexamples.lean).

1. **Section 2.2.1 (`name.tex`, lines 603 and 628) — Flow $\Phi_2$ and group action for $\dot{x} = b_1(t) x$, $\dot{y} = b_2(t) y^k$ ($k \neq 1$)**:
   - **Note**: The display formula at line 603 prints
     $$\Phi_2(t, x, y) = \left(x e^t, [y^{1-k} + (1-k)t]^{1/(k-1)}\right)$$
     and equation (2.15) (line 628) prints exponent $1/(k-1)$ instead of $1/(1-k)$. For $X_2 = y^k \partial_y$, the first coordinate $x$ is constant ($\dot{x} = 0$, not $x e^t$), and integrating $\dot{y} = y^k$ yields $y(t)^{1-k} - y(0)^{1-k} = (1-k)t$, which inverts with exponent $1/(1-k)$ rather than $1/(k-1)$ (and preserves sign for odd $k$).
   - **Formalization**: Disproved at $k = 3$, $(x, y) = (1, 1/2)$, $t = 1$ and $(1, -1)$ at $t = 0$ in `erratum1_counterexample`, and repaired in `erratum1_repair` (and `planarPowerFlow2` / `planarPowerAction` in [`PlanarStrataAndLongTerm.lean`](Papers/arxiv_2308_00820/PlanarStrataAndLongTerm.lean)).

2. **Section 2.2.1 (`name.tex`, line 646) and Section 6 (`name.tex`, line 1566) — Induced ODE on the abelian diagonal Lie algebra**:
   - **Note**: For $Y(t) = \exp(\Lambda(t))$ with $\Lambda(t) = \mathrm{diag}(\lambda_1(t), \lambda_2(t))$ solving $\dot{Y} = \mathrm{diag}(b_1(t), b_2(t)) Y$, lines 646 and 1566 print the linear homogeneous ODE $\dot{\Lambda} = \mathrm{diag}(b_1(t), b_2(t)) \Lambda$ instead of the inhomogeneous ODE $\dot{\Lambda} = \mathrm{diag}(b_1(t), b_2(t))$. Because $\Lambda$ and $\mathrm{diag}(b_1, b_2)$ commute, $\frac{d}{dt}\exp(\Lambda(t)) = \dot{\Lambda}(t)\exp(\Lambda(t))$, so $\dot{\Lambda}(t) = \mathrm{diag}(b_1(t), b_2(t))$ (with $\Lambda(0) = 0$).
   - **Formalization**: Disproved for $b_1(t) = b_2(t) = 1$, $\Lambda(0) = 0$ in `erratum2_counterexample`, and repaired in `erratum2_repair`.

3. **Section 3 (`name.tex`, lines 841–842) — Nested integration variable in $H_2(t)$**:
   - **Note**: In the Magnus expansion display following equation (3.10), the second term of $H_2(t)$ prints
     $$\frac{1}{4} \int_0^t \left[ \int_0^{\xi_1} \left[ \int_0^{\xi_1} A(\xi_2)\,d\xi_2, A(\xi_1) \right] d\xi_2, A(\xi_1) \right] d\xi_1,$$
     reusing the outer integration variable $\xi_2$ as the dummy variable and upper limit of the innermost integral instead of
     $$\frac{1}{4} \int_0^t \left[ \int_0^{\xi_1} \left[ \int_0^{\xi_2} A(\xi_3)\,d\xi_3, A(\xi_2) \right] d\xi_2, A(\xi_1) \right] d\xi_1.$$
   - **Formalization**: Disproved on $A(t) = J_1 + t J_2 \in \mathfrak{so}(3)$ at $t = 1$ in `erratum3_counterexample`, and repaired in `erratum3_repair` (and `magnus_H2_eq` in [`GeometricIntegrators.lean`](Papers/arxiv_2308_00820/GeometricIntegrators.lean)).

4. **Section 4 (`name.tex`, Algorithm 1, lines 969 and 973–974) and Section 5.1 (`name.tex`, Step 7, line 1414) — Incremental versus cumulative group action update**:
   - **Note**: Algorithm 1 computes the cumulative group approximation $Y_{k+1} = e^{\Omega_k} Y_k$ and then updates the manifold point via $x_{k+1} = \varphi(Y_{k+1}, x_k)$ (and indexes the loop from $k = 1$ to $\mathcal{N} - 1$), applying the cumulative element $Y_{k+1}$ to the running state $x_k$ instead of applying the single-step increment $e^{\Omega_k}$ via $x_{k+1} = \varphi(e^{\Omega_k}, x_k)$ (equivalently $x_{k+1} = \varphi(Y_{k+1}, x_0)$). Similarly, line 1414 writes $Y(0) = Y_k$ instead of $Y(t_k) = Y_k$ (or local $Y(0) = I$ for the step increment).
   - **Formalization**: Disproved on the scalar linear system $\dot{x} = x$, $x_0 = 1$ (where cumulative updates yield $x_2 = e^3 \neq e^2$ at $h = 1$ and diverge as $e^{(N+1)/2} \to \infty$ as $h = 1/N \to 0$) in `erratum4_counterexample`, and repaired in `erratum4_repair` (and `automorphicStateRollout` in [`GeometricIntegrators.lean`](Papers/arxiv_2308_00820/GeometricIntegrators.lean)).

5. **Section 5.1 (`name.tex`, lines 1277, 1318, and 1356–1386) — Cayley–Klein opposite structure constants, generator signs, and $\lambda_2$ matrix entry**:
   - **Note**:
     1. Line 1277 prints $[M_{J_{12}}, M_{P_1}] = M_{P_2}$ and $[M_{J_{12}}, M_{P_2}] = -\kappa_2 M_{P_1}$ for $M_\alpha = -P_\alpha$, omitting the sign reversals required by opposite structure constants relative to equation (5.1).
     2. Lines 1318 and 1356–1361 identify $\exp(\lambda_1 M_{P_1})\exp(\lambda_2 M_{P_2})\exp(\lambda_3 M_{J_{12}})$ with equation (5.4), reversing the signs of $(\lambda_1, \lambda_2, \lambda_3)$ because $M_\alpha = -P_\alpha$.
     3. Lines 1371–1377 recover $\lambda_2$ from matrix entry $g_{13}$ (row 1, column 3) rather than $g_{31}$ (row 3, column 1, which equals $\mathrm{S}_{\kappa_1\kappa_2}(-\lambda_2)$ in the product matrix).
   - **Formalization**: All three items are disproved at $\kappa_1 = \kappa_2 = 1$ in `erratum5_counterexample` and repaired in `erratum5_repair` (and `ckStep2_generators_and_decomposition` / `ckStep4_coords_and_action` in [`CayleyKleinIntegration.lean`](Papers/arxiv_2308_00820/CayleyKleinIntegration.lean)).

## Source & Attribution

- **Title**: *Geometry preserving numerical methods for physical systems with finite-dimensional Lie algebras*
- **Author(s)**: L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón
- **Copyright**: Copyright © 2023 L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00820 (`arXiv:2308.00820v2`); DOI: https://doi.org/10.1007/s00332-023-10000-8; J Nonlinear Sci 34, 26 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (comprising the Lean modules and companion `README.md`) is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, propositions, theorems, and examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- Every mathematical result in Sections 2 through 6 of `name.tex` is formalized in `namespace Papers.arxiv_2308_00820`. Minor typographical discrepancies in intermediate display formulas are documented with compiling counterexamples and repairs in `## Formalization Notes`. Empirical floating-point tables (`datos/*.csv`) and plotted convergence curves in Sections 5.2 and 6 are represented analytically by their exact discrete recurrences, invariant-conservation theorems, and $O(h^4)$ error bounds.

## Module Map

- [`Papers/arxiv_2308_00820.lean`](Papers/arxiv_2308_00820/): Root umbrella importing all submodules below.
- [`LieSystemsAndAutomorphic.lean`](Papers/arxiv_2308_00820/LieSystemsAndAutomorphic.lean): Section 2 — right-invariant vector fields, canonical coordinates of the second kind, Vessiot–Guldberg Lie algebras, superposition rules, first integrals, the Riccati equation ($\mathfrak{sl}(2, \mathbb{R})$ VG algebra and three-solution cross-ratio superposition rule), the Abel equation non-Lie-system counterexample, the Bernoulli equation and three-copy diagonal system, automorphic Lie systems, right-translation invariance, action reduction, matrix automorphic systems, and the seven-step reduction method.
- [`GeometricIntegrators.lean`](Papers/arxiv_2308_00820/GeometricIntegrators.lean): Sections 3 and 4 — local truncation error and maximum-norm global error, Magnus's 1954 differential equation and Bernoulli series, explicit Magnus expansion terms $H_0, H_1, H_2$, recentering recursion, second- and fourth-order Magnus methods, general $s$-stage Runge–Kutta–Munthe-Kaas (RKMK) methods, fourth-order classical RKMK4 and second-order midpoint RK2, Lie group permanence, manifold orbit and invariant permanence, and $O(h^2)$ / $O(h^4)$ convergence theorems.
- [`CayleyKleinIntegration.lean`](Papers/arxiv_2308_00820/CayleyKleinIntegration.lean): Section 5 — two-parameter Cayley–Klein Lie algebras $\mathfrak{so}_{\kappa_1,\kappa_2}(3)$ and Lie groups $\mathrm{SO}_{\kappa_1,\kappa_2}(3)$, $\kappa$-trigonometric functions, homogeneous spaces $\mathbf{S}^2_{[\kappa_1],\kappa_2} = \mathrm{SO}_{\kappa_1,\kappa_2}(3)/\mathrm{SO}_{\kappa_2}(2)$, ambient quadrics $\Sigma_{\boldsymbol{\kappa}}$, geodesic parallel and polar charts, classification of the nine Cayley–Klein geometries, seven-step reduction and second-kind coordinate inversion for the curved-space Lie system, exact conservation of $I(x_0, x_1, x_2) = x_0^2 + \kappa_1 x_1^2 + \kappa_1\kappa_2 x_2^2$, and the $(\kappa_1, \kappa_2) = (0.8, -0.5)$ benchmark on $[3, 4]$ with $I = 1.4$ and $O(h^4)$ convergence.
- [`PlanarStrataAndLongTerm.lean`](Papers/arxiv_2308_00820/PlanarStrataAndLongTerm.lean): Section 2.2.1 and Section 6 — planar power-law Lie system ($\dot{x} = b_1 x$, $\dot{y} = b_2 y^k$, $k$ odd) with its nine-stratum generalized distribution, nonlinear planar circular Lie system ($\dot{x} = b_1 y + b_2(x^2 + y^2 - 1)x$, $\dot{y} = -b_1 x + b_2(x^2 + y^2 - 1)y$) with its four-stratum distribution, positive diagonal group $G_2 = (\mathbb{R}_{>0})^2$ flows and local actions, global existence versus finite-time blowup characterization, exact stratum preservation under Magnus and RKMK integrators, and unit-circle escape of explicit Euler and RK4 methods from $(0, 1)$.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2308_00820/ErrataCounterexamples.lean): Compiling counterexamples and repairs for the five formula discrepancies in `arXiv:2308.00820`.
