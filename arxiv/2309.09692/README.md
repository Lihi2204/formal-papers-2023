# Formalization of `arXiv:2309.09692v1` (`arXiv:2309.09692v1`)

This directory contains a complete Lean 4 formalization of Tomi Saleva and Jukka Tuomela,
*A Method for Finding Exact Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian
Coordinates* (`arXiv:2309.09692v1` / `arXiv:2309.09692v1`, DOI `10.1007/s00021-023-00835-2`).

All definitions, theorems, lemmas, and explicit 2D and 3D exact solution families are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor local discrepancies
in intermediate ODE reductions in Sections 4.2.2, 4.2.3, and 5.4 Eq. (5.9) (none affecting the
downstream exact flow solutions) are documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes). Numerical trajectory plots (Figures 1--3) are illustrative graphics and
carry no separate theorem obligations.

## Source & Attribution

- **Title**: *A Method for Finding Exact Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates*
- **Author(s)**: Tomi Saleva, Jukka Tuomela
- **Copyright**: Copyright © 2023 Tomi Saleva, Jukka Tuomela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.09692 (`arXiv:2309.09692v1`, recorded unversioned in `NOTICE`, corresponding to `arXiv:2309.09692v1`); DOI: https://doi.org/10.1007/s00021-023-00835-2; *Journal of Mathematical Fluid Mechanics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2309_09692.lean`](Papers/arxiv_2309_09692/) — Umbrella module re-exporting the
  full formalization under `namespace Papers.arxiv_2309_09692`.
- [`Defs.lean`](Papers/arxiv_2309_09692/Defs.lean) — Section 2.1--2.3 definitions and shared calculus API: spatial partial
  derivatives (`partialDeriv`), gradients (`spatialGrad`), divergence (`spatialDiv`), Jacobians
  (`jacobianMatrix`), matrix and spatial minors $p_{ij}, p_{ijk}, g_{ij}, g_{ijk}$ (Eqs. (2.1)--
  (2.2)), column Wronskians $Q_{ij}$ and cross-gradients $G_{ij}$ (Eq. (2.3)), anti-CR pairs
  (`IsAntiCRPair`, `IsAntiCRPair3D`), momentum and vorticity balance predicates, Cauchy invariants
  (Eqs. (2.6)--(2.11)), and separation-of-variables expansions (Eqs. (2.12)--(2.13)).
- [`LagrangianModel.lean`](Papers/arxiv_2309_09692/LagrangianModel.lean) — Section 2.2--2.3 core theory: linear Eulerian
  velocity recovery $u = A' A^{-1} x$, algebraic Boussinesq vorticity reductions and density
  recovery formulas ($\rho = g\hat{\rho}/\overline{\rho}$ and $\rho = g\ln\hat{\rho}$),
  **Theorem 2.1** (`theorem_2_1_2D`, `theorem_2_1_3D`), Cauchy--Binet determinant expansions
  (Eq. (2.12)), separated Cauchy invariant expansions (Eq. (2.13)), and **Lemma 2.2**
  (`lemma_2_2_item1_2D`, `lemma_2_2_item1_3D`, `lemma_2_2_item2_2D`, `lemma_2_2_item2_3D`,
  `lemma_2_2_item3_3D`, and `lemma_2_2_item3_2D_no_nontrivial_rotation`).
- [`MomentumCurl.lean`](Papers/arxiv_2309_09692/MomentumCurl.lean) — Section 2.2 direct spatial-curl derivations
  (Eqs. (2.6b)--(2.9)): 3D and 2D spatial curl operators (`spatialCurl3D`, `spatialCurl2D`),
  curl-of-gradient vanishing, curl of $d\varphi^T \varphi''$, and direct derivations of Eq. (2.8)
  and Eq. (2.9) from `SatisfiesLagrangianMomentum` (Eq. (2.6b)) and
  `SatisfiesStandardBoussinesqMomentum` (Eq. (2.7)).
- [`ColumnarFlows.lean`](Papers/arxiv_2309_09692/ColumnarFlows.lean) — Section 3 columnar flows (Eqs. (3.1)--(3.6)):
  3D columnar flows with $\rho = \rho(z_3)$, extended 3D columnar flows with $\rho = c_0 z_3$,
  the vertical perturbation ODE $a f'' - (a'' + c_0) f = 0$ and reduced Sturm--Liouville ODE
  $y'' + q y = 0$, two-mode superposition, Yakubovich--Shrira stably stratified special case
  (Eq. (3.2)), unstratified case ($c_0 = 0$), and 2D columnar flows in $2 \times 4$ separated form
  (Eq. (3.6)).
- [`TwoDimSolutions.lean`](Papers/arxiv_2309_09692/TwoDimSolutions.lean) — Section 4 two-dimensional exact solutions:
  - Section 4.1 ($m = 2$, Eq. (4.1)): upper-triangular ($a_{21} = 0$) and rotated subcases,
    including explicit Eulerian density and velocity formulas.
  - Section 4.2.1 ($m = 4$, Case 1): anti-CR minor relations, Wronskian system, first-order ODE
    system and equilibrium, Gerstner-type exact 2D Euler--Boussinesq solution (Eq. (4.2)),
    stability polynomial $q(y) = y^8 - 12 y^4 + 3$, pressure gradient formula, and free-boundary
    determinant factorization.
  - Section 4.2.2 ($m = 4$, Case 2): rational ODE counterexample and $k_1 = 0$ repair (see
    [Formalization Notes](#formalization-notes)), plus direct verification of the explicit power-law solution.
  - Section 4.2.3 ($m = 4$, Case 3): $\ell$-elimination with sign-error counterexample and repair
    (see [Formalization Notes](#formalization-notes)), fractional-power ODE, and direct verification of the explicit
    solution.
  - Section 4.2.4 ($m = 4$, Case 4): general underdetermined solution identities.
- [`TwoDimAnalysis.lean`](Papers/arxiv_2309_09692/TwoDimAnalysis.lean) — Section 4.2 ODE, Jacobian, and free-boundary
  bridges: Case 1 ODE-to-Wronskian derivative vanishing, 5x5 equilibrium Jacobian calculation and
  proof of 1 zero + 4 purely imaginary eigenvalues for $c_0 < 0, \alpha < c_1 < 1$, harmonic
  extraction of $G^T \beta' = 0$ from Eq. (4.3) (`gerstner_freeBoundary_obstruction`), and Case 2
  / Case 3 Wronskian-to-ODE derivations.
- [`ThreeDimM3.lean`](Papers/arxiv_2309_09692/ThreeDimM3.lean) — Section 5.1 ($m = 3$): QR decomposition $A = R B$,
  angular velocity vector $w$, 3D Cauchy invariant expansion (Eq. (5.1)), vertical-axis rotation
  (Eq. (5.2)), Subcases 5.1a--5.1b ODE reductions, and the $3 \times 5$ columnar extension.
- [`ThreeDimM5.lean`](Papers/arxiv_2309_09692/ThreeDimM5.lean) — Section 5.2 ($m = 5$ and $m = 7$): lifted $3 \times 5$
  families with $\rho = r(z_3)$ (including `separatedCauchy3D_matrix3D5Toju1_eq`), columnar
  elliptic/hyperbolic/parabolic $3 \times 5$ exact solutions (Eqs. (5.3)--(5.5)), and general
  $3 \times 7$ columnar extensions.
- [`ThreeDimM6.lean`](Papers/arxiv_2309_09692/ThreeDimM6.lean) — Sections 5.3--5.4 ($m = 6$, Cases 1 and 2): Case 1 volume
  constraint (Eq. (5.6)) and simplest periodic exact solution (Eq. (5.7), with constant Jacobian
  determinant $-2(f^2_{100} + f^2_{010} (f^1)'(z_3))$); Case 2 system (Eq. (5.8)), exact 3D
  Euler--Boussinesq solution theorem, positive-derivative Eq. (5.9) reduction, unnumbered quadratic
  log-derivative equation for $\ell_1'/\ell_1$, and Eq. (5.11) trigonometric $\ell_3$ solution.
- [`ThreeDimM6Analysis.lean`](Papers/arxiv_2309_09692/ThreeDimM6Analysis.lean) — Sections 5.3--5.4 general families and
  global solution: general Section 5.3 $h^1, h^2, h^3$ expansion and multi-parameter $k_1 = 0$
  periodic exact solution family (`isEulerBoussinesqSolution3D_generalPeriodicMatrix3D6Case1`);
  Section 5.4 Eq. (5.9) negative-derivative counterexample and signed repair for $\ell_3' \ne 0$
  (see [Formalization Notes](#formalization-notes)); Eq. (5.10) explicit reconstruction; and
  global stably stratified 3D Euler--Boussinesq solution combining Eqs. (5.10)--(5.11)
  (`globalL3Solution_eq_5_10_global_solution`, `exists_global_solution_3D6Case2`).

## Main Results Correspondence

| Paper Reference | Lean Declaration (`Papers.arxiv_2309_09692.*`) |
| --- | --- |
| Eqs. (2.6b)--(2.9) | `spatialCurl3D_lagrangianMomentum_eq`, `vorticityLHS3D_eq_zero_of_satisfiesLagrangianMomentum`, `vorticityLHS3D_eq_zero_of_satisfiesStandardBoussinesqMomentum`, `vorticityLHS2D_eq_zero_of_satisfiesStandardBoussinesqMomentum` |
| Theorem 2.1 (`\label{yleinen}`, 2D & 3D) | `theorem_2_1_2D`, `theorem_2_1_3D` |
| Eqs. (2.12)--(2.13) | `det_jacobianMatrix_separatedFlow_2D`, `det_jacobianMatrix_separatedFlow_3D`, `cauchyInvariant2D_separatedFlow`, `cauchyInvariant3D_separatedFlow` |
| Lemma 2.2 (`\label{properties}`, Items 1--3) | `lemma_2_2_item1_2D`, `lemma_2_2_item1_3D`, `lemma_2_2_item2_2D`, `lemma_2_2_item2_3D`, `lemma_2_2_item3_3D`, `lemma_2_2_item3_2D_no_nontrivial_rotation` |
| Section 3, Eqs. (3.1)--(3.6) | `isEulerBoussinesqSolution3D_columnarFlow3D_of_verticalDensity`, `vorticityLHS3D_extendedColumnarFlow3D_superposition`, `satisfiesColumnarVerticalODE_yakubovichShrira`, `isEulerBoussinesqSolution2D_columnarMatrix2D` |
| Section 4.1, Eq. (4.1) | `eulerianVelocityMatrix_twoByTwoUpperMatrix`, `eulerianVelocityMatrix_twoByTwoRotatedMatrix` |
| Section 4.2.1, Eqs. (4.2)--(4.3) & linearization | `case1_ode_implies_wronskian_deriv_zero`, `isEulerBoussinesqSolution2D_gerstnerMatrix2D`, `jacobianMatrix_case1ODEField_equilibrium`, `case1EquilibriumJacobian_eigenvalues_purely_imaginary`, `gerstner_freeBoundary_obstruction` |
| Sections 4.2.2--4.2.4 | `case2_ode_implies_wronskian_deriv_zero`, `vorticityLHS2D_explicitMatrix2DCase2`, `case3_ode_implies_cauchy_deriv_zero`, `vorticityLHS2D_explicitMatrix2DCase3`, `case4_ode_solution_identities` |
| Section 5.1, Eqs. (5.1)--(5.2) | `separatedCauchy3D_qrMatrix3D_eq`, `separatedCauchy3D_subcase51a_const`, `separatedCauchy3D_subcase51b_const`, `isEulerBoussinesqSolution3D_columnarQRMatrix3D5` |
| Section 5.2, Eqs. (5.3)--(5.5) & $m = 7$ | `separatedCauchy3D_matrix3D5Toju1_eq`, `isEulerBoussinesqSolution3D_matrix3D5Elliptic`, `isEulerBoussinesqSolution3D_matrix3D5Hyperbolic`, `isEulerBoussinesqSolution3D_matrix3D5Parabolic`, `isEulerBoussinesqSolution3D_extendMatrix3D7` |
| Section 5.3, Eqs. (5.6)--(5.7) & general $k_1 = 0$ family | `separatedDet3D_matrix3D6Case1`, `separatedCauchy3D_matrix3D6Case1_components`, `isEulerBoussinesqSolution3D_generalPeriodicMatrix3D6Case1`, `isEulerBoussinesqSolution3D_periodicMatrix3D6Case1` |
| Section 5.4, Eqs. (5.8)--(5.11) | `isEulerBoussinesqSolution3D_matrix3D6Case2`, `eq_5_9_neg_deriv_counterexample`, `ode_a3_iff_deriv_sqrt_abs_ne_zero`, `eq_5_10_satisfiesSystem3D6Case2`, `globalL3Solution_eq_5_10_global_solution`, `exists_global_solution_3D6Case2` |

## Formalization Notes

This document records factual mathematical discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2309.09692v1` / `arXiv:2309.09692v1`, Tomi Saleva
and Jukka Tuomela, *A Method for Finding Exact Solutions to the 2D and 3D Euler--Boussinesq
Equations in Lagrangian Coordinates*, DOI `10.1007/s00021-023-00835-2`). All three items are minor
local discrepancies in intermediate ODE reductions that do not affect the downstream explicit exact
solutions of the 2D and 3D Euler--Boussinesq equations.

### 1. Section 4.2.2 (2D, $m = 4$, Case 2): Additive constant $k_1$ in the rational ODE solution

- **Source location**: `main.tex:648-656` (`arXiv:2309.09692v1`).
- **Source statement**: For the ODE system $\ell' = (c_0 / 2) y \ell$,
  $y' = (k_0 \sqrt{y} + c_0 y^3) / (10 y)$ with $k_0 = 0$, the paper prints the explicit solution
  $\ell(t) = k_3 / (c_0 t + k_2)^5$, $y(t) = k_1 - 10 / (k_2 + c_0 t)$.
- **Discrepancy**: For $k_1 \ne 0$ and $c_0 \ne 0$, the printed pair fails both ODEs: it satisfies
  $\ell' = (c_0 / 2)(y - k_1)\ell$ and $y' = (c_0 / 10)(y - k_1)^2$ rather than
  $\ell' = (c_0 / 2) y \ell$ and $y' = (c_0 y^3) / (10 y)$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2309_09692.case2_rational_ode_counterexample` (in
    `Papers/arxiv_2309_09692/TwoDimSolutions.lean`), exhibiting $c_0 = 1, k_1 = 1, k_2 = 0, k_3 = 1$
    at $t = 1$.
  - Shifted identity and sharp repair ($k_1 = 0$):
    `Papers.arxiv_2309_09692.case2_rational_ode_solution` and
    `Papers.arxiv_2309_09692.case2_rational_ode_solution_k1_zero`.
  - Downstream impact: Because $b_{11} = y'$ is independent of $k_1$, the resulting explicit
    $2 \times 4$ matrix solution at `main.tex:660-667` is unaffected and is verified directly in
    `Papers.arxiv_2309_09692.separatedDet2D_explicitMatrix2DCase2` and
    `Papers.arxiv_2309_09692.vorticityLHS2D_explicitMatrix2DCase2`.

### 2. Section 4.2.3 (2D, $m = 4$, Case 3): Sign of the $c_2 b_{13}^3$ term after eliminating $\ell$

- **Source location**: `main.tex:688-695` (`arXiv:2309.09692v1`).
- **Source statement**: From $\ell' = k_0 / b_{13}^2$ and
  $b_{13}' = (c_2 \ell - c_1) b_{13}^4 / (4 k_0)$, the paper eliminates $\ell$ to write
  $4 b_{13} b_{13}'' - 16 (b_{13}')^2 + c_2 b_{13}^3 = 0$.
- **Discrepancy**: Differentiating $b_{13}'$ and substituting $\ell' = k_0 / b_{13}^2$ yields a
  minus sign on the cubic term, $4 b_{13} b_{13}'' - 16 (b_{13}')^2 - c_2 b_{13}^3 = 0$; the
  printed $+ c_2 b_{13}^3$ sign corresponds to $\ell' = -k_0 / b_{13}^2$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2309_09692.case3_ell_elimination_sign_counterexample` (in
    `Papers/arxiv_2309_09692/TwoDimSolutions.lean`), exhibiting the smooth exact solution
    $b_{13}(t) = -40 t^{-2}$, $\ell(t) = t^5 / 8000$ of the first-order system on $(0, \infty)$
    with $k_0 = 1, c_1 = 0, c_2 = 1$, which satisfies the repaired ODE and violates the printed
    $+ c_2 b_{13}^3$ equation at $t = 1$.
  - Sharp repair: `Papers.arxiv_2309_09692.case3_ell_elimination` proves both sign branches.
  - Downstream impact: The explicit power-law solution at `main.tex:697-703` sets $c_2 = 0$, where
    the $\pm c_2 b_{13}^3$ term vanishes; it is verified directly in
    `Papers.arxiv_2309_09692.case3_power_ode_solution`,
    `Papers.arxiv_2309_09692.separatedDet2D_explicitMatrix2DCase3`, and
    `Papers.arxiv_2309_09692.vorticityLHS2D_explicitMatrix2DCase3`.

### 3. Section 5.4 (3D, $m = 6$, Case 2): Sign of Eq. (5.9) when $\ell_3' < 0$

- **Source location**: `main.tex:1010, 1017-1020` (`arXiv:2309.09692v1`).
- **Source statement**: From the fifth equation of Eq. (5.8),
  $\ell_3'' a_3 + 2 \ell_3' a_3' + c_2 - c_1 \ell_3 = 0$, the paper states Eq. (5.9) for all
  $\ell_3' \ne 0$:
  $a_3 = \bigl(k_0 + \int \frac{c_1 \ell_3 - c_2}{2\sqrt{\lvert\ell_3'\rvert}}\,dt\bigr) / \sqrt{\lvert\ell_3'\rvert}$,
  i.e. $(\sqrt{\lvert\ell_3'\rvert}\, a_3)' = (c_1 \ell_3 - c_2) / (2 \sqrt{\lvert\ell_3'\rvert})$.
- **Discrepancy**: On intervals where $\ell_3'(t) > 0$, $(\sqrt{\lvert\ell_3'\rvert}\, a_3)' =
  (\ell_3'' a_3 + 2 \ell_3' a_3') / (2 \sqrt{\lvert\ell_3'\rvert})$, matching Eq. (5.9). On
  intervals where $\ell_3'(t) < 0$, $\lvert\ell_3'\rvert = -\ell_3'$ introduces an overall minus
  sign: $(\sqrt{\lvert\ell_3'\rvert}\, a_3)' = -(\ell_3'' a_3 + 2 \ell_3' a_3') /
  (2 \sqrt{\lvert\ell_3'\rvert})$, so Eq. (5.8) is equivalent to
  $(\sqrt{\lvert\ell_3'\rvert}\, a_3)' = \operatorname{sgn}(\ell_3') (c_1 \ell_3 - c_2) /
  (2 \sqrt{\lvert\ell_3'\rvert})$ rather than the unsigned integrand in Eq. (5.9).
- **Formalization**:
  - Counterexample: `Papers.arxiv_2309_09692.eq_5_9_neg_deriv_counterexample` (in
    `Papers/arxiv_2309_09692/ThreeDimM6Analysis.lean`), exhibiting $\ell_3(t) = -t$,
    $a_3(t) = -t$, $c_1 = 0$, $c_2 = 2$, where $\ell_3'(t) = -1 \ne 0$ satisfies the differentiated
    literal Eq. (5.9) while giving $\ell_3'' a_3 + 2 \ell_3' a_3' + c_2 - c_1 \ell_3 = 4 \ne 0$.
  - Sharp repair (all $\ell_3'(t) \ne 0$):
    `Papers.arxiv_2309_09692.ode_a3_iff_deriv_sqrt_abs_of_neg` and
    `Papers.arxiv_2309_09692.ode_a3_iff_deriv_sqrt_abs_ne_zero` (together with the $\ell_3' > 0$
    case `Papers.arxiv_2309_09692.ode_a3_iff_deriv_sqrt`).
  - Downstream impact: The global stably stratified solution in Eqs. (5.10)--(5.11)
    (`main.tex:1035-1040`) sets $a_3 = 1$ directly in Eq. (5.8) without invoking Eq. (5.9), and is
    verified globally in `Papers.arxiv_2309_09692.globalL3Solution_eq_5_10_global_solution` and
    `Papers.arxiv_2309_09692.exists_global_solution_3D6Case2`.
