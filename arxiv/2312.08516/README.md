# A Shooting-Newton Procedure for Solving Fractional Terminal Value Problems

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, theorems, discretization
identities, and analytical benchmark problems in Luigi Brugnano, Gianmarco Gurioli, and Felice
Iavernaro, *"A shooting-Newton procedure for solving fractional terminal value problems"*,
`arXiv:2312.08516v5` (*Applied Mathematics and Computations* 489 (2025) 129164).

## Formalization Notes

Source audited: Luigi Brugnano, Gianmarco Gurioli, and Felice Iavernaro, *"A shooting-Newton
procedure for solving fractional terminal value problems"*, `arXiv:2312.08516v5`
(`ShootingNewton5.tex`), verified under standard Lean axioms.

All numbered theorems, definitions, and analytical benchmark formulas in Sections 1–4 hold as
stated. Only the two typographical discrepancies in unnumbered displayed equations noted below were
encountered during formalization; each is accompanied by a formal counterexample on canonical
carriers satisfying all standing assumptions alongside the intended identity.

### 1. Subinterval Summation Index in the Memory-Term Displays $G_{n-1}^\alpha(c, \rho_\ell)$

- **Source location**: `ShootingNewton5.tex`
  (`arXiv:2312.08516v5`), Section 3.1, unnumbered displays at lines 534–535 (graded mesh) and lines
  546–547 (uniform mesh), paired with the subinterval memory-term decomposition (lines 538–541).
- **Note**: In the graded-mesh memory display
  $$G_{n-1}^\alpha(c, \rho_\ell) = \rho_\ell + \frac{1}{\Gamma(\alpha)} \sum_{\nu=1}^{n-1}
    h_\nu^\alpha \int_0^1 \left(\frac{r^{n-\nu}-1}{r-1} + c r^{n-\nu} - \tau\right)^{\alpha-1}
    f(y_n(\tau h_n, \rho_\ell))\,\mathrm{d}\tau$$
  and the corresponding constant-stepsize display ($h = T / N$, line 547), the vector field inside
  $\sum_{\nu=1}^{n-1}$ is printed with subscript $n$ ($f(y_n(\tau h_n, \rho_\ell))$ and
  $f(y_n(\tau h, \rho_\ell))$) rather than the summation index $\nu$ ($f(y_\nu(\tau h_\nu,
  \rho_\ell))$ and $f(y_\nu(\tau h, \rho_\ell))$), whereas the quasi-polynomial memory
  approximations for $\phi_{n-1}^\alpha(c, \rho_\ell)$ (lines 519 and 528) sum over the prior
  subinterval coefficients $\gamma_j(\sigma_\nu, \rho_\ell)$.
- **Formal counterexample and repair**: On the smooth well-posed scalar autonomous linear problem
  $m = 1$, $\alpha = 1 / 2$, $T = 2$, $f = \mathrm{id}$, $\rho_1 = 1$, $y(t) = E_{1/2}(t^{1/2})$
  (verified well-posed by `Papers.arxiv_2312_08516.isWellPosedTVPRoot_mittagLeffler_scalar`),
  `Papers.arxiv_2312_08516.uniform_memory_subscript_counterexample` ($N = 2$, $h = 1$, $r = 1$)
  and `Papers.arxiv_2312_08516.graded_memory_subscript_counterexample` ($N = 2$, $h_1 = 2 / 3$,
  $r = 2 > 1$) in `Papers/arxiv-2312.08516/PiecewiseDecomposition.lean` prove that the literal
  subscript-$n$ expression `literalSubscriptMemoryTerm` does not satisfy the subinterval
  memory-term decomposition on the second subinterval, whereas `exactMemoryTerm` (evaluating
  $f(y_\nu(\tau h_\nu, \rho_\ell))$ on each $\nu$-th history subinterval) satisfies it identically
  via `localRestriction_eq_exactMemoryTerm_add`, `localRestriction_eq_graded_memory_add`, and
  `localRestriction_eq_uniform_memory_add`.

### 2. Step-Size Exponent in the Section 4 Fixed-Point Iteration Display

- **Source location**: `ShootingNewton5.tex`
  (`arXiv:2312.08516v5`), Section 4, unnumbered display at line 683.
- **Note**: Introducing the fixed-point solver for the discrete `FHBVM(k, s)`
  stage equation (line 554), line 683 writes
  $$\bm{\gamma}^{n, j+1} = \mathcal{P}_s^\top \Omega \otimes I_m
    f\left(\bm{\phi}_{n-1}^\alpha + h_n \mathcal{I}_s^\alpha \otimes I_m \bm{\gamma}^{n, j}\right)$$
  with unexponentiated step size $h_n$, whereas the state and variational stage equations (lines
  554 and 612) scale the local fractional integral operator by $h_n^\alpha$.
- **Formal counterexample and repair**: On the smooth scalar autonomous linear step $m = 1$,
  $k = 1$, $s = 1$, $\alpha = 3 / 10$, $h_n = 1 / 10$, $f = \mathrm{id}$, $\phi_0^\alpha \equiv 1$,
  `Papers.arxiv_2312_08516.unexponentiatedStageIter_counterexample` in
  `Papers/arxiv-2312.08516/QuasiPolynomialFHBVM.lean` proves that both `IsFHBVMStageSolution` (with
  $h_n^\alpha$) and the fixed-point equation of `unexponentiatedStageIter` (with $h_n$) admit
  unique solutions and that their unique fixed points are distinct, while
  `Papers.arxiv_2312_08516.tendsto_iterate_fhbvmStageRHS` proves geometric convergence of the
  $h_n^\alpha$-scaled stage map `fhbvmStageRHS` from $\bm{0}$ to the unique solution of the
  `FHBVM(k, s)` stage system.

## Source & Attribution

- **Title**: *A shooting-Newton procedure for solving fractional terminal value problems*
- **Author(s)**: Luigi Brugnano, Gianmarco Gurioli, Felice Iavernaro
- **Copyright**: Copyright © 2023 Luigi Brugnano, Gianmarco Gurioli, Felice Iavernaro (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2312.08516 (`arXiv:2312.08516v5`); DOI: https://doi.org/10.1016/j.amc.2024.129164; *Applied Mathematics and Computations* 489 (2025) 129164
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2312.08516v5`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations live inside `namespace Papers.arxiv_2312_08516` and are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
external megatheorems, and zero open-conjecture hypotheses.

- **Formalized mathematical content (Sections 1–4)**:
  - **Section 1 (Problem Setup and Caputo–Volterra Equivalence)**: autonomous and non-autonomous
    Caputo fractional terminal value problems, Caputo fractional initial value problems, equivalent
    second-kind Abel–Volterra Riemann–Liouville integral equations on `[0, T]`, bidirectional
    Caputo–Volterra equivalence for weakly singular trajectories (`CaputoVolterra.lean`), and $C^1$
    trajectory uniqueness and Caputo regularity (`VariationalPerturbation.lean`).
  - **Section 2 (Shooting-Newton and Simplified Shooting-Newton Procedures)**: Theorem 1 (smooth
    initial-value dependence $\partial_{\rho_0} y(t, \rho_0) = \Phi(t, \rho_0)$ and satisfaction of
    the Caputo and Volterra matrix variational equations), Remark 1 (closed-ball persistence of
    terminal determinant nonsingularity), Algorithm 1 and Theorem 2 (pointwise Perron theorem via
    Schur stability and local exponential convergence), coordinate-slice second-order Taylor
    expansion via $\Phi'(T, \Sigma_\ell(\rho))$ and Theorem 3 (quadratic convergence and asymptotic
    ratio bound), Theorem 4 (global existence, uniqueness, and exact single-iteration convergence on
    non-autonomous affine-linear fractional TVPs), Algorithm 2, Theorem 5 (local exponential
    convergence of the simplified shooting-Newton iteration under spectral radius $< 1$), and
    Remark 3 (fractional-order sharpness counterexamples showing strict linear convergence and
    failure of one-step linear termination for Algorithm 2).
  - **Section 3 (`FHBVM(k, s)` Discretization and Semilinear Propagators)**: graded and uniform mesh
    identities, exact piecewise Riemann–Liouville decompositions of terminal states, terminal
    variational matrices, and subinterval memory terms, orthonormality of the scaled shifted Jacobi
    polynomial basis on `[0, 1]` with Legendre $\alpha = 1$ reduction (Remark 5), endpoint
    fractional integrals $(I^\alpha P_j)(1) = \delta_{j0}/\Gamma(\alpha + 1)$, nodal continuity,
    Gauss–Jacobi quadrature exactness and discrete orthonormality $\mathcal{P}_s^\top \Omega
    \mathcal{P}_s = I_s$, Kronecker block-system equivalences and $k$-independent $s m$-dimensional
    stage dimension (Definition 1, Remark 4), Banach contraction stage solvability, nodal
    perturbation error bounds under stopping tolerances, global strict positivity of $E_\alpha(x)$ on
    $\mathbb{R}$ for $0 < \alpha < 1$, matrix Mittag-Leffler propagators, quantitative series
    truncation bounds, and end-to-end exact and truncated Mittag-Leffler simplified shooting-Newton
    convergence for semilinear problems (Section 3.3).
  - **Section 4 (Analytical and Semilinear Benchmarks)**: closed-form analytical Caputo and Volterra
    TVP solutions, terminal determinant positivity, and single-iteration shooting-Newton convergence
    for Example 1, Example 2, and Example 4, together with the $2\nu$-dimensional coupled semilinear
    family of Example 6, its global well-posedness on `[0, 5]`, and simultaneous multi-dimensional
    intended-domain non-vacuity across all non-degenerate dimensions $2\nu \ge 2$.
- **Empirical numerical benchmark boundary**: floating-point Matlab Rel. 2023b iterate tables,
  numerically approximated reference terminal values for Examples 3 and 5, asymptotic
  spectral-accuracy heuristics cited from external literature in Remark 6, and empirical
  timing/trajectory figures (`Tables 1–5`, `Figures 1–4`) are numerical illustrations rather than
  mathematical theorems and are outside the formal theorem scope. Two typographical discrepancies in
  displayed formulas of `ShootingNewton5.tex` are documented in `## Formalization Notes` alongside
  formal counterexamples.

## Canonical Shared Carriers

- State space & linear maps: `EuclideanSpace ℝ (Fin m)`, `Matrix (Fin m) (Fin m) ℝ`,
  `Matrix.toEuclideanCLM`, `Matrix.kronecker` (`Mathlib` & `TauCeti.Analysis.Matrix.EuclideanLin`).
- Fractional calculus & Mittag-Leffler functions: `MeasureTheory.riemannLiouvilleIntegral`,
  `MeasureTheory.RiemannLiouvilleIntegrable`, `MeasureTheory.caputoDeriv`
  (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`), `Real.mittagLeffler`,
  `Real.mittagLefflerOne` (`PaperLib.Analysis.SpecialFunctions.MittagLeffler`).
- Orthogonal polynomials & quadrature: `Polynomial.jacobiPoly`, `Polynomial.jacobiWeight`,
  `Polynomial.jacobiNormSq`, `Polynomial.jacobiZero`, `Polynomial.gaussJacobiWeight`
  (`PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature`).
- Spectral radius & discrete Lyapunov stability: `spectralRadius`
  (`Mathlib.Analysis.Normed.Algebra.Spectrum`), `Matrix.IsSchurStable`
  (`PaperLib.Optimization.Control.DiscreteLyapunov.Stein`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2312.08516/Defs.lean` | Continuous Caputo/Volterra FDE-TVP & FDE-IVP predicates, matrix variational equations, Algorithms 1 & 2, stopping criteria, and `sliceDerivPhi`. |
| `Papers/arxiv-2312.08516/DiscretizationDefs.lean` | Graded/uniform meshes, memory terms, shifted Jacobi basis, Gauss–Jacobi quadrature, `FHBVM(k, s)` stage systems, and matrix Mittag-Leffler series. |
| `Papers/arxiv-2312.08516/CaputoVolterra.lean` | Weakly singular bidirectional equivalence between Caputo FDEs and Abel–Volterra integral equations on `[0, T]`. |
| `Papers/arxiv-2312.08516/LinearVolterraFlow.lean` | Banach-space Riemann–Liouville Volterra resolvent theory, `linearVariationalMatrix`, `nonautoLinearFlow`, and linear superposition. |
| `Papers/arxiv-2312.08516/VariationalPerturbation.lean` | Nonlinear `ivpFlow`, `variationalMatrix`, $C^1$ uniqueness, Caputo state/variational regularity, Theorem 1, and Remark 1. |
| `Papers/arxiv-2312.08516/ShootingConvergence.lean` | Pointwise Perron theorem, Theorem 2, Theorem 3, Theorem 4, Theorem 5, and Remark 3 sharpness. |
| `Papers/arxiv-2312.08516/PiecewiseDecomposition.lean` | Mesh identities, piecewise terminal & subinterval RL decompositions, stopping error bounds, and memory-subscript counterexamples. |
| `Papers/arxiv-2312.08516/QuasiPolynomialFHBVM.lean` | Shifted Jacobi orthonormality, Legendre $\alpha = 1$ reduction, Gauss–Jacobi exactness, Kronecker block equivalences (Definition 1), Banach contraction, and step-exponent counterexample. |
| `Papers/arxiv-2312.08516/MittagLefflerSemilinear.lean` | Strict positivity of $E_\alpha$ on $\mathbb{R}$ for $0 < \alpha < 1$, matrix Mittag-Leffler truncation bounds, and linear Mittag-Leffler propagators. |
| `Papers/arxiv-2312.08516/EndToEndShooting.lean` | End-to-end `ivpFlow` and `variationalMatrix` specializations of Theorems 2–5, Section 3.2 nodal error bounds, and Section 3.3 exact/truncated semilinear solvers. |
| `Papers/arxiv-2312.08516/AnalyticalBenchmarks.lean` | Closed-form analytical Caputo/Volterra TVP solutions and single-step shooting-Newton convergence for Examples 1, 2, and 4. |
| `Papers/arxiv-2312.08516/SemilinearBenchmarks.lean` | Example 6 $2\nu$-dimensional semilinear family, global well-posedness on `[0, 5]`, and joint intended-domain non-vacuity. |
