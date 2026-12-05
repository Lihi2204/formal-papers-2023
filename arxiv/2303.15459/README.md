# An Iterative Least-Squares Method for the Hyperbolic Monge–Ampère Equation with Transport Boundary Condition (`arXiv:2303.15459`)

## Source & Attribution

- **Title**: *An Iterative Least-Squares Method for the Hyperbolic Monge–Ampère Equation with Transport Boundary Condition*
- **Author(s)**: Maikel W. M. C. Bertens, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman
- **Copyright**: Copyright © 2023 Maikel W. M. C. Bertens, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15459 (`arXiv:2303.15459`); DOI: https://doi.org/10.1137/22m1543252; SIAM Journal on Scientific Computing (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical theory, variational derivations, pointwise matrix
optimization classification, boundary projection and arc-length discretization methods, analytical
test solutions, and formal discrepancy counterexamples from Bertens, Anthonissen, ten Thije
Boonkkamp, and IJzerman (`arXiv:2303.15459`). All declarations live inside
`namespace Papers.arxiv_2303_15459` and are verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Scope note: this formalization covers every analytical derivation, mathematical theorem, exact PDE
and boundary-transport solution, and geometric/variational property in Sections 2 and 3 of
`main.tex` (with local discrepancies documented and repaired as
detailed in [Formalization Notes](#formalization-notes)); empirical finite-difference iteration runs, convergence plots,
and runtime timing benchmarks reported in Figure 2 and Figures 5–8, 10–13, 15–17, 19–22, and 24 are
numerical computations outside the scope of formal deductive proofs (the TikZ grid-shock stencil
schematic in Figure 3 is formalized in [BoundaryMethods.lean](Papers/arxiv_2303_15459/BoundaryMethods.lean), and the exact
analytical solutions illustrated in Figures 4, 9, 14, 18, and 23 are formalized in
[TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean)).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [Papers/arxiv_2303_15459.lean](Papers/arxiv_2303_15459/) | Top-level export | Re-exports all nine paper submodules |
| [HyperbolicMA.lean](Papers/arxiv_2303_15459/HyperbolicMA.lean) | Sec. 2 & Sec. 2.1 | `IsHyperbolicMASolution`, `transportBC_iff_forall_and_exists`, characteristic discriminant `4 f² > 0` and distinct real roots, `jacobianMatrix2`, `IsFirstOrderHyperbolicMASystem`, `frobenius_norm_sq_eq_trace_mul_transpose`, `isHyperbolicMASolution_saddlePotential` |
| [VariationalPDE.lean](Papers/arxiv_2303_15459/VariationalPDE.lean) | Sec. 2.1 & Sec. 2.4 | `functionalJI`, `functionalJB`, `weightedFunctionalJ`, `functionalJ`, `reconFunctional`, Gauss–Green IBP, fundamental-lemma localization theorems, `IsWeightedRobinSolution` & `IsConstantRobinSolution` optimality and bump-function converses |
| [PotentialRecon.lean](Papers/arxiv_2303_15459/PotentialRecon.lean) | Sec. 2.1 | `IsNeumannReconSolution`, `reconFunctional_variation_identity`, global optimality sufficiency and fundamental-lemma stationarity converse (`isNeumannReconSolution_of_stationary`), `neumann_compatibility_condition`, uniqueness up to constants |
| [VariationalWitness.lean](Papers/arxiv_2303_15459/VariationalWitness.lean) | Sec. 2.1 & Sec. 2.4 | `exists_nonvacuous_variationalPDE_witness`: unit-disk joint non-vacuity witness for `IsHyperbolicMASolution`, `IsWeightedRobinSolution`, `IsConstantRobinSolution`, and `IsNeumannReconSolution` |
| [POptimSystem.lean](Papers/arxiv_2303_15459/POptimSystem.lean) | Sec. 2.2 (setup) | `symPart`, `objF_eq_objFs_add`, `isMinOn_objF_iff_isMinOn_objFs`, `exists_globalMin_objFs`, `isPKKT_of_isLocalExtrOn` via Lagrange multipliers, `lambdaMatrix` / `lambdaInvMatrix`, `quarticLambdaPoly_eq_zero_of_isPKKT` |
| [POptimCases.lean](Papers/arxiv_2303_15459/POptimCases.lean) | Sec. 2.2 (3 cases) | Case 1 `λ = 1` equivalence, full solution circle, and diagonal roots; Case 2 quartic factorization, `λ = -1` existence criterion, new roots `1 ± r / f`, and global optimality comparison (`r < 2 f` vs `2 f ≤ r`); Case 3 `λ ≠ ±1`, exact bijection, and IVT root existence in `(-1, 1)` and `(1, ∞)` |
| [BoundaryMethods.lean](Papers/arxiv_2303_15459/BoundaryMethods.lean) | Sec. 2.3 & Sec. 2.4 | `transportBC_of_segment_surj`, PM/SPM segment projection optimality (`pmClosestPt_isLeast`, `spmBoundaryApprox`), SALM arc-length piecewise-linear interpolation (`salmInterp_node`, unit speed, endpoint preservation `salmNodes_zero`/`salmNodes_last`), `gridShockWeight` bounds and exact-solution invariance |
| [TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean) | Sec. 3 (initial guess & 3.1–3.5) | `frontier_boxRect`, `initialGuess` determinant and gradient potential, and exact analytical PDE + boundary-transport proofs for Annulus segment, Deformed square, Inward fold (including unique cusp point `(√3 / 2, 1 / 2)`), Annulus (boundary non-injectivity), and Gradient-dependent problem |
| [Errata.lean](Papers/arxiv_2303_15459/Errata.lean) | Formal counterexamples | Eight standard-Lean-axioms counterexamples corresponding to the notes in [Formalization Notes](#formalization-notes) |

## Formalization Notes

This section logs the local statement discrepancies found in the compiled LaTeX source
`main.tex` (`arXiv:2303.15459`, DOI `10.1137/22m1543252`). Every
item below is accompanied by a machine-checked counterexample under standard Lean axioms in
[Errata.lean](Papers/arxiv_2303_15459/Errata.lean) (`namespace Papers.arxiv_2303_15459`) and a sharpened repair in the
main formalization modules.

1. **Missing `1 / 2` factor in the pointwise Frobenius objective (`main.tex:217`)**:
   Line 217 writes $F(p_{11}, p_{22}, p_{12}) = \|\mathbf{D} - \mathbf{P}\|^2$, whereas $J_\mathrm{I}$
   (`main.tex:140`), the coordinate expansion (`main.tex:220`), $F_\mathrm{s}$ (`main.tex:228`),
   and the decomposition $F = F_\mathrm{s} + \frac{1}{4}(d_{12} - d_{21})^2$ (`main.tex:235`)
   all carry the factor $\frac{1}{2}$. Formalized repair: `objF D P = (1 / 2 : ℝ) * ‖D - P‖ ^ 2`
   in [POptimSystem.lean](Papers/arxiv_2303_15459/POptimSystem.lean); counterexample: `Papers.arxiv_2303_15459.erratum_F_factor_half`
   at $\mathbf{D} = 0$, $\mathbf{P} = \mathrm{diag}(1, -1)$.

2. **Non-symmetric off-diagonal entry $d_{12}$ in $\mathbf{d}$ (`main.tex:270`)**:
   Line 270 writes $\mathbf{d} = (d_{11}, d_{22}, d_{12})^\top$, whereas the KKT equation
   $(1 - \lambda) p_{12} = d_\mathrm{s}$ (`main.tex:252`), Case 2 (`main.tex:328`), and Case 3
   (`main.tex:388`) require $d_\mathrm{s} = \frac{1}{2}(d_{12} + d_{21})$. Formalized repair:
   `isPKKT_iff_lambdaMatrix` in [POptimSystem.lean](Papers/arxiv_2303_15459/POptimSystem.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_d_vector_nonsymmetric` for
   $\mathbf{D} = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$.

3. **Case 1 spurious uniqueness deduction $\mu_2 = 0$ (`main.tex:317, 323`)**:
   In Case 1 ($\mathbf{D}_\mathrm{s} = d \mathbf{I}$), line 317 substitutes the affine nullspace
   parameterization into $F_\mathrm{s}$ and deduces $\mu_2 = 0$ without enforcing the coupled
   determinant constraint $\tilde{p}(d - \tilde{p}) - \mu_2^2 = -f^2$, and line 323 concludes
   "in total we find the two solutions". In fact, on the constraint manifold $\{\det \mathbf{P} = -f^2\}$
   the objective $F_\mathrm{s}$ is constant and equal to $\frac{1}{2} d^2 + f^2$ along the entire
   circle $(p_{11} - d/2)^2 + p_{12}^2 = d^2/4 + f^2$ with $p_{22} = d - p_{11}$, every point of
   which is a KKT critical point for $\lambda = 1$ and a global minimizer. Formalized repair:
   `case1_isGlobalMin_iff` in [POptimCases.lean](Papers/arxiv_2303_15459/POptimCases.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_case1_non_uniqueness` at $d = 0$, $f = 1$,
   $\mathbf{P} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.

4. **Case 2 root multiplicity and $\boldsymbol{\Lambda}^{-1}$ at $|\delta_\mathrm{s}| = 4 f^2$ (`main.tex:332, 361`)**:
   In Case 2 ($d_{11} = -d_{22}$), line 332 asserts three distinct roots $\lambda = -1$ and
   $\lambda = 1 \pm \sqrt{|\delta_\mathrm{s}|}/f$, and line 361 asserts that
   $\boldsymbol{\Lambda}(\lambda)^{-1}$ is uniquely defined for $\lambda = 1 \pm \sqrt{|\delta_\mathrm{s}|}/f$.
   When $|\delta_\mathrm{s}| = 4 f^2$ (with $\mathbf{D}_\mathrm{s} \neq 0$), the root
   $1 - \sqrt{|\delta_\mathrm{s}|}/f$ coincides with $-1$, so only two distinct roots exist ($-1$
   with multiplicity 3 and $3$ with multiplicity 1) and $\det \boldsymbol{\Lambda}(-1) = 0$. The
   closed-form expressions (`main.tex:364-366`) nevertheless remain valid KKT solutions even at
   this threshold. Formalized repair: `case2_newRootNeg_isPKKT` and `case2_global_minimizer` in
   [POptimCases.lean](Papers/arxiv_2303_15459/POptimCases.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_case2_double_root_and_singular_lambda` at $d = 2$,
   $d_\mathrm{s} = 0$, $f = 1$.

5. **Omitted normal inner product $\boldsymbol{\cdot}\,\hat{\mathbf{n}}$ in the weighted Robin boundary condition (`main.tex:612`)**:
   Line 612 prints $(1 - \alpha) m_1 + \alpha \nabla m_1 = (1 - \alpha) b_1 + \alpha \mathbf{p}_1 \cdot \hat{\mathbf{n}}$,
   omitting $\boldsymbol{\cdot}\,\hat{\mathbf{n}}$ after $\alpha \nabla m_1$ (mixing a vector term
   with scalar terms). The first variation of $J(\mathbf{m}, \mathbf{P}, \mathbf{b}, \alpha)$ yields
   $(1 - \alpha) m_k + \alpha \nabla m_k \cdot \hat{\mathbf{n}} = (1 - \alpha) b_k + \alpha \mathbf{p}_k \cdot \hat{\mathbf{n}}$.
   Formalized repair: `IsWeightedRobinSolution` in [VariationalPDE.lean](Papers/arxiv_2303_15459/VariationalPDE.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_variable_alpha_robin_bc_tangential`, showing a
   zero-cost variational minimizer on the unit disk with nonzero tangential boundary gradient.

6. **Isotropic centered potential remark for the bilinear initial guess (`main.tex:659`)**:
   Line 659 states that the bounding-box initial guess $\mathbf{m}^0$ (`main.tex:655-656`) equals
   $\nabla u$ with $u = \frac{1}{2}(x_1^2 - x_2^2) f$ and
   $f^2 = \mathrm{area}(\widetilde{\mathcal{Y}})/\mathrm{area}(\mathcal{X})$. That isotropic centered
   formula requires equal coordinate aspect ratios and aligned centers; in general $\mathbf{m}^0$
   is the gradient of the anisotropic shifted quadratic potential
   $\frac{1}{2} a_1 x_1^2 - \frac{1}{2} a_2 x_2^2 + c_1 x_1 + c_2 x_2$ with
   $\det(\mathbf{D}\mathbf{m}^0) = -\mathrm{area}(\widetilde{\mathcal{Y}})/\mathrm{area}(\mathcal{X})$.
   Formalized repair: `initialGuess_eq_gradient` in [TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_initial_guess_isotropic_potential` on
   $[0, 1]^2 \to [0, 4] \times [0, 1]$.

7. **Inward fold: regularity of $\mathbf{m}$, boundary cusp, and boundary vanishing of $f^2$ (`main.tex:855, 861, 94`)**:
   Line 855 describes $\mathbf{m}$ as non-differentiable at $(1, 1/2)$, whereas the polynomial
   mapping $\mathbf{m}$ is $C^\infty$ everywhere (it is $\partial\mathcal{Y}$ that has a corner at
   $\mathbf{m}(1, 1/2) = (5/8, -25/64)$). At the asterisk $(\sqrt{3}/2, 1/2)$, line 861 infers
   boundary smoothness from $\mathrm{d}m_1/\mathrm{d}s = \mathrm{d}m_2/\mathrm{d}s = 0$, whereas
   $(\Gamma_2^\mathcal{Y})'(\sqrt{3}/2) = (0, 0)$ is a non-immersed cusp where the curve folds back
   on itself, and $f^2(\sqrt{3}/2, 1/2) = 0$ (so strict positivity $f^2 > 0$ holds on the open
   interior $(0, 1) \times (-1/2, 1/2)$ rather than on the closed boundary). Formalized in
   `inwardFoldFSq_pos_on_openBoxRect` ([TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean)) and
   `Papers.arxiv_2303_15459.erratum_inward_fold_smoothness_and_f_zero`.

8. **Omitted factor $\sin(1)$ in $\Gamma_3^\mathcal{Y}$ for the gradient-dependent problem (`main.tex:985`)**:
   Line 985 defines
   $\Gamma_3^\mathcal{Y}(s) = (-\frac{\sin(1)}{4} s^2 + \frac{3}{2} s - \frac{9\sin(1)}{4},\, -\cos(1) s + 3\cos(1))$,
   omitting $\sin(1)$ in the linear term $+\frac{3}{2} s$. Computing $\nabla u(\Gamma_3^\mathcal{X}(s))$
   for $u(x_1, x_2) = x_2^2 \cos(x_1)$ on $\Gamma_3^\mathcal{X}(s) = (1, \frac{3}{2} - \frac{s}{2})$
   gives $+\frac{3\sin(1)}{2} s$; with the literal expression, $\Gamma_3^\mathcal{Y}(1)$ lies outside
   $\nabla u(\Gamma_3^\mathcal{X})$ and does not match $\Gamma_4^\mathcal{Y}(0)$. Formalized repair:
   `gradDepGammaY` and `gradient_gradDepU_boxBoundarySeg` in [TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_grad_dependent_gamma3_literal`.
