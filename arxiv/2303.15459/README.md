# An Iterative Least-Squares Method for the Hyperbolic Monge–Ampère Equation with Transport Boundary Condition (`arXiv:2303.15459`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Iterative Least-Squares Method for the Hyperbolic Monge–Ampère Equation with Transport Boundary Condition*
- **Author(s)**: Maikel W. M. C. Bertens, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman
- **Copyright**: Copyright © 2023 Maikel W. M. C. Bertens, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15459 (`arXiv:2303.15459v1`); DOI: https://doi.org/10.1137/22m1543252; SIAM Journal on Scientific Computing (2025)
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
`main.tex` (with local discrepancies and regularity/coordinate guards documented and repaired as
detailed in [Formalization Notes](#formalization-notes)); empirical finite-difference iteration runs, convergence plots,
and runtime timing benchmarks reported in Figure 2 and Figures 5–8, 10–13, 15–17, 19–22, and 24 are
numerical computations outside the scope of formal deductive proofs (the TikZ boundary and grid-shock
schematics in Figures 1 and 3 are formalized in [BoundaryMethods.lean](Papers/arxiv_2303_15459/BoundaryMethods.lean), and the exact
analytical solutions illustrated in Figures 4, 9, 14, 18, and 23 are formalized in
[TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean)).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [HyperbolicChar.lean](Papers/arxiv_2303_15459/HyperbolicChar.lean) | Sec. 2 (characteristics) | `charQuadratic`, `charDiscriminant`, `symbol_characteristic_eq`, discriminant `4 f² > 0`, distinct real roots `(-s ± f) / t` |
| [HyperbolicJacobian.lean](Papers/arxiv_2303_15459/HyperbolicJacobian.lean) | Sec. 2.1 (Jacobian & Frobenius) | `jacobianMatrix2`, `det_jacobianMatrix2`, `frobenius_norm_sq_eq_trace_mul_transpose`, `frobenius_norm_sq_fin2` |
| [HyperbolicMADefs.lean](Papers/arxiv_2303_15459/HyperbolicMADefs.lean) | Sec. 2 | `IsHyperbolicMASolution`, `transportBC_iff_forall_and_exists`, `mongeAmpereDet_eq_hessian_entries`, `hyperbolicMA_charRoots_at`, `IsHyperbolicMASolution.charRoots_at` |
| [HyperbolicMAFirstOrder.lean](Papers/arxiv_2303_15459/HyperbolicMAFirstOrder.lean) | Sec. 2.1 | `jacobianMatrix2_gradient_eq_mongeAmpereHessian`, `IsFirstOrderHyperbolicMASystem`, `isFirstOrderHyperbolicMASystem_gradient_of_isHyperbolicMASolution` |
| [HyperbolicMASaddle.lean](Papers/arxiv_2303_15459/HyperbolicMASaddle.lean) | Sec. 2 & Sec. 2.1 (witness) | `isHyperbolicMASolution_saddlePotential`, `isFirstOrderHyperbolicMASystem_gradient_saddlePotential` |
| [HyperbolicMA.lean](Papers/arxiv_2303_15459/HyperbolicMA.lean) | Sec. 2 & Sec. 2.1 (re-export) | Re-exports `HyperbolicJacobian`, `HyperbolicChar`, `HyperbolicMADefs`, `HyperbolicMAFirstOrder`, `HyperbolicMASaddle` |
| [VariationalFunctionals.lean](Papers/arxiv_2303_15459/VariationalFunctionals.lean) | Sec. 2.1 & Sec. 2.4 | `functionalJI`, `functionalJB`, `weightedFunctionalJ`, `functionalJ`, `reconFunctional`, constant-weight equivalence |
| [VariationalCore.lean](Papers/arxiv_2303_15459/VariationalCore.lean) | Sec. 2.1 & Sec. 2.4 | `matCol`, `frobenius_norm_sq_jacobianMatrix2_sub_eq_sum`, Gauss–Green IBP and Green's first identity |
| [VariationalOpenZero.lean](Papers/arxiv_2303_15459/VariationalOpenZero.lean) | Sec. 2.1 | `eq_zero_on_open_of_nonneg_integral_eq_zero`, interior fundamental lemma `eq_zero_on_interior_of_forall_bump_integral_eq_zero` |
| [VariationalBump.lean](Papers/arxiv_2303_15459/VariationalBump.lean) | Sec. 2.1 | Boundary fundamental lemma `eq_zero_on_boundary_of_forall_bump_integral_eq_zero` on `GaussGreenBundle` |
| [VariationalRobinBVP.lean](Papers/arxiv_2303_15459/VariationalRobinBVP.lean) | Sec. 2.1 & Sec. 2.4 | `IsWeightedRobinSolution`, `IsConstantRobinSolution`, `isWeightedRobinSolution_const_iff`, `weightedFirstVariation` |
| [VariationalVariation.lean](Papers/arxiv_2303_15459/VariationalVariation.lean) | Sec. 2.1 & Sec. 2.4 | `weightedFunctionalJ_variation_identity`, `isGlobalMin_weightedFunctionalJ_of_isWeightedRobinSolution`, `isGlobalMin_functionalJ_of_isConstantRobinSolution` |
| [VariationalPDE.lean](Papers/arxiv_2303_15459/VariationalPDE.lean) | Sec. 2.1 & Sec. 2.4 | Re-exports `VariationalCore`, `VariationalRobinBVP`, `VariationalVariation` and proves `isWeightedRobinSolution_of_stationary` and `isConstantRobinSolution_of_stationary` |
| [PotentialRecon.lean](Papers/arxiv_2303_15459/PotentialRecon.lean) | Sec. 2.1 | `IsNeumannReconSolution`, `reconFunctional_variation_identity`, `isNeumannReconSolution_of_stationary`, `neumann_compatibility_condition`, uniqueness up to constants |
| [VariationalWitness.lean](Papers/arxiv_2303_15459/VariationalWitness.lean) | Sec. 2.1 & Sec. 2.4 | `exists_nonvacuous_variationalPDE_witness`: unit-disk joint non-vacuity witness for `IsHyperbolicMASolution`, `IsWeightedRobinSolution`, `IsConstantRobinSolution`, and `IsNeumannReconSolution` |
| [POptimAlgebra.lean](Papers/arxiv_2303_15459/POptimAlgebra.lean) | Sec. 2.2 (KKT & quartic) | `symMat2`, `lagrangianP`, `IsPKKT`, `lambdaMatrix` / `lambdaInvMatrix`, `quarticLambdaPoly_eq_zero_of_isPKKT`, `exists_nondegenerate_isPKKT_witness` |
| [POptimSystem.lean](Papers/arxiv_2303_15459/POptimSystem.lean) | Sec. 2.2 (setup) | `symPart`, `objF`, `objFs`, `objF_eq_objFs_add`, `isMinOn_objF_iff_isMinOn_objFs`, `exists_globalMin_objFs`, `isPKKT_of_isLocalExtrOn_matrix`, `exists_isPKKT_globalMin_objFs` |
| [POptimCase1.lean](Papers/arxiv_2303_15459/POptimCase1.lean) | Sec. 2.2 (Case 1) | Case 1 `λ = 1` equivalence, full solution circle (`case1_isGlobalMin_iff`), and diagonal roots |
| [POptimCase2.lean](Papers/arxiv_2303_15459/POptimCase2.lean) | Sec. 2.2 (Case 2) | Quartic factorization, `λ = -1` existence criterion (`4 f² ≤ d² + dₛ²`), roots `1 ± r / f`, `case2_complete_classification`, `case2_global_minimizer` |
| [POptimCase3.lean](Papers/arxiv_2303_15459/POptimCase3.lean) | Sec. 2.2 (Case 3) | `case3_lambda_ne_pm_one`, exact KKT bijection `case3_isPKKT_iff`, IVT root existence in `(-1, 1)` and `(1, ∞)` |
| [POptimCases.lean](Papers/arxiv_2303_15459/POptimCases.lean) | Sec. 2.2 (re-export) | Re-exports `POptimCase1`, `POptimCase2`, `POptimCase3` |
| [BoundaryMethods.lean](Papers/arxiv_2303_15459/BoundaryMethods.lean) | Sec. 2.3 & Sec. 2.4 | `transportBC_of_segment_surj`, PM/SPM projection optimality (`pmClosestPt_isLeast`, `spmBoundaryApprox`), SALM interpolation (`salmInterp_node`, unit speed, `salmNodes_zero`/`salmNodes_last`), `gridShockWeight` / `gridAlpha`, planar witnesses |
| [TestProblemsBox.lean](Papers/arxiv_2303_15459/TestProblemsBox.lean) | Sec. 3 (initial guess) | `boxRect`, `openBoxRect`, `frontier_boxRect`, `initialGuess` determinant and gradient potential, `initialGuessPotential_isHyperbolicMASolution` |
| [TestProblemsAnnulus.lean](Papers/arxiv_2303_15459/TestProblemsAnnulus.lean) | Sec. 3.1 & Sec. 3.4 | Exact PDE and boundary-transport proofs for Annulus segment and Annulus (including boundary non-injectivity `gradient_annulusU_not_injOn_frontier`) |
| [TestProblemsPoly.lean](Papers/arxiv_2303_15459/TestProblemsPoly.lean) | Sec. 3.2 & Sec. 3.3 | Exact analytical proofs for Deformed square and Inward fold (including unique cusp point `(√3 / 2, 1 / 2)` and `inwardFoldFSq_pos_on_openBoxRect`) |
| [TestProblemsGradDep.lean](Papers/arxiv_2303_15459/TestProblemsGradDep.lean) | Sec. 3.5 | Exact PDE and boundary-transport proofs for Gradient-dependent problem `u(x₁, x₂) = x₂² cos(x₁)` |
| [TestProblems.lean](Papers/arxiv_2303_15459/TestProblems.lean) | Sec. 3 (re-export) | Re-exports `TestProblemsBox`, `TestProblemsPoly`, `TestProblemsAnnulus`, `TestProblemsGradDep` |
| [ErrataAlgebra.lean](Papers/arxiv_2303_15459/ErrataAlgebra.lean) | Formal counterexamples | Counterexamples for `P`-optimization items 1–4 (`erratum_F_factor_half`, `erratum_d_vector_nonsymmetric`, `erratum_case1_non_uniqueness`, `erratum_case2_double_root_and_singular_lambda`) |
| [ErrataPDE.lean](Papers/arxiv_2303_15459/ErrataPDE.lean) | Formal counterexample | Counterexample for variable-`α` Robin BC item 5 (`erratum_variable_alpha_robin_bc_tangential`) |
| [ErrataTestProblems.lean](Papers/arxiv_2303_15459/ErrataTestProblems.lean) | Formal counterexamples | Counterexamples for test-problem items 6–8 (`erratum_initial_guess_isotropic_potential`, `erratum_inward_fold_smoothness_and_f_zero`, `erratum_grad_dependent_gamma3_literal`) |
| [Errata.lean](Papers/arxiv_2303_15459/Errata.lean) | Formal counterexamples (re-export) | Re-exports `ErrataAlgebra`, `ErrataPDE`, `ErrataTestProblems` |

## Formalization Notes

This section logs the local statement discrepancies and coordinate/regularity guards relative to
`main.tex` (`arXiv:2303.15459`, DOI `10.1137/22m1543252`). Items 1–8 are accompanied by
machine-checked counterexamples under standard Lean axioms in
[Errata.lean](Papers/arxiv_2303_15459/Errata.lean) (`namespace Papers.arxiv_2303_15459`) and
sharpened repairs in the main formalization modules; items 9–10 document totalization and
domain-regularity guards.

1. **Missing `1 / 2` factor in the pointwise Frobenius objective (`main.tex:217`)**:
   Line 217 writes $F(p_{11}, p_{22}, p_{12}) = \|\mathbf{D} - \mathbf{P}\|^2$, whereas $J_\mathrm{I}$
   (`main.tex:140`), the coordinate expansion (`main.tex:220`), $F_\mathrm{s}$ (`main.tex:228`),
   and the decomposition $F = F_\mathrm{s} + \frac{1}{4}(d_{12} - d_{21})^2$ (`main.tex:235`)
   all carry the factor $\frac{1}{2}$. Formalized repair: `objF D P = (1 / 2 : ℝ) * ‖D - P‖ ^ 2`
   in [POptimSystem.lean](Papers/arxiv_2303_15459/POptimSystem.lean); counterexample: `Papers.arxiv_2303_15459.erratum_F_factor_half`
   ([ErrataAlgebra.lean](Papers/arxiv_2303_15459/ErrataAlgebra.lean)) at $\mathbf{D} = 0$, $\mathbf{P} = \mathrm{diag}(1, -1)$.

2. **Non-symmetric off-diagonal entry $d_{12}$ in $\mathbf{d}$ (`main.tex:270`)**:
   Line 270 writes $\mathbf{d} = (d_{11}, d_{22}, d_{12})^\top$, whereas the KKT equation
   $(1 - \lambda) p_{12} = d_\mathrm{s}$ (`main.tex:252`), Case 2 (`main.tex:328`), and Case 3
   (`main.tex:388`) require $d_\mathrm{s} = \frac{1}{2}(d_{12} + d_{21})$. Formalized repair:
   `isPKKT_iff_lambdaMatrix` in [POptimAlgebra.lean](Papers/arxiv_2303_15459/POptimAlgebra.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_d_vector_nonsymmetric` ([ErrataAlgebra.lean](Papers/arxiv_2303_15459/ErrataAlgebra.lean)) for
   $\mathbf{D} = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$.

3. **Case 1 spurious uniqueness deduction $\mu_2 = 0$ (`main.tex:317, 323`)**:
   In Case 1 ($\mathbf{D}_\mathrm{s} = d \mathbf{I}$), line 317 substitutes the affine nullspace
   parameterization into $F_\mathrm{s}$ and deduces $\mu_2 = 0$ without enforcing the coupled
   determinant constraint $\tilde{p}(d - \tilde{p}) - \mu_2^2 = -f^2$, and line 323 concludes
   "in total we find the two solutions". In fact, on the constraint manifold $\{\det \mathbf{P} = -f^2\}$
   the objective $F_\mathrm{s}$ is constant and equal to $\frac{1}{2} d^2 + f^2$ along the entire
   circle $(p_{11} - d/2)^2 + p_{12}^2 = d^2/4 + f^2$ with $p_{22} = d - p_{11}$, every point of
   which is a KKT critical point for $\lambda = 1$ and a global minimizer. Formalized repair:
   `case1_isGlobalMin_iff` in [POptimCase1.lean](Papers/arxiv_2303_15459/POptimCase1.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_case1_non_uniqueness` ([ErrataAlgebra.lean](Papers/arxiv_2303_15459/ErrataAlgebra.lean))
   at $d = 0$, $f = 1$, $\mathbf{P} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.

4. **Case 2 root multiplicity and $\boldsymbol{\Lambda}^{-1}$ at $|\delta_\mathrm{s}| = 4 f^2$ (`main.tex:332, 361`)**:
   In Case 2 ($d_{11} = -d_{22}$), line 332 asserts three distinct roots $\lambda = -1$ and
   $\lambda = 1 \pm \sqrt{|\delta_\mathrm{s}|}/f$, and line 361 asserts that
   $\boldsymbol{\Lambda}(\lambda)^{-1}$ is uniquely defined for $\lambda = 1 \pm \sqrt{|\delta_\mathrm{s}|}/f$.
   When $|\delta_\mathrm{s}| = 4 f^2$ (with $\mathbf{D}_\mathrm{s} \neq 0$), the root
   $1 - \sqrt{|\delta_\mathrm{s}|}/f$ coincides with $-1$, so only two distinct roots exist ($-1$
   with multiplicity 3 and $3$ with multiplicity 1) and $\det \boldsymbol{\Lambda}(-1) = 0$. The
   closed-form expressions (`main.tex:364-366`) nevertheless remain valid KKT solutions even at
   this threshold. Formalized repair: `case2_newRootNeg_isPKKT` and `case2_global_minimizer` in
   [POptimCase2.lean](Papers/arxiv_2303_15459/POptimCase2.lean); counterexample:
   `Papers.arxiv_2303_15459.erratum_case2_double_root_and_singular_lambda`
   ([ErrataAlgebra.lean](Papers/arxiv_2303_15459/ErrataAlgebra.lean)) at $d = 2$, $d_\mathrm{s} = 0$, $f = 1$.

5. **Omitted normal inner product $\boldsymbol{\cdot}\,\hat{\mathbf{n}}$ in the weighted Robin boundary condition (`main.tex:612`)**:
   Line 612 prints $(1 - \alpha) m_1 + \alpha \nabla m_1 = (1 - \alpha) b_1 + \alpha \mathbf{p}_1 \cdot \hat{\mathbf{n}}$,
   omitting $\boldsymbol{\cdot}\,\hat{\mathbf{n}}$ after $\alpha \nabla m_1$ (mixing a vector term
   with scalar terms). The first variation of $J(\mathbf{m}, \mathbf{P}, \mathbf{b}, \alpha)$ yields
   $(1 - \alpha) m_k + \alpha \nabla m_k \cdot \hat{\mathbf{n}} = (1 - \alpha) b_k + \alpha \mathbf{p}_k \cdot \hat{\mathbf{n}}$.
   Formalized repair: `IsWeightedRobinSolution` in [VariationalRobinBVP.lean](Papers/arxiv_2303_15459/VariationalRobinBVP.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_variable_alpha_robin_bc_tangential`
   ([ErrataPDE.lean](Papers/arxiv_2303_15459/ErrataPDE.lean)), showing a zero-cost variational minimizer on the unit disk with nonzero tangential boundary gradient.

6. **Isotropic centered potential remark for the bilinear initial guess (`main.tex:659`)**:
   Line 659 states that the bounding-box initial guess $\mathbf{m}^0$ (`main.tex:655-656`) equals
   $\nabla u$ with $u = \frac{1}{2}(x_1^2 - x_2^2) f$ and
   $f^2 = \mathrm{area}(\widetilde{\mathcal{Y}})/\mathrm{area}(\mathcal{X})$. That isotropic centered
   formula requires equal coordinate aspect ratios and aligned centers; in general $\mathbf{m}^0$
   is the gradient of the anisotropic shifted quadratic potential
   $\frac{1}{2} a_1 x_1^2 - \frac{1}{2} a_2 x_2^2 + c_1 x_1 + c_2 x_2$ with
   $\det(\mathbf{D}\mathbf{m}^0) = -\mathrm{area}(\widetilde{\mathcal{Y}})/\mathrm{area}(\mathcal{X})$.
   Formalized repair: `initialGuess_eq_gradient` in [TestProblemsBox.lean](Papers/arxiv_2303_15459/TestProblemsBox.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_initial_guess_isotropic_potential`
   ([ErrataTestProblems.lean](Papers/arxiv_2303_15459/ErrataTestProblems.lean)) on $[0, 1]^2 \to [0, 4] \times [0, 1]$.

7. **Inward fold: regularity of $\mathbf{m}$, boundary cusp, and boundary vanishing of $f^2$ (`main.tex:855, 861, 94`)**:
   Line 855 describes $\mathbf{m}$ as non-differentiable at $(1, 1/2)$, whereas the polynomial
   mapping $\mathbf{m}$ is $C^\infty$ everywhere (it is $\partial\mathcal{Y}$ that has a corner at
   $\mathbf{m}(1, 1/2) = (5/8, -25/64)$). At the asterisk $(\sqrt{3}/2, 1/2)$, line 861 infers
   boundary smoothness from $\mathrm{d}m_1/\mathrm{d}s = \mathrm{d}m_2/\mathrm{d}s = 0$, whereas
   $(\Gamma_2^\mathcal{Y})'(\sqrt{3}/2) = (0, 0)$ is a non-immersed cusp where the curve folds back
   on itself, and $f^2(\sqrt{3}/2, 1/2) = 0$ (so strict positivity $f^2 > 0$ holds on the open
   interior $(0, 1) \times (-1/2, 1/2)$ rather than on the closed boundary). Formalized in
   `inwardFoldFSq_pos_on_openBoxRect` ([TestProblemsPoly.lean](Papers/arxiv_2303_15459/TestProblemsPoly.lean)) and
   `Papers.arxiv_2303_15459.erratum_inward_fold_smoothness_and_f_zero`
   ([ErrataTestProblems.lean](Papers/arxiv_2303_15459/ErrataTestProblems.lean)).

8. **Omitted factor $\sin(1)$ in $\Gamma_3^\mathcal{Y}$ for the gradient-dependent problem (`main.tex:985`)**:
   Line 985 defines
   $\Gamma_3^\mathcal{Y}(s) = (-\frac{\sin(1)}{4} s^2 + \frac{3}{2} s - \frac{9\sin(1)}{4},\, -\cos(1) s + 3\cos(1))$,
   omitting $\sin(1)$ in the linear term $+\frac{3}{2} s$. Computing $\nabla u(\Gamma_3^\mathcal{X}(s))$
   for $u(x_1, x_2) = x_2^2 \cos(x_1)$ on $\Gamma_3^\mathcal{X}(s) = (1, \frac{3}{2} - \frac{s}{2})$
   gives $+\frac{3\sin(1)}{2} s$; with the literal expression, $\Gamma_3^\mathcal{Y}(1)$ lies outside
   $\nabla u(\Gamma_3^\mathcal{X})$ and does not match $\Gamma_4^\mathcal{Y}(0)$. Formalized repair:
   `gradDepGammaY` and `gradient_gradDepU_boxBoundarySeg` in [TestProblemsGradDep.lean](Papers/arxiv_2303_15459/TestProblemsGradDep.lean);
   counterexample: `Papers.arxiv_2303_15459.erratum_grad_dependent_gamma3_literal`
   ([ErrataTestProblems.lean](Papers/arxiv_2303_15459/ErrataTestProblems.lean)).

9. **Characteristic slope coordinate guard ($H_{11} \neq 0$, `main.tex:110–119`)**:
   Equation (6) writes $F_r \mu^2 - F_s \mu + F_t = 0$ for the characteristic slope
   $\mu = \mathrm{d}x_2/\mathrm{d}x_1$ and deduces two distinct real slopes from
   $\Delta = 4 f^2 > 0$. In [HyperbolicChar.lean](Papers/arxiv_2303_15459/HyperbolicChar.lean)
   and [HyperbolicMADefs.lean](Papers/arxiv_2303_15459/HyperbolicMADefs.lean)
   (`hyperbolicMA_charRoots_at`, `IsHyperbolicMASolution.charRoots_at`), the discriminant
   identity $\Delta = 4 f^2 > 0$ holds unconditionally, while the explicit quotient formula
   $(-s \pm f)/t$ is guarded by $t = H_{11} = u_{x_2 x_2} \neq 0$ (when $H_{11} = 0$, one
   characteristic direction is vertical and division by $H_{11}$ would totalize to $0$).

10. **Gauss–Green domain bundle and variational $C^k$ regularity (`main.tex:167–204, 607–616`)**:
    The solution predicates `IsWeightedRobinSolution`, `IsConstantRobinSolution`
    ([VariationalRobinBVP.lean](Papers/arxiv_2303_15459/VariationalRobinBVP.lean)), and
    `IsNeumannReconSolution` ([PotentialRecon.lean](Papers/arxiv_2303_15459/PotentialRecon.lean))
    impose domain-local regularity $C^2(\Omega) \cap C^1(\partial\Omega)$ on the unknown field
    and $C^1(\Omega) \cap C^0(\overline{\Omega})$ on the data over a `GaussGreenBundle 2`
    domain satisfying `IsGaussGreenBoundaryDomain`. To apply the `PaperLib` $C^1$ Gauss–Green
    divergence theorem and bump-function localization, the variation and converse theorems in
    [VariationalVariation.lean](Papers/arxiv_2303_15459/VariationalVariation.lean),
    [VariationalPDE.lean](Papers/arxiv_2303_15459/VariationalPDE.lean), and
    [PotentialRecon.lean](Papers/arxiv_2303_15459/PotentialRecon.lean) assume global `ContDiff`
    regularity on $\mathbb{R}^2$ (and, for boundary localization, continuity of the outward normal
    on $\partial\Omega$ and strict positivity of `boundaryMeasure` on open boundary balls). All
    hypotheses are jointly inhabited unconditionally on the Euclidean unit disk in
    `exists_nonvacuous_variationalPDE_witness`
    ([VariationalWitness.lean](Papers/arxiv_2303_15459/VariationalWitness.lean)).
