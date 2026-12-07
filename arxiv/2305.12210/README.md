# Lean 4 Formalization of *The dual reciprocity boundary elements method for one-dimensional nonlinear parabolic partial differential equations* (`arXiv:2305.12210v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical statement discrepancies encountered while formalizing Peyman Alipour, *"The dual reciprocity boundary elements method for one-dimensional nonlinear parabolic partial differential equations"*, `arXiv:2305.12210v1` (`OneDimeDRBEM_for_NPDEs.tex`, DOI: https://doi.org/10.22541/au.168434996.63834082/v1). For each item, the Lean modules include both a counterexample to the literal printed expression on smooth real-valued functions or collocation grids and a proof of the repaired mathematical statement under standard Lean axioms.

---

### 1. Coefficient Specializations in Section 1, Cases 1, 3, and 4

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 1, Equation (1) (lines 91–93) together with Case 1 (line 104), Case 3 (line 118), and Case 4 (line 129), compared against Section 3.1 Equation (31) (line 427) and Section 3.3 Equation (37) (line 547).
- **Note**: Equation (1) defines the model parabolic PDE as
  $$u_t + \nu(t) u_x - \mu(t) u_{xx} - \eta(t) F(u) = 0.$$
  Cases 1, 3, and 4 state that setting $\nu(t) = \mu(t) = \eta(t) = 1$ with $F(u) = u(1 - u)(\rho - u)$, $F(u) = u(1 - u)$, and $F(u) = u(1 - u^\alpha)$ yields the classic FitzHugh–Nagumo, Fisher, Allen–Cahn, and generalized Fisher equations. However, setting $\nu(t) = 1$ retains a first-order advection term $+u_x$ absent from those reaction-diffusion equations (Equations (31) and (37)), and in Case 1 setting $\eta(t) = 1$ also reverses the sign of $u(1 - u)(\rho - u)$ relative to Equation (31) ($u_t = u_{xx} - u(1 - u)(\rho - u)$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2305_12210.literalCaseOne_residual_ne_classicFitzhughNagumo` and `Papers.arxiv_2305_12210.literalCaseOne_sign_ne_classicFitzhughNagumo_on_const` (`Papers/arxiv_2305_12210/ModelEquations.lean`).
  - `Papers.arxiv_2305_12210.literalCaseThree_residual_ne_classicFisher` and `Papers.arxiv_2305_12210.literalCaseFour_residual_ne_generalizedFisher` (`Papers/arxiv_2305_12210/ModelEquations.lean`).
- **Amended statements**:
  - Classic FitzHugh–Nagumo ($u_t = u_{xx} - u(1 - u)(\rho - u)$) and its $\rho = -1$ real Newell–Whitehead specialization ($u_t = u_{xx} + u(1 - u^2)$) correspond to $\nu(t) = 0$, $\mu(t) = 1$, $\eta(t) = -1$ with $F(u) = u(1 - u)(\rho - u)$ (`parabolicResidual_classicFitzhughNagumo`, `parabolicResidual_realNewellWhitehead`).
  - Classic Fisher ($\alpha = 1$), Allen–Cahn ($\alpha = 2$), and generalized Fisher ($u_t = u_{xx} + u(1 - u^\alpha)$) correspond to $\nu(t) = 0$, $\mu(t) = 1$, $\eta(t) = 1$ (`parabolicResidual_classicFisher`, `parabolicResidual_allenCahn`, `parabolicResidual_generalizedFisher`).

---

### 2. Extra Factor $u(x_j, t)$ in the Nodal Source Expression (Section 2, Equation (19))

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 2, Equation (19) (lines 328–331), compared against Equation (6) (lines 152–154).
- **Note**: Equation (6) defines the Poisson right-hand side for $\mu(t) \neq 0$ as
  $$b(x, t) = \frac{1}{\mu(t)} u_t + \frac{\nu(t)}{\mu(t)} u_x - \frac{\eta(t)}{\mu(t)} F(u).$$
  When evaluating $b$ at the collocation node $x_j$ in Equation (19), an extra factor $u(x_j, t)$ is printed before $\{F(u(x_j, t))\}$:
  $$b(x_j, t) = \frac{1}{\mu(t)} u_t(x_j, t) + \frac{\nu(t)}{\mu(t)} u_x(x_j, t) - \frac{\eta(t)}{\mu(t)}\big(u(x_j, t)\{F(u(x_j, t))\}\big).$$
- **Counterexample in Lean**: `Papers.arxiv_2305_12210.literalPaperNodalSource_logisticFisher_ne_spaceLaplacian` (`Papers/arxiv_2305_12210/MatrixDiscretization.lean`), which evaluates the spatially homogeneous logistic solution $u(x, t) = (1 + e^{-t})^{-1}$ of Fisher's equation on $[0, 1] \times [0, 1]$ at $t = 0$, where $u_{xx}(x_j, 0) = 0$ agrees with `inhomogeneousSource`, whereas the printed expression with the extra $u(x_j, 0)$ factor yields $1 / 8 \neq 0$.
- **Formalized statement**: Nodal source evaluation uses `inhomogeneousSource ν μ η F u (x j) t`, matching Equation (6) (`IsClassicalParabolicSolutionOn.spaceLaplacian_eq_inhomogeneousSource`, `IsClassicalParabolicSolutionOn.drbemMatrixEq`).

---

### 3. Repeated Linear Subscript in the Split Reaction Vector (Section 2, Equation (21))

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 2, Equation (21) (lines 356–358), compared against Section 1 (line 102).
- **Note**: Section 1 decomposes the reaction term as $F(u) = F_l(u) + F_n(u)$ into linear ($F_l$) and nonlinear ($F_n$) parts. In Equation (21), the semi-implicit source vector is printed with $F_l$ repeated twice:
  $$\mathbf{b} = \frac{\mathbf{u}^n - \mathbf{u}^{n-1}}{\tau \mu(t_n)} + \frac{\nu(t_n)}{\mu(t_n)} \mathbf{u}_x^n - \frac{\eta(t_n)}{\mu(t_n)}\{F_l(\mathbf{u}^n) + F_l(\widetilde{\mathbf{u}})\},$$
  omitting $F_n(\widetilde{\mathbf{u}})$ and doubling $F_l$ at any fixed point $\widetilde{\mathbf{u}} = \mathbf{u}^n$.
- **Counterexample in Lean**: `Papers.arxiv_2305_12210.literalPaperDiscreteSourceVec_allenCahn_const_one_ne_zero` (`Papers/arxiv_2305_12210/MatrixDiscretization.lean`), showing that on the constant equilibrium $u \equiv 1$ of the Allen–Cahn equation ($F(u) = u - u^3$ with $F_l(u) = u$, $F_n(u) = -u^3$, $\tau = 1$, $\nu = 0$, $\mu = 1$, $\eta = 1$) over `uniformGrid (-1) 1 m`, the literal printed expression evaluates to the constant nonzero vector $-2$ instead of $0$.
- **Formalized statement**: `discreteSourceVec` replaces $F_l(\mathbf{u}^n) + F_l(\widetilde{\mathbf{u}})$ by $F_l(\mathbf{u}^n) + F_n(\widetilde{\mathbf{u}})$, recovering $F(\mathbf{u}^n)$ at every fixed point $\widetilde{\mathbf{u}} = \mathbf{u}^n$ (`IsReactionSplitting.discreteSourceVec_fixedPoint`, `discreteSourceVec_allenCahn_const_one_eq_zero`).

---

### 4. Reaction Sign in Section 3.2, Example 2 (Equations (35)–(36))

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 3.2, Equation (35) (line 490) and Equation (36) (line 494).
- **Note**: Example 2 pairs the time-dependent generalized FitzHugh–Nagumo equation
  $$u_t + \cos(t) u_x - \cos(t) u_{xx} - 2\cos(t)\big(u(1 - u)(\rho - u)\big) = 0$$
  with the exact travelling-wave profile
  $$u(x, t) = \frac{\rho}{2} + \frac{\rho}{2}\tanh\!\left(\frac{\rho}{2}\big(x - (3 - \rho)\sin(t)\big)\right).$$
  Because $u_x = u(\rho - u)$, $u_{xx} = u(\rho - u)(\rho - 2u)$, and $u_t = -(3 - \rho)\cos(t) u(\rho - u)$, this profile satisfies $u_t + \cos(t) u_x - \cos(t) u_{xx} = -2\cos(t) u(1 - u)(\rho - u)$, so subtracting $2\cos(t) u(1 - u)(\rho - u)$ leaves $-4\cos(t) u(1 - u)(\rho - u)$ rather than $0$.
- **Counterexample in Lean**: `Papers.arxiv_2305_12210.printedExampleTwoResidual_eq_neg_half` and `Papers.arxiv_2305_12210.not_isClassicalParabolicSolutionOn_printedExampleTwo` (`Papers/arxiv_2305_12210/ExactSolutions.lean`), showing that for Table 2's parameters ($\rho = 1$, $[a, b] = [-1, 1]$, $[0, T] = [0, 1]$) the printed PDE residual evaluates to $-1 / 2 \neq 0$ at $(x, t) = (0, 0)$ and remains nonzero on the open interior $(0, 1 / 2) \in (-1, 1) \times (0, 1)$.
- **Formalized statement**: With $+2\cos(t) u(1 - u)(\rho - u)$ (i.e. $\nu(t) = \cos t$, $\mu(t) = \cos t$, $\eta(t) = -2\cos t$ in Equation (1), matching the cited Triki–Wazwaz 2013 and Bhrawy 2013 formulation), `genFitzhughNagumoExact ρ` satisfies the PDE identically on $\mathbb{R} \times \mathbb{R}$ and solves the initial-boundary value problem on $[a, b] \times [0, T]$ for all $\rho \in \mathbb{R}$ (`parabolicResidual_genFitzhughNagumoExact_eq_zero`, `isClassicalParabolicSolutionOn_genFitzhughNagumoExact`).

---

### 5. Radical Factor $\sqrt{\alpha + 4}$ vs. $\sqrt{2\alpha + 4}$ in Section 3.3, Example 3 (Equations (37)–(38))

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 3.3, Equation (37) (line 547) and Equation (38) (lines 551–554).
- **Note**: For the generalized Fisher equation $u_t = u_{xx} + u(1 - u^\alpha)$ on $[-2, 2] \times [0, 1]$, Equation (38) prints the solitary-wave solution (citing Wang 1988 and Wazwaz–Gorguis 2004) as
  $$u(x, t) = \left\{\frac{1}{2}\tanh\!\left[-\frac{\alpha}{2\sqrt{\alpha + 4}}\left(x - \frac{\alpha + 4}{\sqrt{\alpha + 4}} t\right) + \frac{1}{2}\right] + \frac{1}{2}\right\}^{2/\alpha},$$
  omitting the factor of $2$ multiplying $\alpha$ inside $\sqrt{2\alpha + 4}$ from Wang's formula.
- **Counterexample in Lean**: `Papers.arxiv_2305_12210.printedGeneralizedFisherCandidate_residual_eq_one_eighth`, `Papers.arxiv_2305_12210.printedGeneralizedFisherCandidate_residual_ne_zero`, and `Papers.arxiv_2305_12210.not_isClassicalParabolicSolutionOn_printedGeneralizedFisherCandidate` (`Papers/arxiv_2305_12210/ExactSolutions.lean`), showing that at the benchmark exponent $\alpha = 2$ (line 556), `printedGeneralizedFisherCandidate` has residual $u_t - (u_{xx} + u(1 - u^2)) = 1 / 2 - 3 / 8 = 1 / 8 \neq 0$ both at $(x, t) = (\sqrt{6} / 2, 0) \in [-2, 2] \times [0, 1]$ and at the strictly interior point $(\frac{3}{4}\sqrt{6}, \frac{1}{4}) \in (-2, 2) \times (0, 1)$.
- **Formalized statement**: Replacing $\sqrt{\alpha + 4}$ by $\sqrt{2\alpha + 4}$,
  $$u(x, t) = \left\{\frac{1}{2}\tanh\!\left[-\frac{\alpha}{2\sqrt{2\alpha + 4}}\left(x - \frac{\alpha + 4}{\sqrt{2\alpha + 4}} t\right) + \frac{1}{2}\right] + \frac{1}{2}\right\}^{2/\alpha},$$
  yields `generalizedFisherExact`, which satisfies $u_t = u_{xx} + u(1 - u^\alpha)$ identically on $\mathbb{R} \times \mathbb{R}$ and solves the initial-boundary value problem on $[a, b] \times [0, T]$ for every $\alpha > 0$ (`parabolicResidual_generalizedFisherExact_eq_zero`, `isClassicalParabolicSolutionOn_generalizedFisherExact`).

### 6. Minor Index Typos in the Matrix Assembly Display (Section 2, Equation (15))

- **Source location**: `OneDimeDRBEM_for_NPDEs.tex` (`arXiv:2305.12210v1`), Section 2, Equation (15) (lines 238 and 258–259), compared against the definitions of $\widetilde{\Psi}$ (lines 280–285) and $\mathbf{H}$ (lines 256–263).
- **Note**: On the right-hand side of Equation (15) (line 238), the first interior entry of the column vector is printed as $\psi_j(x_1)$ instead of $\psi_j(x_2)$ (which appears correctly in the definition of $\widetilde{\Psi}$ on line 281). Likewise, in the second column of $\mathbf{H}$ (lines 258–259), the first two rows print $G_a'(b)$ and $G_1'(b)$ instead of $G_1'(b)$ and $G_2'(b)$.
- **Formalized statement**: `greenDoubleLayerMatrix` and `particularJumpMatrix` (`Papers/arxiv_2305_12210/MatrixDiscretization.lean`) use the intended row-indexed entries $G'(b, x_i)$ and $c(x_i)\psi_j(x_i)$, matching the boundary integral equivalence `drbemMatrixSystem_iff_boundaryIntegralEq`.

## Source & Attribution

- **Title**: *The dual reciprocity boundary elements method for one-dimensional nonlinear parabolic partial differential equations*
- **Author(s)**: Peyman Alipour
- **Copyright**: Copyright © 2023 Peyman Alipour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12210 (`arXiv:2305.12210v1`); DOI: https://doi.org/10.22541/au.168434996.63834082/v1; Published (math.NA, DOI 10.22541/au.168434996.63834082/v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory formalizes Peyman Alipour's paper on the one-dimensional dual reciprocity boundary elements method (DRBEM) for nonlinear parabolic reaction-advection-diffusion equations (`arXiv:2305.12210v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external `megatheorem` assumptions.

### Scope Summary

- **Formalized under standard Lean axioms**:
  1. The continuous initial-boundary value problem on $[a, b] \times [0, T]$ for $u_t + \nu(t) u_x - \mu(t) u_{xx} - \eta(t) F(u) = 0$ (`IsClassicalParabolicSolutionOn`, requiring interior differentiability and PDE satisfaction on $(a, b) \times (0, T)$ and continuity up to the parabolic boundary of $[a, b] \times [0, T]$), linear/nonlinear reaction splittings $F = F_l + F_n$ with $\mathbb{R}$-linear $F_l$ (`IsReactionSplitting`), the Poisson reformulation $u_{xx} = b(x, t)$ for $\mu(t) \neq 0$, and the FitzHugh–Nagumo, real Newell–Whitehead, classic Fisher, Allen–Cahn, and generalized Fisher specializations (Section 1).
  2. The one-dimensional Laplace fundamental solution $G(x, \xi) = \frac{1}{2}|x - \xi|$ and its spatial derivative $G'(x, \xi) = \frac{1}{2}\mathrm{sgn}(x - \xi)$, distributional Dirac delta pairing on test functions, the exact one-dimensional Green's boundary integral identity with boundary jump factor $c(\xi) \in \{\frac{1}{2}, 1\}$, global $C^2(\mathbb{R})$ regularity and $\psi_j'' = \phi_j$ for the linear radial basis particular solution $\psi_j(x) = \frac{1}{2}|x - x_j|^2 + \frac{1}{6}|x - x_j|^3$ of $\phi_j(x) = 1 + |x - x_j|$, and the dual reciprocity conversion of domain integrals into boundary evaluations (Section 2).
  3. Symmetry and invertibility of the radial basis interpolation matrix $\boldsymbol{\Phi}_{ij} = 1 + |x_i - x_j|$ on every strictly increasing collocation grid, exact reproduction of constant sources on $[a, b]$, the collocation spatial differentiation operator $\boldsymbol{\Phi}_x \boldsymbol{\Phi}^{-1}$, assembly of the DRBEM matrices $\mathbf{L}, \mathbf{H}, \boldsymbol{\Psi}_x, \boldsymbol{\Psi}, \widetilde{\boldsymbol{\Psi}}, \mathbf{D}$ and equivalence with the scalar boundary integral equations, the semi-implicit predictor-corrector iteration (`IsPredictorCorrectorLinearStep`, `IsDRBEMTimeStepSolution`), its concrete matrix linearization (`predictorCorrectorMatrix`, `predictorCorrectorNodalStep`) with global and local-ball `supVecNorm` contraction convergence and finite-step $\epsilon$-stopping guarantees (including a concrete 3-node Allen–Cahn instantiation), and the discrete $L_\infty$ and $\mathrm{RMS}$ error norms (Sections 2, 2.1, and 3).
  4. Smoothness, classical PDE and boundary-condition satisfaction, and collocation-node Green's boundary integral identities for all three analytical travelling-wave benchmark families in Section 3 (FitzHugh–Nagumo and real Newell–Whitehead in Example 1, time-dependent generalized FitzHugh–Nagumo in Example 2, and generalized Fisher for all $\alpha > 0$ including Fisher $\alpha = 1$ and Allen–Cahn $\alpha = 2$ in Example 3), together with counterexamples and adjusted formulations for the typographical statement discrepancies documented in `## Formalization Notes`.
- **Empirical simulation outputs outside formal scope**:
  Floating-point numerical error entries tabulated in Tables 1–3 and rendered curves in Figures 1–5 of Section 3 are empirical computational outputs rather than formal theorems; their defining discrete error norms (`linfError`, `rmsError`) and the exact benchmark solutions against which they are evaluated are formalized.

---

## Section-to-Module Mapping

| Source Section (`OneDimeDRBEM_for_NPDEs.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(3), Cases 1–4) & Section 2 Eq. (6) | [`ModelEquations.lean`](Papers/arxiv_2305_12210/ModelEquations.lean) | `timeDeriv`, `spaceDeriv`, `spaceLaplacian`, `parabolicResidual`, `IsClassicalParabolicSolutionOn`, `IsReactionSplitting`, `inhomogeneousSource`, `fitzhughNagumoReaction`, `newellWhiteheadReaction`, `fisherReaction`, `allenCahnReaction`, `generalizedFisherReaction` |
| Section 2 (Eqs. (4)–(14), fundamental solution, Green's identity, RBF particular solutions, grids) | [`BoundaryIntegral.lean`](Papers/arxiv_2305_12210/BoundaryIntegral.lean) | `laplaceFundamental`, `laplaceFundamentalDeriv`, `integral_laplaceFundamental_mul_deriv_deriv_eq_eval`, `boundaryJumpFactor`, `boundaryIntegralLHS`, `boundaryIntegralLHS_eq_integral`, `linearRBF`, `rbfParticular`, `deriv_deriv_rbfParticular`, `contDiff_two_rbfParticular`, `integral_rbfExpansion_mul_laplaceFundamental`, `drbemBoundaryIntegralEq`, `IsInteriorBoundaryGrid`, `uniformGrid` |
| Section 2 (Eqs. (15)–(24)), Section 2.1 (Eqs. (25)–(29)), & Section 3 Eq. (30) | [`MatrixDiscretization.lean`](Papers/arxiv_2305_12210/MatrixDiscretization.lean) | `rbfMatrix`, `isUnit_rbfMatrix_of_strictMono`, `rbfInterpCoeffs`, `rbfDerivMatrix`, `collocationDiffMatrix`, `greenSingleLayerMatrix`, `greenDoubleLayerMatrix`, `drbemMatrixD`, `drbemMatrixSystem_iff_boundaryIntegralEq`, `IsClassicalParabolicSolutionOn.drbemMatrixEq`, `drbemMatrixEq_quadratic_exact`, `discreteSourceVec`, `IsPredictorCorrectorLinearStep`, `IsDRBEMTimeStepSolution`, `SatisfiesStoppingCriterion`, `exists_stoppingCriterion_of_supVecNorm_contraction`, `linfError`, `rmsError` |
| Section 2.1 (Eqs. (25)–(29): concrete predictor-corrector linearization & contraction) | [`PredictorCorrector.lean`](Papers/arxiv_2305_12210/PredictorCorrector.lean) | `matrixInfNorm`, `supVecNorm_mulVec_le`, `predictorCorrectorMatrix`, `predictorCorrectorConstRHS`, `isPredictorCorrectorLinearStep_iff_predictorCorrectorMatrix_mulVec`, `predictorCorrectorSolvedVec`, `predictorCorrectorNodalStep`, `isDRBEMTimeStepSolution_iff_fixedPoint_predictorCorrectorNodalStep`, `existsUnique_isDRBEMTimeStepSolution_of_lipschitz`, `exists_isDRBEMTimeStepSolution_on_ball_of_localLipschitz`, `exists_isDRBEMTimeStepSolution_allenCahn_one_node` |
| Section 3.1–3.3 (Examples 1–3, Eqs. (31)–(38)) | [`ExactSolutions.lean`](Papers/arxiv_2305_12210/ExactSolutions.lean) | `fitzhughNagumoExact`, `isClassicalParabolicSolutionOn_fitzhughNagumoExact`, `isClassicalParabolicSolutionOn_newellWhiteheadExact`, `genFitzhughNagumoExact`, `isClassicalParabolicSolutionOn_genFitzhughNagumoExact`, `generalizedFisherExact`, `isClassicalParabolicSolutionOn_generalizedFisherExact`, `isClassicalParabolicSolutionOn_classicFisherExact`, `isClassicalParabolicSolutionOn_allenCahnExact` |
