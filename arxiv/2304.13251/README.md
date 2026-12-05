# Formalization of `arXiv:2304.13251v1`

Lean 4 formalization of Sankalp Tiwari and Anindya Chatterjee, *"Solution of planar elastic stress problems using stress basis functions"* (`arXiv:2304.13251v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `ManuscriptArXiv.tex` of `arXiv:2304.13251v1` (Tiwari & Chatterjee, *"Solution of planar elastic stress problems using stress basis functions"*). Each discrepancy is accompanied by an explicit compiling formal witness or counterexample in `Papers/arxiv_2304_13251/ErrataCounterexample.lean` (or `CesaroCompatibility.lean`) and, where applicable, the amended statement in the main modules.

---

### 1. Multiply-Connected Body-Force Planar Trace Principle (`ManuscriptArXiv.tex:1355`, Appendix C)

- **Source statement (`arXiv:2304.13251v1`, `L1355`)**: Appendix C asserts that for a multiply-connected planar homogeneous isotropic body subjected to a conservative body force $\bm{b} = -\nabla V$, the minimizer of $\mathcal{T}_b(\bm{\sigma}) = \int_\Omega (\bar{\sigma} - V/(1-\nu))^2\,dA$ over $\mathcal{Q}_b$ satisfies global strain compatibility (and therefore coincides with the true stress) *"provided the net force on each hole is individually zero"*, i.e. $\oint_{\Gamma_r} \bm{\tau}\,ds = \bm{0}$.
- **Note**: Integrating by parts against a residual perturbation $\bm{\eta} = \mathrm{airyStress}(\psi) \in \mathcal{Q}_R$ whose Airy potential $\psi$ has constant gradient $\bm{c}_r$ on each boundary component $\Gamma_r$ yields the exact identity (`bodyForce_trace_pairing_eq_sum_boundary` in `BodyForces.lean`):
  $$
  \int_\Omega \left(\bar{\sigma}^* - \frac{V}{1-\nu}\right) \bar{\eta}\,dA
  = \frac{1}{1-\nu} \sum_r \left\langle \bm{c}_r, \int_{\Gamma_r} (\bm{\tau} - V \bm{n})\,d\sigma \right\rangle.
  $$
  The extra boundary term $-\int_{\Gamma_r} V \bm{n}\,d\sigma$ does not generally vanish when $\int_{\Gamma_r} \bm{\tau}\,d\sigma = \bm{0}$. In particular, by the divergence theorem on the hole $H_r$, $\int_{\Gamma_r} V \bm{n}\,d\sigma = -\int_{H_r} \nabla V\,dA = \int_{H_r} \bm{b}\,dA$, which is nonzero whenever the body force has nonzero net integral over the hole (for instance constant gravity $\bm{b} = (0, -1)$ on an annulus).
- **Formal counterexample (`ErrataCounterexample.lean`)**: On the annulus $\Omega = \{x \in \mathbb{R}^2 : 1 \le \|x\| \le 2\}$ (`ceAnnulus`) with plane-strain parameters $Y = 1$, $\nu = 0$, potential $V(x, y) = y$ (`ceV`), and body force $\bm{b} = (0, -1)$ (`ceB`), we define the smooth displacement field
  $$
  \bm{u}_*(x, y) = \left(0, \frac{y^2}{2}\right) + \frac{1}{4}\left(\frac{xy}{r^2},\, -\frac{3}{2}\log(r^2) - \frac{x^2}{r^2}\right)
  $$
  (`ceDispStar`) and its compatible stress $\bm{\sigma}_* = \nabla_s \bm{u}_*$ (`ceStressStar`). We formally verify that:
  1. $\bm{\sigma}_*$ is smooth, symmetric, compatible (`ceStressStar_isCompatibleStrain`), and solves $\mathrm{div}\,\bm{\sigma}_* + \bm{b} = \bm{0}$ (`ceStressStar_isBodyForceStress`);
  2. the net traction force on the inner hole $\|x\| = 1$ vanishes identically: $\int_{\|x\|=1} \bm{\sigma}_* \bm{n}\,d\sigma = \bm{0}$ (`ceStressStar_inner_net_force_zero`);
  3. taking the smooth Airy potential $\psi(x, y) = \frac{1}{27} y (4 - r^2)^2 (2 r^2 + 1)$ (`cePsi`), the residual stress $\bm{\eta} = \mathrm{airyStress}(\psi)$ lies in $\mathcal{Q}_R$ (`ceEta_isResidualStress`), has positive trace energy (`ceEta_traceEnergy_pos`), and satisfies $\int_\Omega (\bar{\sigma}_* - V)\,\bar{\eta}\,dA = \mathrm{area}(B_1) = \pi > 0$ (`ceEta_cross_integral_pos`);
  4. consequently, there exists $c \in \mathbb{R}$ such that $\bm{\sigma}_* + c\bm{\eta} \in \mathcal{Q}_b$ and $\mathcal{T}_b(\bm{\sigma}_* + c\bm{\eta}) < \mathcal{T}_b(\bm{\sigma}_*)$ (`ceBodyForce_multiplyConnected_counterexample`). Thus the true compatible stress does not minimize $\mathcal{T}_b$ over $\mathcal{Q}_b$ under $\int_{\Gamma_r} \bm{\tau}\,d\sigma = \bm{0}$ alone.
- **Amended statement (`BodyForces.lean`)**: `bodyForceTracePrinciple_of_piecewise_const_gradient` proves global minimization of $\mathcal{T}_b$ under the exact corrected per-hole condition $\int_{\Gamma_r} (\bm{\tau} - V \bm{n})\,d\sigma = \bm{0}$ (which reduces to $\int_{\Gamma_r} \bm{\tau}\,d\sigma = \bm{0}$ when $V$ is constant on each $\Gamma_r$ or in the simply-connected case `bodyForceTracePrinciple_of_gradient_eq_zero`).

---

### 2. Sign of the Second Cesàro Integral $F_2$ (`ManuscriptArXiv.tex:370`, Proof of Theorem 2.1)

- **Source statement (`arXiv:2304.13251v1`, `L370`)**: Following the derivation of $F_1 = -\frac{1+\nu}{Y}\oint_{S_r} \tau_{r2}\,ds$ (`L366`), the text states $F_2 = -\frac{1+\nu}{Y}\oint_{S_r} \tau_{r1}\,ds$.
- **Note**: Using the paper's own tangent–normal orientation $n_1 = -t_2$, $n_2 = t_1$ (`L312`) and traction relation $-\sigma_{11} t_2 + \sigma_{12} t_1 = \tau_{r1}$ (`L314`), eliminating $\sigma_{12} t_1 = \sigma_{11} t_2 + \tau_{r1}$ inside $F_{2a} = \oint_{S_r}(\epsilon_{12}\,dx_1 + \epsilon_{22}\,dx_2)$ introduces $+\tau_{r1}$ rather than $-\tau_{r1}$. Consequently, the exact identity is
  $$
  F_2 = +\frac{1+\nu}{Y}\oint_{S_r} \tau_{r1}\,ds.
  $$
  This sign flip does not affect the conclusion of Theorem 2.1 when $\oint_{S_r} \bm{\tau}_r\,ds = \bm{0}$, since $+\frac{1+\nu}{Y}\cdot 0 = -\frac{1+\nu}{Y}\cdot 0 = 0$.
- **Formal verification and witness**: The amended identity is proved in `cesaroIntegral_F2_eq` (`CesaroCompatibility.lean`), and the sign discrepancy is witnessed explicitly by `cesaroIntegral_F2_sign_witness` (`CesaroCompatibility.lean`) and `ceF2a_integrand_identity` / `ceF2_sign_counterexample` (`ErrataCounterexample.lean`).

---

### 3. Example 2 Smooth Pressure Net Force (`ManuscriptArXiv.tex:699-709`, Section 5.1.2)

- **Source statement (`arXiv:2304.13251v1`, `L699-709`)**: For the smooth loading $\hat{p}(x) = 256 (x - 1/4)^2 (x - 3/4)^2$ on $[1/4, 3/4]$ (and $0$ elsewhere), the prose at `L699` describes it as *"keeping the net force on each edge the same as before"* (comparing with the discontinuous constant pressure $p = 1$ on $[1/4, 3/4]$, whose net force is $1/2$).
- **Note**: The exact integral of $\hat{p}$ over $[1/4, 3/4]$ is $4/15 \neq 1/2$ (while the peak value is $\hat{p}(1/2) = 1$, matching the peak of the discontinuous pressure rather than its integral).
- **Formal witness**: `ex2SmoothP_peak_and_integral` (`Examples.lean`) and `ceEx2SmoothP_integral_ne_half` (`ErrataCounterexample.lean`) prove $\int_{1/4}^{3/4} \hat{p}(x)\,dx = 4/15$ and $4/15 \neq 1/2$.

---

### 4. Example 3 Particular Stress Formula (`ManuscriptArXiv.tex:751-768`, Section 5.1.3)

- **Source statement (`arXiv:2304.13251v1`, `L760-768`)**: Substituting the Airy stress ansatz $\psi_p(r) = c_1 r + c_2 r^2 + c_3 r^3$ (`L761`) into the axisymmetric boundary-value system Eq. (40) (`L751-755`: $\sigma_{rrp}' + (\sigma_{rrp} - \sigma_{\theta\theta p})/r = 0$, $\sigma_{rrp}(r_a) = -1$, $\sigma_{rrp}(r_b) = \sigma_{\theta\theta p}(r_b) = 0$), line `L765` prints $\sigma_{rrp} = -(r_b - r)^2 / (r_b - r_a)^2$ and $\sigma_{\theta\theta p} = 2(r_b - r)/(r_b - r_a)^2$.
- **Note**: Solving Eq. (40) from $\psi_p = c_1 r + c_2 r^2 + c_3 r^3$ yields
  $$
  \sigma_{rrp}(r) = -\frac{r_a (r_b - r)^2}{r (r_b - r_a)^2}, \qquad
  \sigma_{\theta\theta p}(r) = \frac{2 r_a (r_b - r)}{(r_b - r_a)^2},
  $$
  with $c_1 = -r_a r_b^2 / (r_b - r_a)^2$, $c_2 = r_a r_b / (r_b - r_a)^2$, and $c_3 = -r_a / (3 (r_b - r_a)^2)$. The printed expressions at `L765` omit the factor $r_a/r$ in $\sigma_{rrp}$ and $r_a$ in $\sigma_{\theta\theta p}$, so their radial-equilibrium residual is $\frac{(r_b - r)(3r - r_b - 2)}{r(r_b - r_a)^2} \neq 0$.
- **Formal verification and witness**: `ex3_airy_matches`, `ex3_radial_ode_and_bc`, and `ex3Stress_tensorDiv_eq_zero` (`Examples.lean`) verify the repaired Airy solution, while `ceEx3Printed_violates_spIH` (`ErrataCounterexample.lean`) proves that the printed `L765` expressions fail Eq. (40) (evaluating to $-85/4 \neq 0$ at $r_a = 1/10, r_b = 3/10, r = 1/5$).

---

### 5. Example 5 Particular Stress and Cesàro Condition (`ManuscriptArXiv.tex:980-988`, Section 5.1.5)

- **Source statement (`arXiv:2304.13251v1`, `L980-988`)**: The text states that the four constants in $\bm{\sigma}_p$ (`L983-985`) *"are chosen to satisfy the boundary conditions"* (the Cesàro compatibility condition and traction boundary conditions).
- **Note**: While the particular stress $\bm{\sigma}_p$ (`L983-985`) satisfies the equilibrium ODEs and all four traction boundary conditions at $r_a = 1/10$ and $r_b = 3/10$ (which already uniquely determine the four integration constants, independent of $\nu$), it does not satisfy the Cesàro condition ($2\epsilon_{r\theta}(r_a) + \epsilon_{rr}(r_a) - r_a \epsilon_{\theta\theta}'(r_a) = 0$) at $Y = 1, \nu = 0.33$. (Note that $\bm{\sigma}_p$ is still a valid incompatible particular stress $\bm{\sigma}_p \in \mathcal{Q}$ for the strain-energy method, since $\bm{\sigma}_p$ is not required to satisfy strain compatibility.)
- **Formal witness**: `ex5_ode_and_bc` (`Examples.lean`) verifies the equilibrium ODEs and traction boundary conditions, while `ceEx5_violates_ceap` (`ErrataCounterexample.lean`) proves that the left-hand side of the Cesàro condition evaluates to $(1 + \nu)(9/10 - 19\nu/10)$, which equals $36309/100000 \neq 0$ at $Y = 1, \nu = 33/100$.

---

### 6. Minor Typographical Notes in Examples 6 and 8 (`ManuscriptArXiv.tex:1029-1031, 1145-1152`)

- **Example 6 (`L1029` vs. `L1031`)**: Line `1029` defines the parabolic traction profile on $[0, 0.5]$ as $f(x) = x(0.5 - x)$ (positive on $(0, 0.5)$), while line `1031` writes $f = x(x - 0.5)$ (its negation). Witnessed by `ceEx6_sign_mismatch` (`ErrataCounterexample.lean`); `Examples.lean` uses `x * (1 / 2 - x)` (`ex6TractionY`).
- **Example 8 (`L1145-1152`)**: The printed plane-strain orthotropic stress–strain law writes the off-diagonal coupling coefficients as $-\nu_{xy}(1+\nu_{xy})/Y_y$ in $\epsilon_{xx}$ and $-\nu_{xy}(1+\nu_{xy})/Y_x$ in $\epsilon_{yy}$. With the parameters $Y_x = 1, Y_y = 2, \nu_{xy} = 0.33, G_{xy} = 1$ (`L1161`), the resulting compliance tensor is not major-symmetric (`HasMajorSymm` holds iff $\nu_{xy}(1+\nu_{xy})/Y_y = \nu_{xy}(1+\nu_{xy})/Y_x$, proved in `hasMajorSymm_anisoCompliance_iff` in `Examples.lean`, and refuted for the paper's parameters in `ceAnisoCompliance_not_hasMajorSymm` in `ErrataCounterexample.lean`). Standard hyperelastic orthotropic plane-strain compliance requires reciprocal Poisson ratios so that the compliance matrix is symmetric (as required in Section 2.1 for major symmetry of $\bm{C}^{-1}$).

## Source & Attribution

- **Title**: *Solution of planar elastic stress problems using stress basis functions*
- **Author(s)**: Sankalp Tiwari, Anindya Chatterjee
- **Copyright**: Copyright © 2023 Sankalp Tiwari, Anindya Chatterjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13251 (`arXiv:2304.13251v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2304.13251v1` (`ManuscriptArXiv.tex`, 1,455 compiled lines).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2304_13251` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin d) ℝ` with Frobenius inner product, `Elasticity.FourthOrderTensor`, `Elasticity.IsHookeTensor`, `Elasticity.isotropicTensor`, `Elasticity.tensorDiv`, `Elasticity.saintVenantCompatibility`, `TauCeti.PDE.IsCompactSmoothDomain`, `TauCeti.PDE.gaussGreen_outward`, `TauCeti.Green`, `TauCeti.W1p`, and `IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner`).
- **Analytical vs. numerical scope**: Every variational principle, PDE/ODE derivation, compatibility identity, spectral basis existence proof, Galerkin system, convergence proof, and closed-form analytical formula in Examples 1–8 is formally proved. Finite-element/Abaqus numerical simulations, empirical convergence-rate slopes, and figure plots from Section 5 and Appendix A are outside the scope of symbolic theorem proving.
- **Statement discrepancies**: Six discrepancies in `arXiv:2304.13251v1` (most notably the multiply-connected body-force condition at `ManuscriptArXiv.tex:1355`, where the exact sufficient condition is $\int_{\Gamma_r} (\bm{\tau} - V \bm{n})\,d\sigma = \bm{0}$ rather than $\int_{\Gamma_r} \bm{\tau}\,d\sigma = \bm{0}$) are documented in [Formalization Notes](#formalization-notes) with amended theorems and explicit formal counterexamples in `ErrataCounterexample.lean` and `CesaroCompatibility.lean`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2304_13251.lean` | Root entrypoint re-exporting all nine submodules. |
| `Papers/arxiv_2304_13251/Defs.lean` | Planar trace `planarTrace`, boundary traction `stressTraction`, admissible spaces `IsRegularStressOn`, `IsTractionAdmissible` ($\tilde{\mathcal{Q}}$), `IsEquilibriumStress` ($\mathcal{Q}$), `IsResidualStress` ($\mathcal{Q}_R$), `IsBodyForceStress` ($\mathcal{Q}_b$), `IsCompatibleStrain`, plane-strain Hooke tensors `planeStrainCompliance`/`planeStrainStiffness` with coercivity bounds, energy functionals `strainEnergy`/`complianceBilin`/`traceEnergy`/`bodyForceTraceEnergy`, and tensor Gauss–Green integration by parts `gaussGreen_tensor_displacement`. |
| `Papers/arxiv_2304_13251/StrainEnergy.lean` | Augmented functional `tildeStrainEnergy` ($\tilde{\mathcal{E}}$), first variations in $\bm{\sigma}$ and $\bm{\mu}$, symmetric-matrix and vector Du Bois–Reymond lemmas, Euler–Lagrange equation (`eulerLagrange_tildeStrainEnergy`, Eq. (4)), compatible–residual orthogonality (`complianceBilin_eq_zero_of_isCompatibleStrain`), Pythagorean strain-energy identity, Lemma 1 (`strainEnergy_principle`), strict uniqueness (`eqOn_of_strainEnergy_eq`), and plane-strain specializations. |
| `Papers/arxiv_2304_13251/PlanarTrace.lean` | Airy stress tensor `airyStress`, divergence-free and Laplacian-trace identities, Theorem 3.1 via both general Gauss–Green IBP (`integral_inner_eq_integral_planarTrace_of_airyStress`, `integral_inner_eq_integral_planarTrace_of_starConvex`) and Appendix B Hessian IBP (`integral_hessian_mixed_eq_yy_xx`, `integral_hessian_mixed_eq_xx_yy`, `integral_inner_airyStress_eq_planarTrace_of_gradient_frontier_eq_zero`), star-convex Airy potential existence (`exists_airyPotential_of_starConvex`), augmented trace functional `tildeTraceEnergy`, Euler–Lagrange equation (`planarTrace_eulerLagrange_pointwise`), harmonicity $\Delta \bar{\sigma} = 0$ (`laplacian_planarTrace_eq_zero_of_eulerLagrange`), local Saint-Venant compatibility (`saintVenantCompatibility_planeStrain_eq_zero`), star-convex Saint-Venant theorem (`isCompatibleStrain_of_saintVenantCompatibility_starConvex`), and Theorem 2.1 global minimization and uniqueness (`planarTracePrinciple_min_of_boundary_pairing`, `planarTracePrinciple_unique_of_boundary_pairing`, `planarTracePrinciple_of_const_gradient_frontier`). |
| `Papers/arxiv_2304_13251/CesaroCompatibility.lean` | Cesàro tensor `cesaroCurlStrain` ($I_{ilj}$) and integrand `cesaroIntegrand` ($U_{ij}$), plane-strain simplification (`cesaroIntegrand_planeStrain_eq`), closedness of both rows (`isClosedOneFormOn_cesaroIntegrand`), homologous loop invariance (`cesaroIntegral_eq_of_windingNumber_eq`), closed-loop traction identities `cesaroIntegral_F1_eq` and repaired `cesaroIntegral_F2_eq`, zero-net-force compatibility (`cesaroIntegral_eq_zero_of_net_force_zero`), and constancy of $\nabla\psi$ on traction-free boundary curves (`gradient_airyStress_const_of_curveTraction_eq_zero`). |
| `Papers/arxiv_2304_13251/ResidualBasis.lean` | Sobolev residual-stress Hilbert space `residualStressH1Submodule` ($\mathcal{S}$, Appendix A), completeness, compactness of `residualStressL2InclL` via Rellich–Kondrachov, infinite-dimensionality via compactly supported Airy test functions on disjoint balls, Appendix A weak eigenvalue problem `IsWeakResidualEigenpair`, $L^2$/$H^1$ orthogonality (`residual_eigenproblem_orthogonality`, Appendix A), classical-to-weak bridge, and existence of the countable $L^2$-orthonormal residual Hilbert basis (`exists_residual_stress_hilbertBasis`). |
| `Papers/arxiv_2304_13251/GalerkinBasis.lean` | Section 3.1 strain-energy Galerkin matrix `galerkinComplianceMatrix`, symmetry and strict positive definiteness (`galerkinComplianceMatrix_posDef`, `galerkinComplianceMatrix_posDef_of_orthonormal`), normal equations, Céa quasi-optimality (`strainEnergy_galerkin_projection`), and strain-energy convergence (`strainEnergy_galerkin_convergence`); Section 3.2 planar-trace Galerkin diagonalization $M = I_N$ via Theorem 3.1 (`trace_galerkin_matrix_eq_one_of_airyStress`, `trace_galerkin_matrix_eq_one_of_starConvex`, `trace_galerkin_diagonal_eq`), trace-energy convergence (`traceEnergy_galerkin_convergence`), and induced strain-energy convergence (`strainEnergy_galerkin_convergence_of_trace`). |
| `Papers/arxiv_2304_13251/BodyForces.lean` | Example 4 and Appendix C body-force trace functional `tildeBodyForceTraceEnergy`, Euler–Lagrange equation (`eulerLagrange_tildeBodyForceTraceEnergy`), harmonicity (`laplacian_planarTrace_sub_potential_eq_zero`, `laplacian_planarTrace_add_divVec_eq_zero`), plane-strain Saint-Venant compatibility (`saintVenantCompatibility_planeStrain_bodyForce`), exact boundary pairing identity (`bodyForce_trace_pairing_eq_boundary`, `bodyForce_trace_pairing_eq_sum_boundary`), simply-connected and repaired multiply-connected trace principles (`bodyForceTracePrinciple_of_gradient_eq_zero`, `bodyForceTracePrinciple_of_piecewise_const_gradient`), and reduced Galerkin optimality (`bodyForce_galerkin_normal_eq`, `reducedBodyForceTraceEnergy_min_iff`, Eq. (42)). |
| `Papers/arxiv_2304_13251/Examples.lean` | Non-vacuity witnesses on disks and annuli, together with formal verification of the analytical stress fields, equilibrium PDEs/ODEs, boundary tractions, compatibility/incompatibility checks, and constitutive tensors across Examples 1–8 (Section 5). |
| `Papers/arxiv_2304_13251/ErrataCounterexample.lean` | Constructive counterexample on the annulus $1 \le \|x\| \le 2$ disproving the multiply-connected body-force claim at `ManuscriptArXiv.tex:1355` (`ceBodyForce_multiplyConnected_counterexample`), together with explicit formal witnesses for the five additional discrepancies in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Paper Reference (`ManuscriptArXiv.tex`, `arXiv:2304.13251v1`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1–2 (`L68-105`, Eqs. (1), (3)) | `planarTrace`, `stressTraction`, `IsRegularStressOn`, `IsTractionAdmissible`, `IsEquilibriumStress`, `IsResidualStress`, `strainEnergy`, `traceEnergy`, `planeStrainCompliance`, `planeStrainStiffness` |
| Lemma 1 (`L106-141`, Eqs. (2), (4)) | `tildeStrainEnergy`, `eulerLagrange_tildeStrainEnergy`, `tensorDiv_eq_zero_of_stationary_multiplier`, `strainEnergy_principle`, `eqOn_of_strainEnergy_eq`, `eqOn_of_isCompatibleStrain_isEquilibriumStress`, `strainEnergy_principle_planeStrain` |
| Theorem 2.1 (`L161-217`, Eqs. (6), (7), (9), (12)) | `tildeTraceEnergy`, `planarTrace_eulerLagrange_pointwise`, `laplacian_planarTrace_eq_zero_of_eulerLagrange`, `saintVenantCompatibility_planeStrain_eq_zero`, `isCompatibleStrain_of_saintVenantCompatibility_starConvex`, `planarTracePrinciple_min_of_boundary_pairing`, `planarTracePrinciple_unique_of_boundary_pairing`, `planarTracePrinciple_of_const_gradient_frontier` |
| Theorem 2.1 multiply-connected Cesàro proof (`L218-378`, Eqs. (13)–(21)) | `cesaroCurlStrain`, `cesaroIntegrand`, `cesaroIntegrand_planeStrain_eq`, `isClosedOneFormOn_cesaroIntegrand`, `cesaroIntegral_eq_of_windingNumber_eq`, `cesaroIntegral_F1_eq`, `cesaroIntegral_F2_eq` (sign repaired; see `## Formalization Notes`), `cesaroIntegral_eq_zero_of_net_force_zero`, `gradient_airyStress_const_of_curveTraction_eq_zero` |
| Sec. 3.1 (`L462-489`, Eqs. (28), (29), (32)) | `galerkinComplianceMatrix`, `galerkinComplianceRHS`, `galerkinComplianceMatrix_posDef`, `strainEnergy_galerkin_normal_eq`, `strainEnergy_galerkin_projection`, `strainEnergy_galerkin_convergence` |
| Theorem 3.1 & Appendix B (`L507-513`, `L1259-1309`) | `airyStress`, `integral_inner_eq_integral_planarTrace_of_airyStress`, `integral_inner_eq_integral_planarTrace_of_starConvex`, `integral_hessian_mixed_eq_yy_xx`, `integral_hessian_mixed_eq_xx_yy`, `integral_inner_airyStress_eq_planarTrace_of_gradient_frontier_eq_zero`, `planarTrace_normSq_eq_frobenius_normSq` |
| Sec. 3.2 (`L492-562`, Eqs. (31), (33)) | `galerkinTraceMatrix`, `galerkinTraceRHS`, `trace_galerkin_matrix_eq_one_of_airyStress`, `trace_galerkin_matrix_eq_one_of_starConvex`, `trace_galerkin_diagonal_eq`, `traceEnergy_galerkin_projection`, `traceEnergy_galerkin_convergence`, `strainEnergy_galerkin_convergence_of_trace` |
| Sec. 5 Examples 1–8 (`L565-1184`) | `ex1Stress_isEquilibriumStress`, `ex1Stress_laplacian_planarTrace_ne_zero`, `ex2SmoothP_peak_and_integral`, `ex3_radial_ode_and_bc` (repaired; see `## Formalization Notes`), `ex4_equilibrium_strips`, `polarM1_tensorDiv_eq_zero_iff`, `ex5_ode_and_bc`, `ex5_inner_net_force`, `ex6TractionY_properties`, `ex7Strain_formula_and_jump`, `ex7GradedY_continuous_and_pos`, `anisoCompliance`, `hasMajorSymm_anisoCompliance_iff` |
| Appendix A (`L1202-1247`) | `residualStressH1Submodule`, `isCompactOperator_residualStressL2InclL`, `not_finiteDimensional_rangeClosure_residualStressL2InclL`, `IsWeakResidualEigenpair`, `residual_eigenproblem_orthogonality`, `classical_residual_eigenproblem_weak`, `exists_residual_stress_hilbertBasis` |
| Example 4 & Appendix C (`L799-823`, `L1310-1383`, Eq. (42)) | `tildeBodyForceTraceEnergy`, `eulerLagrange_tildeBodyForceTraceEnergy`, `laplacian_planarTrace_sub_potential_eq_zero`, `laplacian_planarTrace_add_divVec_eq_zero`, `saintVenantCompatibility_planeStrain_bodyForce`, `bodyForce_trace_pairing_eq_sum_boundary`, `bodyForceTracePrinciple_of_gradient_eq_zero`, `bodyForceTracePrinciple_of_piecewise_const_gradient` (repaired; see `## Formalization Notes`), `bodyForce_galerkin_normal_eq`, `reducedBodyForceTraceEnergy_min_iff` |
