# Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in Large Corridors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Mohamed Ghattassi, Nader Masmoudi, and Eliot Pacherie**, *Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in Large Corridors* (`arXiv:2310.06449v2`), verified with zero `sorry`s using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in Large Corridors*
- **Author(s)**: Mohamed Ghattassi, Nader Masmoudi, Eliot Pacherie
- **Copyright**: Copyright © 2023 Mohamed Ghattassi, Nader Masmoudi, Eliot Pacherie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.06449 (`arXiv:2310.06449`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` ([Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper studies the forward-backward Generalized Hughes (GH) non-separable Mean-Field Games (MFG) PDE system on the infinite corridor $\mathbb{R}^2 \times [0, T]$ ($T > 0$) with saturation speed $f(\rho) = \rho_m - \rho$ and viscosity $\sigma \ge 0$:
$$\partial_t \rho - \nabla \cdot (\rho f(\rho)^2 \nabla \phi) - \sigma \Delta \rho = 0, \qquad \partial_t \phi - \frac{1}{2} f(\rho)^2 |\nabla \phi|^2 + \sigma \Delta \phi + \frac{1}{2} = 0,$$
with initial density $\rho(\cdot, 0) = \rho_0$ and terminal value function $\phi(\cdot, T) = \phi_T$. Around the constant-flow equilibrium $(\bar{\rho}, x_1 / f(\bar{\rho}))$ in the subcritical Lasry–Lions regime $0 < \bar{\rho} < \rho_m / 2$:

1. **Linear inviscid stability (Proposition 1.1)**: Explicit spectral diagonalization of the $2 \times 2$ Fourier symbol $A(\xi)$, forward-backward boundary compatibility on $[0, T]$, interior spatial real-analyticity on $(0, T)$, and uniform-in-$T$ $(1 + t)^{-1}$ / $(1 + T - t)^{-1}$ ($L^2$) and $(1 + t)^{-2}$ / $(1 + T - t)^{-2}$ ($L^\infty$) decay rates from $L^1 \cap L^\infty$ Fourier data.
2. **Nonlinear inviscid stability (Theorem 1.2)**: Complete Japanese-bracket $(1 + \|\xi\|)^3$ forward-backward weighted Fourier algebra, Duhamel contraction fixed point, separated $(\varepsilon_1, \varepsilon_2)$ split-weight propagation, spatial real-analyticity on $(0, T)$, and uniform-in-$T$ algebraic $L^2$ / $L^\infty$ decay rates, both for the paper's perturbation system and lifted to `IsGHSystemSol`.
3. **Viscous stability and vanishing-viscosity limit (Theorem 1.3)**: Uniform-in-$(\sigma, T)$ spectral and BVP estimates for $A_\sigma(\xi)$ ($\sigma > 0$), viscous Banach fixed-point stability controlling $\|\psi_\sigma\| + \|\nabla \varphi_\sigma\| + \sigma \|\nabla^2 \varphi_\sigma\|$ in $L^2$ and $L^\infty$, tame Moser $k = 5$ propagation, and quantitative $O(\sigma)$ uniform-on-$[0, T]$ convergence $(\psi_\sigma, \nabla \varphi_\sigma) \to (\psi, \nabla \varphi)$ in $L^2 \cap L^\infty$ as $\sigma \to 0^+$.
4. **Planar wave analysis (Lemmas 1.4 and 1.5)**: Existence of non-decaying planar wave solutions in the supercritical regime $\rho_m / 2 < \bar{\rho} < \rho_m$ ($\beta = 2$), non-existence in the subcritical regime $0 < \bar{\rho} < \rho_m / 2$, and existence for all non-zero spatial wavevectors $(a, b) \neq (0, 0)$ in the aggregation regime $\beta = 0$.

## Module Architecture

All declarations reside inside `namespace Papers.arxiv_2310_06449` across the 22 modules under `Papers/arxiv_2310_06449/`:

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2310_06449/Defs.lean) | $\mathbb{R}^2$ differential operators, angular-frequency Fourier transform, GH MFG PDE systems (`IsGHSystemSol`, `IsGHBetaZeroSol`), perturbation systems (`IsPerturbationSol`, `IsLinearInviscidSol`, `IsLinearBetaZeroSol`), and weighted Fourier norms `weightedFourierNorm` |
| [PlanarWaves.lean](Papers/arxiv_2310_06449/PlanarWaves.lean) | Stationary constant-flow solutions, exact perturbation Taylor expansions (`density_perturbation_expansion`, `hjb_perturbation_expansion`), and Lemmas 1.4–1.5 (`exists_planarWave_supercritical`, `not_exists_planarWave_subcritical`, `exists_planarWave_betaZero`) |
| [LinearSymbol.lean](Papers/arxiv_2310_06449/LinearSymbol.lean) | Characteristic frequency $\theta(\xi)$ ellipticity, Lemma 2.1 (`linearSymbol_eq_conj_diag`), Lemma 2.2 (`linearFourier_solves_ode_and_bvp`), Lemma 2.3 (`linearFourier_pointwise_decay`), and conjugate symmetry |
| [FourierCalculus.lean](Papers/arxiv_2310_06449/FourierCalculus.lean) | Conjugate symmetry `IsConjSymm`, `fourierInvHatReal` spatial derivatives, gradient, Hessian, Laplacian, and Fourier inversion |
| [FourierDecay.lean](Papers/arxiv_2310_06449/FourierDecay.lean) | Physical $L^2(\mathbb{R}^2)$ and $L^\infty(\mathbb{R}^2)$ split algebraic decay bounds from $L^1 \cap L^\infty$ Fourier profiles |
| [LinearInviscidSol.lean](Papers/arxiv_2310_06449/LinearInviscidSol.lean) | Explicit Fourier-reconstructed classical solution `(linearSolPsi, linearSolPhi)` of `IsLinearInviscidSol` |
| [LinearInviscid.lean](Papers/arxiv_2310_06449/LinearInviscid.lean) | Proposition 1.1 (`linearInviscid_stability`): existence, uniqueness, interior analyticity, and uniform-in-$T$ $L^2$ / $L^\infty$ decay |
| [WeightedConvolution.lean](Papers/arxiv_2310_06449/WeightedConvolution.lean) | Japanese-bracket convolution bounds, Lemma 3.2 (`weightedFourierNorm_fourierHat_mul_le`, `weightedFourierNorm_freqConv_le`), separated `fbSplitWeight` algebra, and $k = 5$ tame convolution |
| [WeightedDuhamel.lean](Papers/arxiv_2310_06449/WeightedDuhamel.lean) | Carathéodory measurability, Lemma 3.3 (`exists_forwardDuhamel_exp_bound`, forward/backward/viscous Duhamel bounds), complete Banach space `WeightedFourierPair`, and spatial real-analyticity (`analyticOnNhd_fourierInvHatReal`) |
| [NonlinearOps.lean](Papers/arxiv_2310_06449/NonlinearOps.lean) | Frequency-space nonlinearities `nl1Hat`, `nl2HatGen`, `nl2Hat`, `nl2HatGH`, `fbSplitWeight` bounds, quartic Lipschitz estimates, and tame $k = 5$ bounds |
| [NonlinearDuhamel.lean](Papers/arxiv_2310_06449/NonlinearDuhamel.lean) | Lemma 3.1 (`duhamelS1`, `duhamelS2`, `inhomogFourier_solves_ode_and_bvp`) and Lemma 3.4 (`eigenMatrix_weightedFourierNorm_le`) |
| [NonlinearDuhamelBounds.lean](Papers/arxiv_2310_06449/NonlinearDuhamelBounds.lean) | Lemma 3.5 nonlinear Duhamel operator and Lipschitz estimates (`duhamelS_weightedFourierNorm_le`, `duhamel_to_inhomog_pt_le`) |
| [NonlinearFixedPoint.lean](Papers/arxiv_2310_06449/NonlinearFixedPoint.lean) | Inviscid Banach contraction map `nonlinearDuhamelMap` and conjugate-symmetric fixed point `exists_inviscidFixedPointPair` |
| [InviscidSplitWeight.lean](Papers/arxiv_2310_06449/InviscidSplitWeight.lean) | Separated $(\varepsilon_1, \varepsilon_2)$ `fbSplitWeight` fixed-point propagation (`exists_inviscidFixedPointPair_fbSplitWeight`) and uniqueness radius |
| [ViscousSymbol.lean](Papers/arxiv_2310_06449/ViscousSymbol.lean) | Principal right-half-plane square root, viscous symbol $A_\sigma(\xi)$ diagonalization, uniform $\operatorname{Re}\theta_\sigma(\xi)$ and $|D_\sigma(\xi)|$ bounds, and viscous linear/inhomogeneous BVP theory |
| [FourierPhysicalBridge.lean](Papers/arxiv_2310_06449/FourierPhysicalBridge.lean) | Generalized perturbation PDE `IsPerturbationGenSol`, lifting to `IsGHSystemSol`, and physical PDE reconstruction `isPerturbationGenSol_of_fourierBVP` ($\sigma \ge 0$) |
| [PhysicalSplitDecay.lean](Papers/arxiv_2310_06449/PhysicalSplitDecay.lean) | Unified physical $L^2$ / $L^\infty$ decay for $\psi$, $\nabla \varphi$, and viscous Hessian $\sigma \nabla^2 \varphi_\sigma$ (`physical_decay_of_fbSplitWeight`, `viscous_hessian_decay_of_fbSplitWeight`) |
| [NonlinearInviscid.lean](Papers/arxiv_2310_06449/NonlinearInviscid.lean) | Theorem 1.2 (`nonlinearInviscid_stability`), exact GH corollary (`nonlinearInviscid_ghSystem_stability`), and smooth non-zero Gaussian data witness (`exists_nonzero_nonlinearInviscid_data`) |
| [ViscousDuhamel.lean](Papers/arxiv_2310_06449/ViscousDuhamel.lean) | Complete viscous Banach space `ViscousFourierPair`, nonexpansive inviscid projection, unified `fbSplitWeight` inhomogeneous bounds, and contraction map `viscousDuhamelMap` |
| [ViscousFixedPoint.lean](Papers/arxiv_2310_06449/ViscousFixedPoint.lean) | Viscous Banach fixed point with tame $k = 5$ Moser propagation (`exists_viscousFixedPointPair_fbSplitWeight`) and Lemma 4.1 (`viscous_perturbation_stability_bare`, `viscous_perturbation_stability`, `viscous_ghSystem_stability`) |
| [ViscousErrorBounds.lean](Papers/arxiv_2310_06449/ViscousErrorBounds.lean) | Section 4.2 viscosity-error Duhamel operators $\tilde{S}_1, \tilde{S}_2$ (`tildeS_weightedFourierNorm_le`), pointwise $k = 5$ upgrades, and radius-parameterized well-posedness helpers |
| [ViscousStability.lean](Papers/arxiv_2310_06449/ViscousStability.lean) | Theorem 1.3 (`viscous_stability_and_vanishing_viscosity`), quantitative $O(\sigma)$ rate (`viscous_vanishing_rate_gen`), GH corollary (`viscous_ghSystem_vanishing_viscosity`), and Gaussian data witness (`exists_nonzero_viscous_vanishing_data`) |

## 1:1 Source-to-Lean Correspondence

| Paper Item | Description | Primary Lean Declarations | Module |
| :--- | :--- | :--- | :--- |
| Eq. (1.1)–(1.4), (1.11)–(1.19) | GH MFG systems ($\beta = 2$, $\beta = 0$) and constant-flow equilibria | `ghHamiltonian`, `IsGHSystemSol`, `IsGHBetaZeroSol`, `stationarySol_isGHSystemSol`, `stationaryBetaZero_isGHBetaZeroSol` | `Defs`, `PlanarWaves` |
| Eq. (1.20)–(1.22) | Perturbation PDE system around $(\bar{\rho}, x_1 / f(\bar{\rho}))$ | `nl1`, `nl2`, `IsPerturbationSol`, `IsPerturbationGenSol`, `density_perturbation_expansion`, `hjb_perturbation_expansion` | `Defs`, `PlanarWaves`, `FourierPhysicalBridge` |
| **Proposition 1.1** (Sec. 1.2.1) | Linear inviscid stability and uniform-in-$T$ $L^2$ / $L^\infty$ decay | `linearInviscid_stability`, `IsFourierLinearInviscidSol` | `LinearInviscid` |
| **Theorem 1.2** (Sec. 1.2.2) | Nonlinear inviscid stability, spatial analyticity, and $L^2$ / $L^\infty$ decay | `nonlinearInviscid_stability`, `nonlinearInviscid_ghSystem_stability`, `exists_nonzero_nonlinearInviscid_data` | `NonlinearInviscid` |
| **Theorem 1.3** (Sec. 1.3) | Viscous stability ($\sigma > 0$) and uniform vanishing-viscosity limit $\sigma \to 0^+$ | `viscous_stability_and_vanishing_viscosity`, `viscous_vanishing_rate_gen`, `viscous_ghSystem_vanishing_viscosity`, `exists_nonzero_viscous_vanishing_data` | `ViscousStability` |
| **Lemma 1.4** (Sec. 1.4) | Supercritical planar waves ($\bar{\rho} > \rho_m / 2$) and subcritical absence | `exists_planarWave_supercritical`, `not_exists_planarWave_subcritical` | `PlanarWaves` |
| **Lemma 1.5** (Sec. 1.4) | Planar waves for $\beta = 0$ at non-zero spatial wavevectors | `exists_planarWave_betaZero`, `not_exists_planarWave_betaZero_zero_freq` | `PlanarWaves` |
| **Lemma 2.1** (Sec. 2.1) | Eigenvalues, eigenvectors, and diagonalization of $A(\xi)$ | `linearSymbol_mulVec_eigenVec1`, `linearSymbol_mulVec_eigenVec2`, `eigenMatrix_mul_inv`, `linearSymbol_eq_conj_diag` | `LinearSymbol` |
| **Lemma 2.2** (Sec. 2.2) | Forward-backward Fourier BVP amplitudes $(\hat{u}_0, \hat{v}_T)$ and solvability | `linearModeU0`, `linearModeVT`, `linearFourier_solves_ode_and_bvp` | `LinearSymbol` |
| **Lemma 2.3** (Sec. 2.3) | Pointwise exponential forward-backward decay of $(\hat{\psi}, \xi \hat{\varphi})$ | `linearFourier_pointwise_decay`, `linearFourier_pointwise_decay_rate` | `LinearSymbol` |
| **Lemma 3.1** (Sec. 3.1) | Inhomogeneous forward-backward Duhamel formulation ($S_1, S_2$) | `duhamelS1`, `duhamelS2`, `inhomogFourier_solves_ode_and_bvp` | `NonlinearDuhamel` |
| **Lemma 3.2** (Sec. 3.2) | Weighted Fourier Banach algebra convolution bound $\|\widehat{fg}\| \le K \|\hat{f}\| \|\hat{g}\|$ | `weightedFourierNorm_fourierHat_mul_le`, `weightedFourierNorm_freqConv_le`, `fbSplitWeight_mul_le` | `WeightedConvolution` |
| **Lemma 3.3** (Sec. 3.2) | Weighted forward/backward Duhamel kernel bounds | `exists_forwardDuhamel_exp_bound`, `weightedFourierNorm_forwardDuhamel_exp_le`, `weightedFourierNorm_backwardDuhamel_le` | `WeightedDuhamel` |
| **Lemma 3.4** (Sec. 3.3.1) | Weighted change-of-basis estimate $\|\hat{\psi}\| + \|\widehat{\nabla \varphi}\| \le K (\|\xi \hat{u}\| + \|\xi \hat{v}\|)$ | `eigenMatrix_weightedFourierNorm_le` | `NonlinearDuhamel` |
| **Lemma 3.5** (Sec. 3.3.2) | Quartic Duhamel bound and contraction on small weighted Fourier balls | `duhamelS_weightedFourierNorm_le`, `exists_nonlinearDuhamelMap_consts`, `exists_inviscidFixedPointPair` | `NonlinearDuhamelBounds`, `NonlinearFixedPoint` |
| **Lemma 4.1** (Sec. 4.1) | Viscous well-posedness and uniform $(\sigma, T)$ $L^2$ / $L^\infty$ decay ($\sigma > 0$) | `viscous_perturbation_stability_bare`, `viscous_perturbation_stability`, `exists_viscousFixedPointPair_fbSplitWeight`, `tildeS_weightedFourierNorm_le` | `ViscousFixedPoint`, `ViscousErrorBounds` |

See [Formalization Notes](#formalization-notes) for collegial notes on minor typographical formulas in the source preprint and their machine-checked repairs, as well as formalization-scope notes for the classical Bochner-integral Fourier setup.

## Formalization Notes

### Source Preprint Notes and Formalization Repairs (`arXiv:2310.06449v2`)

During the machine-checked formalization of *Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in Large Corridors* (`arXiv:2310.06449v2`), several minor algebraic and typographical discrepancies were identified in intermediate formulas and boundary conditions. None of these affect the main stability conclusions of the paper (Proposition 1.1, Theorem 1.2, Theorem 1.3, and Lemma 1.4). Each item below is accompanied by a machine-checked counterexample to the literal printed formula together with the repaired theorem.

---

### 1. Quadratic $\psi^2$ Coefficient in the HJB Perturbation Expansion (Eq. (1.21) / Section 3.1)

- **Source text**: Expanding the $\beta = 2$ Hamilton–Jacobi–Bellman equation around $(\bar{\rho}, x_1 / f(\bar{\rho}))$ prints the quadratic density term in Eq. (1.21) (and in $\mathrm{NL}_2$, Section 3.1) as $\frac{1}{2 f(\bar{\rho})} \psi^2$.
- **Exact identity**: Because $|\nabla(x_1 / f(\bar{\rho}) + \varphi)|^2 = f(\bar{\rho})^{-2} + 2 f(\bar{\rho})^{-1} \partial_x \varphi + |\nabla \varphi|^2$ and $f(\bar{\rho} + \psi)^2 = (f(\bar{\rho}) - \psi)^2$, the exact $\psi^2$ coefficient in $\frac{1}{2} f(\bar{\rho} + \psi)^2 |\nabla \phi|^2 - \frac{1}{2}$ is $\frac{1}{2 f(\bar{\rho})^2} \psi^2$, differing by $(\frac{1}{2 f(\bar{\rho})^2} - \frac{1}{2 f(\bar{\rho})}) \psi^2$ whenever $f(\bar{\rho}) \neq 1$.
- **Lean formalization**: `hjb_perturbation_expansion` and `hjb_perturbation_discrepancy_witness` ([PlanarWaves.lean](Papers/arxiv_2310_06449/PlanarWaves.lean)) prove the exact residual and exhibit a subcritical witness ($\rho_m = 3, \bar{\rho} = 1/2$). The nonlinear stability analysis is parameterized over an arbitrary $\psi^2$ coefficient `cPsiSq : ℝ` (`IsPerturbationGenSol`), simultaneously proving Theorem 1.2 and Theorem 1.3 for the literal printed perturbation system (`cPsiSq = 1 / (2 * f(ρbar))`, `nonlinearInviscid_stability`, `viscous_stability_and_vanishing_viscosity`) and lifting directly to exact solutions of the unperturbed Generalized Hughes PDE system (`cPsiSq = 1 / (2 * f(ρbar)^2)`, `nonlinearInviscid_ghSystem_stability`, `viscous_ghSystem_stability`, `viscous_ghSystem_vanishing_viscosity`).
- **Additional minor print typo in Section 3.1**: In the display for $\mathrm{NL}_1$ (`PaperStabGMP.tex`, line 796), $(\bar{\rho} + \rho)\psi^2$ is a typographical slip for $(\bar{\rho} + \psi)\psi^2$ as correctly written in Eq. (1.20) and line 1030.

---

### 2. Zero Spatial Wavevector $(a, b) = (0, 0)$ in Lemma 1.5 (Section 1.4)

- **Source text**: Lemma 1.5 quantifies over "any $a, b \in \mathbb{R}$" and asserts the existence of $A, B \in \mathbb{R}$ with $A B \neq 0$ and $c \in \mathbb{R}$ solving the linearized $\beta = 0$ system.
- **Exact condition**: At $(a, b) = (0, 0)$, the second equation $\partial_t \varphi - f(\bar{\rho}) \partial_x \varphi - f(\bar{\rho}) \psi = 0$ reduces to $(B c - f(\bar{\rho}) A) \cos(c t) = 0$ while the first equation $\partial_t \psi = 0$ forces $-A c \sin(c t) = 0$; for $0 < \bar{\rho} < \rho_m$ and $T > 0$, both cases $c = 0$ and $c \neq 0$ force $A = 0$ and hence $A B = 0$.
- **Lean formalization**: `not_exists_planarWave_betaZero_zero_freq` and `planarWave_betaZero_zero_freq_counterexample` ([PlanarWaves.lean](Papers/arxiv_2310_06449/PlanarWaves.lean)) prove non-existence at $(a, b) = (0, 0)$, while `exists_planarWave_betaZero` proves Lemma 1.5 for every non-zero wavevector $a \neq 0 \lor b \neq 0$.

---

### 3. Factor of $1/2$ in the Second Column of $P(\xi)^{-1}$ in Lemma 2.1 (Section 2.1)

- **Source text**: Lemma 2.1 prints the second column of $P(\xi)^{-1}$ with denominator $\theta(\xi)$ rather than $2\theta(\xi)$ (note that Section 4.1 correctly writes $(\theta_\sigma(\xi)/2 \mp i \bar{\rho} \xi_1 \mp \sigma |\xi|^2) / \theta_\sigma(\xi)$ for $P_\sigma^{-1}$).
- **Exact formula**: Since $\det P(\xi) = f(\bar{\rho}) \theta(\xi)$, inverting $P(\xi)$ gives entries $\frac{\theta(\xi) \mp 2 i \bar{\rho} \xi_1}{2 \theta(\xi)}$ in the second column; without the factor $1/2$, $(P(\xi) P_{\mathrm{source}}^{-1})_{2,2} = 2 \neq 1$.
- **Lean formalization**: `eigenMatrix_mul_source_ne_one` ([LinearSymbol.lean](Papers/arxiv_2310_06449/LinearSymbol.lean)) disproves the unhalved matrix at $\xi = e_1$, and `eigenMatrix_mul_inv` / `linearSymbol_eq_conj_diag` prove $P(\xi) P(\xi)^{-1} = I_2$ and $A(\xi) = P(\xi) \operatorname{diag}(\lambda_1, \lambda_2) P(\xi)^{-1}$ with `eigenMatrixInv`.

---

### 4. Prefactor and Terminal Weight in $(\hat{u}_0, \hat{v}_T)$ in Lemma 2.2 (Section 2.2)

- **Source text**: In Lemma 2.2, the outer numerator prefactor is printed as $\theta(\xi)^2 + 4 \bar{\rho} \xi_1^2$ (missing the square on $\bar{\rho}$, cf. lines 668 and 702) and the $\hat{\varphi}_T(\xi)$ terms carry an extra factor of $2$ inherited from the unhalved second column of $P^{-1}$, which makes $\hat{\varphi}(\xi, T) = 2 \hat{\varphi}_T(\xi)$ at $\xi = e_2, \hat{\psi}_0 = 0$.
- **Lean formalization**: `linearFourierPhi_source_terminal_ne` ([LinearSymbol.lean](Papers/arxiv_2310_06449/LinearSymbol.lean)) proves that the literal printed amplitudes evaluate to $\hat{\varphi}(e_2, T) = 2 \neq 1 = \hat{\varphi}_T(e_2)$, and `linearFourier_solves_ode_and_bvp` proves existence and uniqueness on $[0, T]$ with the repaired amplitudes `linearModeU0` and `linearModeVT`.

---

### 5. Backward Duhamel Integral Limit, Propagator Exponent, and Boundary Coupling in Lemma 3.1 (Section 3.1)

- **Source text**: In Lemma 3.1 (`PaperStabGMP.tex`, lines 853–880), the backward Duhamel operator is printed with upper integration limit $T - t$ as $\int_T^{T-t} e^{\lambda_2(\xi)(T - t - s)} \cdots ds$, the homogeneous backward propagator is written $e^{\lambda_1(\xi)(T - t)} |\xi| \hat{v}_T(\xi)$ instead of $e^{-\lambda_2(\xi)(T - t)} |\xi| \hat{v}_T(\xi)$, and $(\hat{u}_0, \hat{v}_T)$ must absorb the boundary traces $S_2(\xi, 0)$ and $S_1(\xi, T)$ to match $(\hat{\psi}_0, \hat{\varphi}_T)$. The same upper integration limit $\int_T^{T-t}$ reappears in $\tilde{S}_2$ in Section 4.2 (line 1359).
- **Lean formalization**: `backward_propagator_source_disproof` and `duhamelS2_source_terminal_disproof` ([NonlinearDuhamel.lean](Papers/arxiv_2310_06449/NonlinearDuhamel.lean)) and `tildeS2_source_terminal_disproof` ([ViscousErrorBounds.lean](Papers/arxiv_2310_06449/ViscousErrorBounds.lean)) prove that the literal expressions fail the backward ODE and fail to vanish at $t = T$. The repaired operators `duhamelS2` and `tildeS2` integrate $-\int_t^T e^{-\lambda_2(\xi)(s - t)} \cdots ds$, and `inhomogFourier_solves_ode_and_bvp` proves exact BVP equivalence and uniqueness on $[0, T]$ using `inhomogEffPsi0` and `inhomogEffPhiT`.

---

### 6. Split-Weight Product Constant $\min(\varepsilon_1, \varepsilon_2)$ vs. $\varepsilon_1 + \varepsilon_2$ (Section 3.3.3)

- **Source text**: At the end of Section 3.3.3 (`PaperStabGMP.tex`, lines 1093–1097), the product of two $(\varepsilon_1, \varepsilon_2)$-weighted decay factors is bounded by $K \min(\varepsilon_1, \varepsilon_2) (\varepsilon_1 e^{-c|\xi|t} + \varepsilon_2 e^{-c|\xi|(T-t)})$.
- **Exact bound**: When $\varepsilon_1 > 0$ and $\varepsilon_2 = 0$ (purely initial perturbation), the left-hand side equals $\varepsilon_1^2 e^{-c(|\nu| + |\xi - \nu|)t} > 0$, whereas $\min(\varepsilon_1, \varepsilon_2) = 0$. Replacing $\min(\varepsilon_1, \varepsilon_2)$ by $\varepsilon_1 + \varepsilon_2$ holds for all $\varepsilon_1, \varepsilon_2 \ge 0$ and yields the stated separated $L^2$ and $L^\infty$ bounds (Eqs. (1.28)–(1.29)) whenever $\varepsilon_1 + \varepsilon_2 \le \varepsilon_0$.
- **Lean formalization**: `not_exists_fbSplitWeight_min_bound` ([NonlinearOps.lean](Papers/arxiv_2310_06449/NonlinearOps.lean)) disproves the $\min(\varepsilon_1, \varepsilon_2)$ bound, and `fbSplitWeight_mul_le` ([WeightedConvolution.lean](Papers/arxiv_2310_06449/WeightedConvolution.lean)) proves the $(\varepsilon_1 + \varepsilon_2)$ bound used in `exists_inviscidFixedPointPair_fbSplitWeight`.

---

### 7. Initial-Data Weight $(1 + \sigma |\xi|)$ in Lemma 4.1 (Section 4.1)

- **Source text**: Theorem 1.3 (lines 360–378) includes the factor $(1 + \sigma |\xi|)$ on $\hat{\psi}_0$ in both the smallness hypothesis and the right-hand sides of Eqs. (1.30)–(1.31), whereas Lemma 4.1 (lines 1109–1132) omits $(1 + \sigma |\xi|)$ in the smallness hypothesis while retaining $(1 + \sigma |\xi|)$ on the right-hand sides of the estimates.
- **Exact relationship**: For fixed $\sigma > 0$, $(1 + |\xi|)^3 \hat{\psi}_0 \in L^\infty(\mathbb{R}^2)$ does not imply $(1 + |\xi|)^3 (1 + \sigma |\xi|) \hat{\psi}_0 \in L^\infty(\mathbb{R}^2)$; however, the viscous linear estimate in Section 4.1 actually requires only the bare weight $(1 + |\xi|)^3 \hat{\psi}_0$ in *both* the hypothesis and the decay bound, which immediately implies Theorem 1.3's $(1 + \sigma |\xi|)$-weighted form as well.
- **Lean formalization**: `not_viscous_psi0_weight_dominated` ([ViscousDuhamel.lean](Papers/arxiv_2310_06449/ViscousDuhamel.lean)) exhibits a continuous conjugate-symmetric integrable profile with bounded $(1 + \|\xi\|)^3 \hat{\psi}_0$ and unbounded $(1 + \|\xi\|)^3 (1 + \sigma \|\xi\|) \hat{\psi}_0$, while `viscous_perturbation_stability_bare` and `viscous_perturbation_stability` ([ViscousFixedPoint.lean](Papers/arxiv_2310_06449/ViscousFixedPoint.lean)) prove both the sharper bare-$\hat{\psi}_0$ version and the $(1 + \sigma \|\xi\|)$-weighted version of Lemma 4.1.

---

### 8. Tame $k = 5$ Viscous Norm Propagation in the Vanishing-Viscosity Proof (Section 4.2)

- **Source text**: In Section 4.2 (`PaperStabGMP.tex`, lines 1380–1385), the intermediate estimate writes $\|(1 + \sigma |\xi|) \hat{\psi}_\sigma\|_5 + \|(|\xi| + \sigma |\xi|^2) \hat{\varphi}_\sigma\|_5 \le K \varepsilon_0$, whereas the viscous linear kernel only gains one power of $(|\xi| + \sigma |\xi|^2)$ against $\mathrm{NL}_1$ (giving uniform control of $\|\hat{\psi}_\sigma\|_5 + \|(|\xi| + \sigma |\xi|^2) \hat{\varphi}_\sigma\|_5$ rather than $\sigma \|\xi\| \|\hat{\psi}_\sigma\|_5$), and Theorem 1.3's hypothesis (lines 381–382) assumes finiteness rather than $\varepsilon_0$-smallness of the higher-order norms $\|(1 + |\xi|)^5 \hat{\psi}_0\|_{L^\infty} + \|(1 + |\xi|)^7 \hat{\varphi}_T\|_{L^\infty} < +\infty$.
- **Exact estimate**: Fortunately, bounding $\|\tilde{S}_1\|_3 + \|\tilde{S}_2\|_3$ requires only $\|\hat{\psi}_\sigma\|_5 + \|\xi \hat{\varphi}_\sigma\|_5$ (since $|\xi| |P(\xi)^{-1} (\widehat{\Delta \psi_\sigma}, -\widehat{\Delta \varphi_\sigma})| \lesssim |\xi|^2 |\hat{\psi}_\sigma| + |\xi|^3 |\hat{\varphi}_\sigma| \le (1 + |\xi|)^2 (|\hat{\psi}_\sigma| + |\xi| |\hat{\varphi}_\sigma|)$), and because the nonlinearity is tame in $\|\cdot\|_5$ once $\|\cdot\|_3 \le R_{\mathrm{visc}}$ is small, finite $k = 5, 7$ initial/terminal norms suffice without requiring them to be $\le \varepsilon_0$, with $(|\xi| + \sigma |\xi|^2) \le (1 + \sigma)(1 + |\xi|)^2$ absorbed for $0 < \sigma < \sigma_0$.
- **Lean formalization**: `tildeS_weightedFourierNorm_le` ([ViscousErrorBounds.lean](Papers/arxiv_2310_06449/ViscousErrorBounds.lean)) proves $\|\tilde{S}_1\|_3 + \|\tilde{S}_2\|_3 \le K (\|\hat{\psi}_\sigma\|_5 + \|\|\xi\| \hat{\varphi}_\sigma\|_5)$, `exists_viscousFixedPointPair_fbSplitWeight` ([ViscousFixedPoint.lean](Papers/arxiv_2310_06449/ViscousFixedPoint.lean)) proves tame Moser $k = 5$ propagation along Picard iterates, and `viscous_stability_and_vanishing_viscosity` ([ViscousStability.lean](Papers/arxiv_2310_06449/ViscousStability.lean)) proves quantitative $O(\sigma)$ and uniform $\sigma \to 0^+$ convergence under small $k = 3$ norm and merely finite $k = 5, 7$ norms.

---

### 9. Classical $L^1$ / Bochner-Integral Data Regularity Hypotheses (Proposition 1.1, Theorem 1.2, Theorem 1.3)

- **Source text**: Proposition 1.1 (`PaperStabGMP.tex`, line 247), Theorem 1.2 (`PaperStabGMP.tex`, lines 324–326), and Theorem 1.3 (`PaperStabGMP.tex`, lines 360–362, 381–383) state hypotheses solely on the Fourier transforms $\hat{\psi}_0$, $\widehat{\nabla \varphi_T}$, and $\widehat{\varphi_T}$.
- **Formalization design**: Because `fourierHatReal` and `fourierHatGrad` in [Defs.lean](Papers/arxiv_2310_06449/Defs.lean) are defined via the $L^1(\mathbb{R}^2)$ Bochner integral (`Real.fourierIntegral`), `linearInviscid_stability` ([LinearInviscid.lean](Papers/arxiv_2310_06449/LinearInviscid.lean)), `nonlinearInviscid_stability` ([NonlinearInviscid.lean](Papers/arxiv_2310_06449/NonlinearInviscid.lean)), and `viscous_stability_and_vanishing_viscosity` ([ViscousStability.lean](Papers/arxiv_2310_06449/ViscousStability.lean)) explicitly include `Continuous ψ₀`, `Integrable ψ₀ volume`, `Differentiable ℝ φT`, `Integrable φT volume`, and (where `fourierHatGrad` is used) `Integrable (fderiv ℝ φT) volume`. These hypotheses prevent Bochner-integral zero-totalization on non-integrable data, justify integration by parts (`fourierHatGrad φT ξ j` $= i \xi_j \hat{\varphi}_T(\xi)$), and ensure pointwise Fourier inversion (`fourierInvHat_fourierHat`) for the classical boundary values $\psi(\cdot, 0) = \psi_0$ and $\varphi(\cdot, T) = \varphi_T$. Note also that under Theorem 1.3's bound $\|(1 + |\xi|)^3 (|\xi| + \sigma |\xi|^2) \widehat{\varphi_T}\|_{L^\infty} \le \varepsilon_0$, $\widehat{\varphi_T}(\xi)$ may grow like $|\xi|^{-1}$ near $\xi = 0$ (which lies in $L^1_{\mathrm{loc}}(\mathbb{R}^2)$ rather than $L^2(\mathbb{R}^2)$), so an $L^2$-Plancherel Fourier transform would not apply to $\varphi_T$ without $\varphi_T \in L^1$. All hypotheses are jointly inhabited by the non-zero Gaussian witnesses `exists_nonzero_nonlinearInviscid_data` and `exists_nonzero_viscous_vanishing_data`.

---

### 10. Contraction-Ball and Zero-Extended Uniqueness Scoping (Proposition 1.1, Theorem 1.2, Theorem 1.3)

- **Source text**: Proposition 1.1 (`PaperStabGMP.tex`, line 248) asserts existence of a unique solution on $[0, T]$, and Theorems 1.2 and 1.3 (`PaperStabGMP.tex`, lines 327, 363–364) state existence of a unique solution "in $L^2 \cap L^\infty$ on $[0, T]$".
- **Formalization design**:
  - Total functions `(Plane → ℝ → ℝ) × (Plane → ℝ → ℝ)` are unconstrained by the PDE outside $t \in [0, T]$, so `∃!` pins values to `0` for `t ∉ Icc 0 T` (equivalent to uniqueness on $[0, T]$).
  - Uniqueness in `linearInviscid_stability`, `nonlinearInviscid_stability`, and `viscous_stability_and_vanishing_viscosity` is scoped to the Fourier-reconstructed classes `IsFourierLinearInviscidSol` ([LinearInviscid.lean](Papers/arxiv_2310_06449/LinearInviscid.lean)), `IsFourierNonlinearInviscidSol` ([NonlinearInviscid.lean](Papers/arxiv_2310_06449/NonlinearInviscid.lean)), and `IsFourierViscousSol` ([ViscousFixedPoint.lean](Papers/arxiv_2310_06449/ViscousFixedPoint.lean)) inside the Banach contraction radii `R_uniq` / `R_visc`, matching the paper's actual fixed-point proof.
  - Note that `isFourierLinearInviscidSol_of_integrable` ([LinearInviscid.lean](Papers/arxiv_2310_06449/LinearInviscid.lean)) proves that every classical `IsLinearInviscidSol` with $L^1$-regular spatial and Fourier profiles belongs to `IsFourierLinearInviscidSol` (while without spatial decay, the homogeneous linear PDE admits nonzero exponential-in-$x$ modes). Moreover, because the source theorems control only $\widehat{\nabla \varphi_T}$ (respectively $(|\xi| + \sigma |\xi|^2) \widehat{\varphi_T}$) rather than $\widehat{\varphi_T}$ near $\xi = 0$, data with $|\widehat{\varphi_T}(\xi)| \asymp |\xi|^{-1}$ near $\xi = 0$ have $\varphi_T \notin L^2(\mathbb{R}^2)$ (and even for smooth Gaussian $\psi_0$ with $\hat{\psi}_0(0) > 0$, $\hat{\varphi}(0, t)$ scales with $T$), whereas $\psi(\cdot, t)$ and $\nabla \varphi(\cdot, t)$ belong to $(L^2 \cap L^\infty)(\mathbb{R}^2)$ with uniform-in-$T$ decay bounds as established in all decay conclusions.

---

### 11. Spatial Real-Analyticity on $(0, T)$ (Proposition 1.1, Theorem 1.2, Theorem 1.3)

- **Source text**: Theorem 1.2 (`PaperStabGMP.tex`, lines 327–328, 344) states that the solution is "analytic on $]0, T[$".
- **Formalization design**: Because the Fourier weight $e^{-c |\xi| t} + e^{-c |\xi| (T - t)}$ provides exponential decay $2 e^{-\delta(t) |\xi|}$ with $\delta(t) = c \min(t, T - t) > 0$ for every $t \in (0, T)$, Paley–Wiener reconstruction (`analyticOnNhd_fourierInvHatReal` in [WeightedDuhamel.lean](Papers/arxiv_2310_06449/WeightedDuhamel.lean)) yields spatial real-analyticity `AnalyticOnNhd ℝ (fun x ↦ ·) Set.univ` at every $t \in (0, T)$ (established in `linearInviscid_stability`, `nonlinearInviscid_stability`, and `viscous_stability_and_vanishing_viscosity`), without claiming joint time-analyticity.
