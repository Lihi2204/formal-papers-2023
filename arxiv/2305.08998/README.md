# Exponential Integrators for Phase-Field Equations using Pseudo-spectral Methods

Formalization in Lean 4 of Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares,
*Exponential Integrators for Phase-Field Equations using Pseudo-spectral Methods: A Python
Implementation* (`arXiv:2305.08998`).

## Formalization Notes

The following five discrepancies appear in the compiled LaTeX source
(`main.tex`, `arXiv:2305.08998`) of Elvis do A. Soares,
Amaro G. Barreto Jr., and Frederico W. Tavares, *Exponential Integrators for Phase-Field Equations
using Pseudo-spectral Methods: A Python Implementation*. Each entry records the exact location in
the preprint, a compiling Lean 4 counterexample on genuine mathematical carriers, and the repaired
formalized statement in `Papers.arxiv_2305_08998`.

### 1. Sign of the Free-Energy Dissipation Rate (Eq. (6), line 127)

- **Source statement**: In Section 2.1 (Eq. (6), `main.tex`, lines 126–129),
  the time derivative of the free energy $F[\eta]$ along conserved gradient-flow dynamics is written
  with a reversed inequality sign:
  $$\frac{dF}{dt} = - \int_V d\mathbf{r}\, M(\eta) \left[\nabla\!\left(\frac{\delta F[\eta]}{\delta \eta}\right)\right]^2 \geq 0,$$
  whereas line 130 immediately states that the free energy can only decrease or remain constant
  during time evolution.
- **Counterexample**: `Papers.arxiv_2305_08998.erratum1_free_energy_evolution_counterexample`
  (`FreeEnergyDissipation.lean`) constructs the smooth $2\pi$-periodic 1D profile
  $\eta(x, t) = \sin(x)$ with unit mobility $M(\eta) \equiv 1$ and proves both
  $-\int_0^{2\pi} M(\eta) [\nabla(\delta F/\delta \eta)]^2\,dx = -\pi < 0$ (for the Dirichlet
  gradient functional) and $-\int_0^{2\pi} M(\eta) [\nabla(\delta F_{\mathrm{CH}}/\delta \eta)]^2\,dx < 0$
  (for the Cahn–Hilliard functional with $\kappa = W = 1$).
- **Formalized statement**: `freeEnergy_dissipation_identity`, `freeEnergy_dissipation_nonpos`,
  `chFreeEnergy_dissipation_nonpos`, and `pfcFreeEnergy_dissipation_nonpos`
  (`FreeEnergyDissipation.lean`) establish $\frac{d}{dt} F[\eta(t)] = -\int_{(0,L)^d} M(\eta) |\nabla(\delta F/\delta \eta)|^2\,dx \leq 0$
  whenever $M(\eta(x, t)) \geq 0$.

### 2. Convergence Condition for the IMEX Euler Scheme (Section 2.3.1, line 191)

- **Source statement**: In Section 2.3.1 (`main.tex`, line 191), the text states that the
  Implicit–Explicit (IMEX) Euler step $\widetilde{\eta}_{\mathbf{k}}(t_{n+1}) = (\widetilde{\eta}_{\mathbf{k}}(t_n) + h\,\widetilde{\mathcal{N}}_{\mathbf{k}}(\eta(t_n))) / (1 - h\,\widetilde{\mathcal{L}}_{\mathbf{k}})$
  requires *"a necessary condition of $h |\widetilde{\mathcal{L}}_{\mathbf{k}}| < 1.0$ to make the convergence."*
- **Counterexample**: `Papers.arxiv_2305_08998.erratum2_imex_convergent_beyond_unit_step`
  (`ExponentialSchemes.lean`) exhibits the dissipative mode $\widetilde{\mathcal{L}}_{\mathbf{k}} = -2$
  with step size $h = 1$, where $h |\widetilde{\mathcal{L}}_{\mathbf{k}}| = 2 \geq 1$, yet the
  IMEX amplification factor is $(1 - (-2))^{-1} = 1/3$ and the zero-forcing iterates
  $u_n = (1/3)^n u_0$ converge geometrically to $0$ as $n \to \infty$.
- **Formalized statement**: `imex_unconditional_stability` (`ExponentialSchemes.lean`) proves that
  for every dissipative mode $\mathrm{Re}(\widetilde{\mathcal{L}}_{\mathbf{k}}) \leq 0$ and every
  $h > 0$, $|1 - h\,\widetilde{\mathcal{L}}_{\mathbf{k}}| \geq 1$ and the IMEX scheme is
  unconditionally $A$-stable; `imex_neumann_series_iff` and `imex_neumann_series_tsum` prove that
  $|h|\,\|\widetilde{\mathcal{L}}_{\mathbf{k}}\| < 1$ is instead the exact convergence radius of
  the Neumann series $(1 - h\,\widetilde{\mathcal{L}}_{\mathbf{k}})^{-1} = \sum_{m=0}^{\infty} (h\,\widetilde{\mathcal{L}}_{\mathbf{k}})^m$.

### 3. Omission of Step Size $h$ in the ETD-to-IMEX Asymptotic Limit (Section 2.3.3, line 217)

- **Source statement**: In Section 2.3.3 (`main.tex`, line 217), the text states that multiplying
  Eq. (18) by $e^{-h\widetilde{\mathcal{L}}_{\mathbf{k}}}$ and taking $|\widetilde{\mathcal{L}}_{\mathbf{k}}| \ll 1$
  recovers the IMEX method, omitting the time-step factor $h$ (compare line 207 for IF, which
  correctly states $h|\widetilde{\mathcal{L}}_{\mathbf{k}}| \ll 1$).
- **Counterexample**: `Papers.arxiv_2305_08998.erratum3_etd_ne_imex_small_L_large_h`
  (`ExponentialSchemes.lean`) takes $\widetilde{\mathcal{L}}_{\mathbf{k}} = -1/10$ (so
  $|\widetilde{\mathcal{L}}_{\mathbf{k}}| = 0.1 \ll 1$) with large step size $h = 100$ and
  initial state $u_0 = 1$, showing that the ETD step gives $e^{-10} \neq 1/11$, the IMEX step.
- **Formalized statement**: `norm_etdStep_sub_imexStep_le` (`ExponentialSchemes.lean`) establishes
  the quantitative bound $\|\mathrm{ETD}(L, N, u, h) - \mathrm{IMEX}(L, N, u, h)\| \leq 2 (|h|\,\|L\|)^2 \|u\| + 2 (|h|\,\|L\|)(|h|\,\|N\|)$
  uniformly for $|h|\,\|L\| \leq 1/2$, showing that ETD reduces to IMEX in the joint small-product
  regime $|h|\,\|\widetilde{\mathcal{L}}_{\mathbf{k}}\| \ll 1$.

### 4. One-Sided Heaviside Dealiasing Filter Formula (Section 3, line 262)

- **Source statement**: In Section 3 (`main.tex`, line 262), the $2/3$-rule dealiasing mask is
  written as the one-sided Heaviside product $\xi^{\mathrm{dealias}}_{\mathbf{k}} = \prod_i^d \Theta(k_i^{\mathrm{cut}} - k_i)$
  without taking the absolute value $|k_i|$, whereas the Python listing on line 267 implements
  `np.abs(k[0]) < kmax_dealias` and `np.abs(k[1]) < kmax_dealias`.
- **Counterexample**: `Papers.arxiv_2305_08998.erratum4_onesided_mask_counterexample`
  (`PseudoSpectralDealiasing.lean`) evaluates the one-sided formula on the paper's $N = 256$
  grid ($k_i^{\mathrm{cut}} = \frac{2}{3} k_i^{\max}$) and shows that it retains the negative
  Nyquist mode $m_1 = -128$ (where $k_1 < 0 < k_1^{\mathrm{cut}}$) and breaks conjugate symmetry
  between $m_1 = -127$ (kept) and $m_1 = +127$ (zeroed).
- **Formalized statement**: `dealiasKeep1D`, `dealiasMask2D`, `dealiasMask2D_neg`, and
  `orszag_two_thirds_quadratic_alias_free` (`PseudoSpectralDealiasing.lean`) formalize the
  symmetric two-sided condition $|m_i| < N / 3$ matching the Python code and prove exact
  alias-free discrete quadratic convolution on $(\mathbb{Z}/N\mathbb{Z})^2$.

### 5. Continuous/Discrete Fourier Normalization and Wavenumber Grid Count (Section 2.2, lines 143–149)

- **Source statement**: In Section 2.2 (`main.tex`, lines 143–149), the forward transform is
  defined as the continuous box integral $\widetilde{\eta}_{\mathbf{k}}(t) = \int_{L^d} d\mathbf{r}\, \eta(\mathbf{r}, t) e^{-i\mathbf{k}\cdot\mathbf{r}}$
  (line 143) while the inverse transform is written as the discrete $N$-point sum
  $\eta(\mathbf{r}, t) = \frac{1}{N^d} \sum_{\mathbf{k}} \widetilde{\eta}_{\mathbf{k}}(t) e^{i\mathbf{k}\cdot\mathbf{r}}$
  (line 147) over the $N + 1$ wavenumbers $k_i \in \{0, 2\pi/L, 4\pi/L, \ldots, 2\pi N/L\}$ (line 149).
- **Counterexample**: `Papers.arxiv_2305_08998.erratum5_ft_ift_const_one_mismatch` (with concrete
  witnesses `erratum5_ft_ift_const_one_witness_2d` for $L = 16\pi, N = 256$ and
  `erratum5_ft_ift_const_one_witness_1d` for $L = 2\pi, N = 4$) proves that applying the
  discrete $N^{-d}$ inverse sum to the continuous box Fourier transform of the constant field
  $\eta \equiv 1$ yields $(L/N)^d \neq 1$ whenever $L \neq N$, while
  `erratum5_endpoint_wavenumber_alias` and `erratum5_endpoint_boxChar_alias` (`SpectralDuhamel.lean`)
  show that $k_i = 2\pi N / L$ duplicates the $0$-mode character on the uniform grid $r_j = jL/N$.
- **Formalized statement**: `boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff` (`SpectralDuhamel.lean`)
  establishes the exact scaling $\widetilde{\eta}_{\mathbf{k}} = L^d \widehat{\eta}_{\mathbf{k}}$
  with respect to the normalized $L^{-d}$ continuous box Fourier coefficients (`PeriodicBox.boxFourierCoeff`),
  while `PseudoSpectralDealiasing.lean` formalizes the exact $N$-point discrete Fourier transform
  `ZMod.dft2D` on $(\mathbb{Z}/N\mathbb{Z})^2$ with signed frequencies $m_i \in [-N/2, N/2)$.

## Source & Attribution

- **Title**: *Exponential Integrators for Phase-Field Equations using Pseudo-spectral Methods: A Python Implementation*
- **Author(s)**: Elvis do A. Soares, Amaro G. Barreto Jr., Frederico W. Tavares
- **Copyright**: Copyright © 2023 Elvis do A. Soares, Amaro G. Barreto Jr., Frederico W. Tavares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.08998 (`arXiv:2305.08998`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, variational identities, Fourier spectral reductions, exponential time-stepping
schemes, dealiasing guarantees, stability and dispersion analyses, and conservation/dissipation
laws in Sections 2–4 and Appendix A of `arXiv:2305.08998` are formalized inside namespace
`Papers.arxiv_2305_08998` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

Numerical simulation trajectories, animations, and empirical runtime/error tables (Figures 1–7 and
Tables I–II in `main.tex`) are captured through their exact
mathematical formulations: the discrete 2D spectral time-marching loop, benchmark parameter
constants, discrete $L_2$-error norm and Parseval identity, linear stability/instability bands,
and nonlinear forcing distortion estimates. Five minor statement discrepancies in the compiled
preprint are documented with compiling Lean counterexamples and amended theorems in
`## Formalization Notes`.

## Module Map

| Module | Paper Section (`main.tex`) | Core Formalized Content |
|:--- |:--- |:--- |
| [`VariationalPhaseField.lean`](Papers/arxiv_2305_08998/VariationalPhaseField.lean) | Section 2.1 (lines 87–108) | Periodic-box differential calculus (`partialDeriv`, `boxGrad`, `boxDiv`, `boxLaplacian`, `boxBiharmonic`), integration by parts, conserved order parameter PDE (`IsConservedOrderParameterSol`), Cahn–Hilliard free energy `chFreeEnergy`, chemical potential `chChemPot`, Gateaux variation `hasDerivAt_chFreeEnergy_variation`, and fourth-order PDE reduction `chDynamics_eq_conserved`. |
| [`FreeEnergyDissipation.lean`](Papers/arxiv_2305_08998/FreeEnergyDissipation.lean) | Section 2.1 (lines 110–131) | Phase-Field Crystal free energy `pfcFreeEnergy`, chemical potential `pfcChemPot`, Gateaux variation `hasDerivAt_pfcFreeEnergy_variation`, sixth-order PDE reduction `pfcDynamics_eq_conserved`, total mass conservation `conserved_mass_deriv_zero`, free-energy dissipation laws (`freeEnergy_dissipation_nonpos`, `chFreeEnergy_dissipation_nonpos`, `pfcFreeEnergy_dissipation_nonpos`), and Note 1 counterexample. |
| [`SpectralDuhamel.lean`](Papers/arxiv_2305_08998/SpectralDuhamel.lean) | Section 2.2 (lines 132–175) | Periodic-box Fourier integral `boxFourierIntegral`, spatial derivative and Laplacian diagonalization, general poly-Laplacian PDE spectral ODE reduction `polyLaplacian_spectral_ode`, integrating factor equivalence `hasDerivAt_integratingFactor_iff`, two-way Duhamel variation-of-constants formula `isModalODESolution_iff_duhamel`, and Note 5 normalization/wavenumber analysis. |
| [`ExponentialSchemes.lean`](Papers/arxiv_2305_08998/ExponentialSchemes.lean) | Section 2.3 (lines 176–220) | IMEX Euler (`imexStep`), Integrating Factor (`ifStep`), and Exponential Time Differencing (`etdStep`), entire $\varphi_1$ function (`etdPhi1`) and removable singularity (`tendsto_exp_sub_one_div_zero`), unconditional $A$-stability, asymptotic proximity to IMEX, equilibrium preservation, local/global error bounds (`etd_global_error_bound`), and Formalization notes 2–3 counterexamples. |
| [`PseudoSpectralDealiasing.lean`](Papers/arxiv_2305_08998/PseudoSpectralDealiasing.lean) | Section 3 (lines 222–318) | Signed FFT wavenumber grid (`discreteSignedFreq`, `discreteWaveNumberSq2D`), Orszag's $2/3$-rule dealiasing mask `dealiasMask2D` and alias-free quadratic convolution `orszag_two_thirds_quadratic_alias_free`, cubic sharpness witness, removable-singularity `pythonMyExp`, discrete 2D spectral time-stepping invariants, and Note 4 counterexample. |
| [`PhaseFieldModels.lean`](Papers/arxiv_2305_08998/PhaseFieldModels.lean) | Section 4 (lines 320–470) | 2D Cahn–Hilliard and 2D Phase-Field Crystal spectral symbols, two-way Fourier PDE equivalences (`ch_pde_iff_spectral_ode`, `pfc_pde_iff_spectral_ode`), CH quartic stiffness and linear contraction, discrete $L_2$-error Parseval identity (`discreteL2Error_eq_dft2D`), PFC instability band (`pfcLinearSymbol_pos_iff_band`), and IF vs. ETD forcing distortion (`if_vs_etd_forcing_distortion`). |
| [`AdvectionBurgers.lean`](Papers/arxiv_2305_08998/AdvectionBurgers.lean) | Appendix A (lines 505–564) | 1D Advection–Diffusion and 1D viscous Burgers' equations, two-way Fourier PDE equivalences (`advectionDiffusion_pde_iff_spectral_ode`, `burgers_pde_iff_spectral_ode`), mass conservation, $L^2$ energy dissipation, conservative flux identity, and explicit top-hat and Gaussian initial profiles. |
