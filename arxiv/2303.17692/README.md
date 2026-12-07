# Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luke S. Baker, Saif R. Kazi, and Anatoly Zlotnik, *Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline Networks* (`arXiv:2303.17692`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic pillars.

## Formalization Notes

Six typographical or sign discrepancies in `main.tex` (`arXiv:2303.17692`) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

This document records six mathematical statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2303.17692`, Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik, *Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline Networks*), together with the amended Lean statements and formal counterexample theorems proving each discrepancy under the paper's standing assumptions.

### 1. Positive/Negative Part Matrix Splitting (`main.tex` line 234, Section 3)

- **Compiled source statement**: In Section 3 (, `main.tex` line 234), the positive and negative parts $\overline{M}_d$ and $\underline{M}_d$ of the weighted non-slack incidence submatrix $M_d$ are defined by the equations
  $$M_d = \frac{\overline{M}_d + \underline{M}_d}{2}, \qquad |M_d| = \frac{\overline{M}_d - \underline{M}_d}{2},$$
  while line 257 states that each row $k$ of $\overline{M}_d$ has nonzero entry $\overline{\mu}_k$ (for $k : i \mapsto j$) and that $R = \overline{Q}_d^T X L \overline{M}_d$ has diagonal entries $\bm{r}_j = \sum_{k \in {}_{\mapsto}j} \chi_k \ell_k \overline{\mu}_k$.
- **Note**: Solving $M_d = (A_+ + A_-)/2$ and $|M_d| = (A_+ - A_-)/2$ yields $A_+ = M_d + |M_d|$ and $A_- = M_d - |M_d|$, which doubles every nonzero entry of $\overline{M}_d$ (giving $(A_+)_{k,j} = 2\,\overline{\mu}_k$ instead of $\overline{\mu}_k$) and doubles the diagonal entries of $\overline{Q}_d^T X L A_+$. The intended splitting is $M_d = \overline{M}_d + \underline{M}_d$ and $|M_d| = \overline{M}_d - \underline{M}_d$ (with $\overline{M}_d = \max(M_d, 0)$ and $\underline{M}_d = \min(M_d, 0)$).
- **Lean formalization & counterexample**:
  - Amended identities: `weightedNonSlackIncidence_eq_pos_add_neg` and `absMat_weightedNonSlackIncidence_eq_pos_sub_neg` in `Papers/arxiv_2303_17692/SpatialDiscretization.lean`.
  - Counterexample: `line234_half_splitting_discrepancy` (`Papers/arxiv_2303_17692/SpatialDiscretization.lean`) proves on `threeNodeNetwork` with `threeNodeControls` that any matrices $(A_+, A_-)$ satisfying $M_d = \frac{1}{2}(A_+ + A_-)$ and $|M_d| = \frac{1}{2}(A_+ - A_-)$ have $(A_+)_{0,0} = 2\,\overline{\mu}_0 \neq \overline{\mu}_0$ and fail the mass-matrix diagonal formula.

### 2. Localized Slack Wave Speed Typo (`main.tex` line 270, Section 4)

- **Compiled source statement**: In Section 4 (, `main.tex` line 270), the localized slack wave speed vector is written as
  $$\bm{a} = \left(\sigma_1^2 \bm{\alpha}^{(1)} + \alpha_2^2 \bm{\alpha}^{(2)}\right)^{1/2}.$$
- **Note**: The coefficient multiplying $\bm{\alpha}^{(2)}$ is printed as $\alpha_2^2$ rather than the squared wave speed $\sigma_2^2$ of the second gas constituent (compare $\bm{b} = (\sigma_1^2 \bm{\beta}^{(1)} + \sigma_2^2 \bm{\beta}^{(2)})^{1/2}$ on the same line and $\sigma^2 = \sigma_1^2 \eta^{(1)} + \sigma_2^2 \eta^{(2)}$ in Section 2.1). Using $(\bm{\alpha}^{(2)})^2$ in place of $\sigma_2^2$ violates the equivalence between the partial-density ODE system and Eq. `(21)`.
- **Lean formalization & counterexample**:
  - Amended definition: `slackWaveSpeedSq` in `Papers/arxiv_2303_17692/EquivalentSystems.lean`.
  - Counterexample: `line270_waveSpeed_typo_counterexample` (`Papers/arxiv_2303_17692/EquivalentSystemsWitness.lean`) constructs a steady moving-flow solution of `IsPartialDensityODE` on `threeNodeNetwork` and proves that replacing $\sigma_2^2$ by $(\bm{\alpha}^{(2)})^2$ in $\bm{a}^2$ no longer satisfies `IsTotalDensityPressureODE`.

### 3. Reversed Non-Slack Injection Ordering (`main.tex` lines 428 and 461, Section 5)

- **Compiled source statement**: In Section 5.1 (, Proposition 1, `main.tex` line 428) and Section 5.2 (, Proposition 2, `main.tex` line 461), the comparison hypotheses for two solutions with initial states $\bm{\pi}_1, \bm{\pi}_2$, slack pressures $(\bm{p}_s)_1, (\bm{p}_s)_2$, and non-slack mass inflows $\bm{q}_1, \bm{q}_2$ are stated as
  $$\bm{\pi}_1 \le \bm{\pi}_2, \qquad (\bm{p}_s)_1(t) \le (\bm{p}_s)_2(t), \qquad \bm{q}_1(t) \ge \bm{q}_2(t).$$
- **Note**: In the sign convention of the paper (`main.tex` line 236 and Eq. `(22)`), $\bm{d}_j = -\bm{q}_j$ at injection nodes, so the input Jacobian with respect to $\bm{q}$ is $+\bm{b}_j^2 / \bm{r}_j \delta_{i,j} > 0$ (`main.tex` line 448), and increasing injection $\bm{q}_1(t) \le \bm{q}_2(t)$ (i.e., decreasing net demand $\bm{d}_1(t) \ge \bm{d}_2(t)$, as stated in the introductory sentence on `main.tex` line 423) is required for $\bm{p}_1(t) \le \bm{p}_2(t)$. Under the printed inequality $\bm{q}_1(t) \ge \bm{q}_2(t)$, larger injection in system 1 drives $\bm{p}_1(t) > \bm{p}_2(t)$ even when $\bm{\pi}_1 = \bm{\pi}_2$ and $(\bm{p}_s)_1 = (\bm{p}_s)_2$.
- **Lean formalization & counterexample**:
  - Amended theorems: `prop1_monotone_pressure_and_density` and `cor1_monotone_partial_densities` in `Papers/arxiv_2303_17692/HomogeneousComparison.lean` (with joint non-vacuity witness `prop1_threeNode_inj_witness` in `Papers/arxiv_2303_17692/HomogeneousWitness.lean`).
  - Counterexample: `prop1_reverse_inj_counterexample` (`Papers/arxiv_2303_17692/MonotonicityWitness.lean`) constructs an explicit homogeneous solution pair on `twoNodeInjNetwork` over $[0, 1/2]$ satisfying every hypothesis of Proposition 1 with strictly positive injections $0 < \bm{q}_2(t) \le \bm{q}_1(t)$, solving both `IsIsolatedPressureODE` and `IsPartialDensityODE`, yet yielding $\bm{p}_2(1/2) < \bm{p}_1(1/2)$ and $\bm{\rho}_2(1/2) < \bm{\rho}_1(1/2)$.

### 4. Missing Time-Step Factor $\Delta t$ in DFT Exponent (`main.tex` line 632, Eq. `(31)`)

- **Compiled source statement**: In Section 8 (, `main.tex` lines 630–634, Eq. `(31)`, ), for samples $\bm{\psi}[k]$ spaced by $\Delta t = T / N$ and dimensional frequencies $\omega_n = n / (0.4 T)$ ($\mathrm{cyc/hr}$, $n = 0, \dots, 0.4N$), the normalized discrete Fourier transform is written as
  $$\{\mathcal{F}\bm{\psi}\}[\omega_n] = \frac{\sum_{k=0}^{0.4N} \bm{\psi}[k] e^{-\bm{j} 2\pi \omega_n k}}{\max_{\omega_n} \left|\sum_{k=0}^{0.4N} \bm{\psi}[k] e^{-\bm{j} 2\pi \omega_n k}\right|}.$$
- **Note**: Because $\omega_n$ carries units of $\mathrm{hr}^{-1}$ ($\omega_n = n / (0.4 T)$) whereas $k$ is a dimensionless sample index, the exponent $-\bm{j} 2\pi \omega_n k$ omits the sampling interval $\Delta t = T / N$ (with $\Delta t$, $\omega_n k \Delta t = n k / (0.4 N)$, which is dimensionless and periodic of period $M = 0.4 N$). Without $\Delta t$, the phase $\omega_n k = n k / (0.4 T)$ depends on $T$ rather than $M$, aliases distinct bins $n$ to integer cycles when $0.4 T$ divides $n$, and violates the discrete Parseval identity.
- **Lean formalization & counterexample**:
  - Amended definitions & Parseval theorem: `rawDFT`, `normalizedDFT`, `rawDFT_stdGrid_eq_zmodDft`, and `sum_norm_rawDFT_stdGrid_sq` in `Papers/arxiv_2303_17692/PeriodicChaoticInterface.lean`.
  - Counterexample: `line632_dft_missing_dt_counterexample` (`Papers/arxiv_2303_17692/PeriodicChaoticInterface.lean`) shows for $T = 10$ and $M = 10$ on the constant signal $\bm{\psi}[k] = 1$ that omitting $\Delta t$ aliases $n \in \{0, 4, 8\}$ to integer frequencies and strictly exceeds the Parseval energy $M \sum_k \|\bm{\psi}[k]\|^2$.

### 5. Missing Cross-Sectional Area Factor in Figure 5 Caption (`main.tex` line 647, Section 8)

- **Compiled source statement**: In Section 8 (, `main.tex` line 647, Fig. 5 caption, ), the mass outflow boundary condition is written as $\bm{w}_2(t) = 75$, whereas the corresponding simulation in Fig. 4 (`main.tex` line 625) and Section 9 (`main.tex` lines 666, 689, 693) specifies $\bm{w}_2(t) = 75\,\pi(D/2)^2\ \mathrm{kg/s}$ (mass flux $\overline{\varphi} = 75\ \mathrm{kg/(m^2 s)}$ multiplied by pipe cross-sectional area $\chi = \pi(D/2)^2$ for $D = 0.5\ \mathrm{m}$).
- **Note**: Writing $\bm{w}_2(t) = 75$ omits the cross-sectional area factor $\pi(D/2)^2 = \pi / 16 \approx 0.1963\ \mathrm{m}^2$.
- **Lean formalization & counterexample**:
  - Repaired parameter & check: `piOutflowRate` and `line647_fig5_outflow_missing_area` (`Papers/arxiv_2303_17692/PeriodicChaoticInterface.lean`), proving $0 < 75\,\pi(D/2)^2 < 75$ and $75\,\pi(D/2)^2 \neq 75$.

### 6. Upper Limit Typo in Chebyshev Differentiation Matrix (`main.tex` lines 765–766, Appendix B)

- **Compiled source statement**: In Appendix B (, `main.tex` lines 762–768), the $(N + 1) \times (N + 1)$ Chebyshev–Gauss–Lobatto differentiation matrix $\bm{D}_{ij}$ ($i, j \in \{0, \dots, N\}$) is printed with upper limit $n$ on both the diagonal sum and off-diagonal product:
  $$\bm{D}_{ij} = \begin{cases} \displaystyle\sum_{\substack{n=0 \\ n \neq j}}^{n} \frac{1}{x_j - x_n}, & i = j, \\[2ex] \displaystyle\frac{1}{x_j - x_i} \prod_{\substack{n=0 \\ n \neq i, j}}^{n} \frac{x_i - x_n}{x_j - x_n}, & i \neq j. \end{cases}$$
- **Note**: The upper limit of both the sum and the product is written as the bound index $n$ instead of the grid order $N$.
- **Lean formalization & counterexample**:
  - Amended definition: `Lagrange.diffMatrix` and `Polynomial.Chebyshev.lobattoDiffMatrix` in `PaperLib/NumericalAnalysis/Approximation/SpectralDifferentiation.lean`, used in `IsChebyshevPipeODE` (`Papers/arxiv_2303_17692/ChebyshevCollocation.lean`).
  - Counterexample: `lines765_766_upper_bound_typo_witness` (`Papers/arxiv_2303_17692/ChebyshevCollocation.lean`) evaluates the $N = 2, j = 1$ diagonal entry on $[0, 2]$, proving that truncating the sum to $\{0\}$ yields $1 \neq 0 = \bm{D}_{1,1}$.

## Source & Attribution

- **Title**: *Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline Networks*
- **Author(s)**: Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik
- **Copyright**: Copyright © 2023 Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17692 (`arXiv:2303.17692v2`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all analytical definitions, transformations, theorems, propositions, corollaries, network configurations, phase-interface definitions, and spectral collocation schemes compiled in `main.tex` (`arXiv:2303.17692`), together with concrete non-vacuity witnesses and counterexamples:

1. **Single-Pipe & Network Mixture PDEs (Section 2)**:
   - Binary mixture thermodynamics (mass fractions $\eta^{(m)}$, mixture wave speed $\sigma$, Dalton partial pressures, volumetric concentrations $\nu^{(m)}$) and friction-dominated isothermal Euler PDEs (`SinglePipePDE.lean`).
   - Directed network graph partition into slack, injection, and withdrawal nodes, compressor/regulator bounds ($\underline{\mu}_k, \overline{\mu}_k \ge 1$), slack-node pressure-concentration bijection, nodal boundary conditions, and steady-state initial conditions (`GasNetwork.lean`, `GasNetworkWitness.lean`).
2. **Spatial Finite-Volume Discretization & Equivalent ODE Systems (Sections 3–4)**:
   - Graph-refinement pressure-difference bounds ($\varepsilon$-refinement), finite-volume pipe integration, flux elimination, weighted and signed incidence matrices, mass matrix diagonality and positivity ($R = \overline{Q}_d^T X L \overline{M}_d$), and the partial-density ODE system (`SpatialDiscretization.lean`).
   - State transformation to total density and total pressure $(\bm{\rho}, \bm{p})$, exact equivalence with the partial-density ODE system for $\sigma_1 \neq \sigma_2$, and decoupling to the isolated pressure ODE system under constant mass fractions (`EquivalentSystems.lean`, `EquivalentSystemsWitness.lean`).
3. **Monotone Systems & Comparison Theorems (Section 5)**:
   - **Theorem 1**: Angeli–Sontag / Hirsch–Smith characterization of monotone control systems via almost-everywhere Metzler state Jacobians and entrywise nonnegative input Jacobians (`Monotonicity.lean`, building on `PaperLib.Analysis.ODE.KamkeMuller` and `PaperLib.Analysis.ODE.MonotoneControl`).
   - **Proposition 1 & Corollary 1**: Metzler/nonnegative Jacobian computation and trajectory comparison for homogeneous-concentration mixtures under the repaired injection ordering $\bm{q}_1 \le \bm{q}_2$, plus a joint non-vacuity witness on a three-node all-injection network (`HomogeneousComparison.lean`, `HomogeneousWitness.lean`).
   - **Proposition 2**: Positive-flow expansion of the heterogeneous total density-pressure ODE, strictly negative off-diagonal state Jacobian $\partial \dot{\bm{p}}_j / \partial \bm{\rho}_{i'} < 0$, non-monotonicity via Theorem 1, and an explicit pair of heterogeneous trajectories whose pressures cross (`HeterogeneousMonotonicity.lean`, `MonotonicityWitness.lean`).
4. **Network Case Study, Phase Interfaces & Chebyshev Collocation (Sections 6–9, Appendix B)**:
   - Five-node looped Gyrya–Zlotnik test network (`net_conf.pdf`), its 240-edge $1\ \mathrm{km}$ spatial refinement, Examples 1–5 boundary parameters, and the Example 5 zero-hydrogen lower-bound non-crossing theorem (`CaseStudy.lean`).
   - Sinusoidal slack concentration forcing, Monotonic Interface (MI), Monotone Response Region (MRR), and exact monotonicity at zero amplitude $\kappa = 0$ (`MonotonicInterface.lean`).
   - Normalized discrete Fourier transform (with time-step scaling $\Delta t = T/N$), Parseval identity via `PaperLib.Analysis.Fourier.CyclicPlancherel`, average power spectrum $\mathcal{P}$, Periodic Interface (PI), discrete chaos divergence measure $\mathcal{C}$, and Chaotic Interface (CI) (`PeriodicChaoticInterface.lean`).
   - Chebyshev–Gauss–Lobatto spectral differentiation matrix (`PaperLib.NumericalAnalysis.Approximation.SpectralDifferentiation`), collocation ODEs, and exact polynomial reproduction (`ChebyshevCollocation.lean`).

*Scope note on numerical simulations*: Sections 6–9 and Appendix A (`model_comp.pdf`) also present finite-volume time-stepping plots and grid-scanned interface curves (`fig1.pdf`–`fig5.pdf`, `Chaos_measure.pdf`, `Interfaces.pdf`); the mathematical equations, parameter regimes, interface definitions, and analytical properties are formalized in full, while floating-point ODE integration plots are outside the scope of symbolic theorem proving.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2303_17692.SinglePipePDE` | §2.1 | `GasPipe`, `GasMixtureWaveSpeeds`, `IsEulerPipePDE`, `IsMixtureConvectionPDE`, `IsPartialDensityPipePDE`, `isPartialDensityPipePDE_iff_isMixtureTotalPDE` |
| `Papers.arxiv_2303_17692.GasNetwork` | §2.2 | `GasNetwork`, `NetworkControls`, `slackPressureAndConc_bijection`, `IsNetworkBoundaryCondition`, `IsGasNetworkPDE` |
| `Papers.arxiv_2303_17692.GasNetworkWitness` | §2 | `exists_isEulerPipePDE_movingFlow`, `exists_not_isEulerPipePDE`, `exists_isGasNetworkPDE_threeNode` |
| `Papers.arxiv_2303_17692.SpatialDiscretization` | §3 | `IsEdgeRefined`, `IsNetworkRefined`, `IsFiniteVolumePipe`, `fluxElim`, `massMatrix_isDiag`, `IsReducedFV`, `IsPartialDensityODE`, `line234_half_splitting_discrepancy` |
| `Papers.arxiv_2303_17692.EquivalentSystems` | §4 | `totalDensityVec`, `totalPressureVec`, `nodalEnergyVec`, `IsTotalDensityPressureODE`, `isTotalDensityPressureODE_of_isPartialDensityODE`, `IsIsolatedPressureODE`, `isIsolatedPressureODE_of_const_massFraction` |
| `Papers.arxiv_2303_17692.EquivalentSystemsWitness` | §4 | `exists_threeNode_isolatedPressure_steady_witness`, `line270_waveSpeed_typo_counterexample` |
| `Papers.arxiv_2303_17692.Monotonicity` | §5.1 | `monotoneControl_iff_ae_metzler_nonneg`, `isolatedPressureRhs_posFlow_eq`, `hasDerivAt_isolatedPressureRhs_p_offDiag`, `hasDerivAt_isolatedPressureRhs_q`, `hasDerivAt_isolatedPressureRhs_pSlack` |
| `Papers.arxiv_2303_17692.HomogeneousComparison` | §5.1 | `prop1_monotone_pressure_and_density`, `cor1_monotone_partial_densities` |
| `Papers.arxiv_2303_17692.HomogeneousWitness` | §5.1 | `threeNodeInjNetwork`, `threeNodeInjControls`, `prop1_threeNode_inj_witness` |
| `Papers.arxiv_2303_17692.HeterogeneousMonotonicity` | §5.2 | `totalDensityPressureRhsRho`, `totalDensityPressureRhsP`, `hasDerivAt_totalDensityPressureRhsP_rho_in` |
| `Papers.arxiv_2303_17692.MonotonicityWitness` | §5 | `prop1_reverse_inj_counterexample`, `prop2_stateJacobian_neg_on_interior`, `prop2_not_isMonotoneControl`, `prop2_crossing_trajectory_witness` |
| `Papers.arxiv_2303_17692.CaseStudy` | §6 | `gyryaZlotnikNetwork`, `gyryaZlotnikRefinedNetwork`, `gyryaZlotnikControls`, `ex1_to_ex5_bc_wellPosed`, `ex5_no_strict_concentration_crossing` |
| `Papers.arxiv_2303_17692.MonotonicInterface` | §7 | `sineConcentration`, `IsPairwiseMonotone`, `MonotonicInterface`, `MonotoneResponseRegion`, `miGasNetwork_kappa_zero_monotone` |
| `Papers.arxiv_2303_17692.PeriodicChaoticInterface` | §8–§9 | `rawDFT`, `normalizedDFT`, `sum_norm_rawDFT_stdGrid_sq`, `averagePowerSpectrum`, `PeriodicInterface`, `chaosMeasure`, `ChaoticInterface`, `line632_dft_missing_dt_counterexample`, `line647_fig5_outflow_missing_area` |
| `Papers.arxiv_2303_17692.ChebyshevCollocation` | App. B | `IsChebyshevPipeODE`, `chebyshevPipe_momentum_poly_exact`, `chebyshevPipe_quadratic_momentum_witness`, `lines765_766_upper_bound_typo_witness` |

Supporting reusable library modules authored in `PaperLib/`:

- `PaperLib.Analysis.ODE.KamkeMuller` — coordinate lattice operations, `ODE.IsLatticeSet`, state/input Jacobian matrices, and Kamke–Müller comparison principles on `EuclideanSpace ℝ ι`.
- `PaperLib.Analysis.ODE.MonotoneControl` — monotone control systems and the Angeli–Sontag / Hirsch–Smith characterization under standard Lean axioms.
- `PaperLib.NumericalAnalysis.Approximation.SpectralDifferentiation` — nodal Lagrange and Chebyshev–Gauss–Lobatto spectral differentiation matrices over arbitrary fields and compact intervals `[0, l]`.
