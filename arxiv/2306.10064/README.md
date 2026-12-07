# Leaky Lamb Waves in Waveguides Between Elastic Half-Spaces (`arXiv:2306.10064v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the elastodynamic waveguide-half-space theory, complex-path rational
Chebyshev spectral collocation method, quadratic matrix eigenvalue problem and companion
linearization, central-difference finite-element time-stepping and harmonic post-processing, and
perfectly matched layer (PML) coordinate-stretching relationship of **Evripides Georgiades,
Michael J. S. Lowe, and Richard V. Craster**, *"Computing leaky Lamb waves for waveguides between
elastic half-spaces using spectral collocation"* (`arXiv:2306.10064v2`).

## Source & Attribution

- **Title**: *Computing leaky Lamb waves for waveguides between elastic half-spaces using spectral collocation* (`v1` preprint title: *Identification of leaky Lamb waves for waveguides sandwiched between elastic half-spaces using the Spectral Collocation Method*)
- **Author(s)**: Evripides Georgiades, Michael J. S. Lowe, Richard V. Craster
- **Copyright**: Copyright © 2023 Evripides Georgiades, Michael J. S. Lowe, Richard V. Craster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.10064 (`arXiv:2306.10064v2`); DOI: https://doi.org/10.1121/10.0024467; J. Acoust. Soc. Am. 155 (2024) 629–639
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations of motion, interface boundary conditions, radiation-regime
classifications, complex-path rational Chebyshev differentiation matrices and exponential-decay
criteria, merged quadratic matrix eigenvalue pencils and companion linearizations (including
Dirichlet zero boundary conditions at infinity and $\pm k_x$ mode pairing), finite-element
central-difference time-stepping operators (including stiffness-proportional absorbing-layer
damping), mesh-refinement / absorbing-layer bounds, Hann-windowed toneburst excitations,
two-dimensional discrete Fourier post-processing normalizations, and the Appendix analysis of
perfectly matched layers in Sections 2–4 and the Appendix of `arXiv:2306.10064v2` are formalized
inside `namespace Papers.arxiv_2306_10064` under **standard Lean axioms**.

Empirical numerical dispersion and mode-shape plots in Section 4 (Figures 4–7) comparing computed
numerical spectra against the commercial root-finding package DISPERSE and GPU finite-element Pogo
simulations are numerical benchmark comparisons rather than mathematical theorems; the underlying
material parameters (`epoxyMedium`, `aluminiumMedium`, `epoxyAluminiumWaveguide`), complex-path
parameter sweeps, mode-filtering criteria, excitation signals (including the $c_{ph} = 5.98$ m/ms
shear-leaky and $c_{ph} = 1.50$ m/ms non-leaky single-mode cases), and mesh/domain formulas from
Section 4 are formalized and verified directly. Statement discrepancies in Equations (1) and (3) of
`arXiv:2306.10064v2` are documented with compiling counterexamples under `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2306_10064/ElasticMedia.lean` — Isotropic planar linear-elastic media
  (`ElasticMedium`), Lamé reconstruction from wave speeds (`lameOfWaveSpeeds`), sandwiched
  waveguide geometry (`SandwichedWaveguide`), dispersion relations (`IsDispersionWavenumbers`),
  the leaky-wave transverse sign identity `Re(k_y) Im(k_y) = -Re(k_x) Im(k_x)`, Equation (1)
  discrepancy analysis, and Section 4 epoxy–aluminium material witnesses.
- `Papers/arxiv_2306_10064/EquationsOfMotion.lean` — Plane time-harmonic ansatz, planar core and
  Helmholtz–Clebsch half-space displacement fields (`spatialHarmonicDisp`,
  `halfSpaceHarmonicDisp`, `halfSpaceCurlPlusDisp`), reduced 1D governing equations (Equations
  (5)–(8)), and exact equivalences with the 2D planar Kupradze–Navier operator.
- `Papers/arxiv_2306_10064/InterfaceConditions.lean` — Normal/shear Cauchy traction and
  tangential/normal displacement jump operators (Equations (9)–(12)), coupled boundary-value
  problem (`IsSandwichedBVP`) with unconditional two-interface non-vacuity witness
  (`epoxyAluminium_sandwichedBVP_witness`), exact planar Cauchy stress jump derivation, and
  potential curl-sign equivalence and counterexample (see `## Formalization Notes`).
- `Papers/arxiv_2306_10064/RadiationAndComplexPath.lean` — Phase velocity, five-region radiation
  classification (Figure 2), waveguide linear coordinate map and exterior rational Chebyshev
  differentiation matrices (Equations (13)–(19)) with `0 < ζ` bijection sharpness and pole-free
  boundary behavior at infinity, complex-path Helmholtz analytic continuation and exponential decay
  (for both outgoing and conjugate-path incoming waves) across the Section 4 sweeps, and physical
  mode filtering (`0 ≤ Im(k_x) < 15`).
- `Papers/arxiv_2306_10064/PmlAnalogy.lean` — Appendix (`\section{Relationship to PMLs}`)
  formalization: Berenger power-law conductivity (`berengerConductivity`), Skelton `n ≥ 2`
  interface smoothness contrast, complex coordinate stretching (`pmlStretchingFactor`,
  `pmlStretchedCoord`) bridged to `ODE.pmlCoord` / `ODE.pmlStretch`, and exact constant-PML
  (`n = 0`) equivalence with `chebyshevRightMap` under `σ_m = -i ω (ζ - 1)`.
- `Papers/arxiv_2306_10064/SpectralCollocation.lean` — Discretized half-space Helmholtz operators
  (Equation (20)) with natural vanishing at infinity, merged `6N × 6N` collocation quadratic
  eigenvalue pencil `(k_x^2 L_2 + k_x L_1 + L_0) u = 0` with eight interface continuity rows and
  four Dirichlet zero boundary rows at infinity (Equation (21)), non-bulk equivalence with
  Helmholtz infinity rows, and exact `±k_x` phase-velocity mode-pairing symmetry (`scmParityVec`,
  `isSandwichedBVP_neg_kx_iff`).
- `Papers/arxiv_2306_10064/CompanionLinearization.lean` — Polynomial and rational-pullback
  collocation exactness, structural singularity of `L_2`, exact `12N × 12N` companion linearization
  without `IsUnit L_2`, `±k_x` companion kernel and determinant symmetry, and concrete
  `epoxyAluminiumWaveguide` collocation instantiations.
- `Papers/arxiv_2306_10064/FiniteElementTimeStep.lean` — Semi-discrete elastodynamic finite-element
  equation, second-order central-difference time stepping with finite-sum superposition,
  unconditional positive-definiteness (including spatially graded element-wise
  stiffness-proportional absorbing-layer damping) and unique next-step retrieval, standing-wave
  eigenmode propagation, and mesh-step / absorbing-layer bounds across all six bulk wave speeds.
- `Papers/arxiv_2306_10064/ExcitationAndPostProcessing.lean` — Hann-windowed tonebursts, broadband
  16-frequency multi-modal excitation with FE superposition (`isCentralDiffFEStep_broadband_sum`)
  and narrowband 11-cycle single-mode excitations, monitor placement geometry, and 2D-DFT spacetime
  dispersion normalization and plane-wave localization.

## Shared Upstream Foundations

- `PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition` and
  `PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential` — Planar Cauchy stress,
  Kupradze–Navier elastodynamic operator, and Helmholtz–Clebsch potential decomposition.
- `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRational` — Rational Chebyshev–Gauss–Lobatto
  coordinate maps, chain-rule mapped differentiation matrices, and complex-path exponential decay.
- `PaperLib.Analysis.ODE.RobinTransmission` — Complex PML coordinate stretching (`ODE.pmlCoord`,
  `ODE.pmlStretch`).
- `PaperLib.LinearAlgebra.Matrix.QuadraticPencil` — Quadratic matrix pencils and first companion
  linearization without invertibility assumptions on the leading coefficient matrix.
- `PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion` and
  `PaperLib.Analysis.Fourier.RectangularDFT` — Symmetric three-step discrete wave dispersion and
  two-dimensional discrete Fourier transforms.

## Formalization Notes

1. **Bulk vs. transverse wavenumber notation in Equation (1) (`ManuscriptArxiv.tex:144`, `arXiv:2306.10064v2`)**:
   The printed display writes $k_{y_{l_j}}^2 = k_{l_j}^2 - k_x^2$, $k_{y_{t_j}}^2 = k_{t_j}^2 - k_x^2$,
   $k_{y_{l_j}} = \omega / c_{l_j}$, and $k_{y_{t_j}} = \omega / c_{t_j}$. Here $\omega / c_{l_j}$ and
   $\omega / c_{t_j}$ are the isotropic bulk wavenumbers $k_{l_j}$ and $k_{t_j}$
   (`ElasticMedium.pWaveNumber_eq_div`, `ElasticMedium.sWaveNumber_eq_div`), whereas taking
   $k_{y_{l_j}} = \omega / c_{l_j}$ or $k_{y_{t_j}} = \omega / c_{t_j}$ literally inside the dispersion
   identities forces $k_x = 0$ (`Papers.arxiv_2306_10064.printed_wavenumberDecomp_longitudinal_forces_kx_eq_zero`,
   `Papers.arxiv_2306_10064.printed_wavenumberDecomp_transverse_forces_kx_eq_zero`). The formalization
   uses the intended bulk-wavenumber form `IsDispersionWavenumbers` (`isDispersionWavenumbers_iff_div_speeds`),
   with an explicit nonzero-$k_x$ counterexample to the literal printed equalities on aluminium at
   $\omega = 10$, $k_x = 1$ in `Papers.arxiv_2306_10064.aluminium_wavenumberDecomp_counterexample`.

2. **Shear-potential curl sign convention between Equation (3) (`ManuscriptArxiv.tex:159`, `arXiv:2306.10064v2`) and Equations (9)–(12) (`ManuscriptArxiv.tex:197-212`)**:
   Equation (3) prints $\bar{\boldsymbol{u}}_j = \nabla \bar{\phi}_j + \nabla \times (0, 0, \bar{\Psi}_j)^T$
   (`halfSpaceCurlPlusDisp`), whereas the explicit normal-stress, shear-stress, tangential-displacement,
   and normal-displacement continuity residuals in Equations (9)–(12) correspond to the opposite shear-potential
   sign convention $\bar{\boldsymbol{u}}_j = \nabla \bar{\phi}_j - \nabla \times (0, 0, \bar{\Psi}_j)^T$
   (`halfSpaceHarmonicDisp`, proved in `Papers.arxiv_2306_10064.cauchyStress_and_disp_jumps_eq` and
   `Papers.arxiv_2306_10064.physical_interface_continuity_iff`). Both conventions are related by the sign
   involution $(\phi_j, \Psi_j) \mapsto (\phi_j, -\Psi_j)$ (`halfSpaceCurlPlusDisp_eq_halfSpaceHarmonicDisp_neg`,
   `physical_interface_continuity_curlPlus_iff`, `isHalfSpaceShearODE_neg_iff`), and
   `Papers.arxiv_2306_10064.epoxyAluminium_curlPlus_interface_counterexample` constructs an explicit smooth
   solution on `epoxyAluminiumWaveguide` ($\omega = 10$, $k_x = 1$) matching planar displacements and Cauchy
   tractions across $y = d$ under `halfSpaceCurlPlusDisp` while violating the printed Equations (9)–(12).

3. **Revisions resolved in `arXiv:2306.10064v2`**:
   Relative to `v1`, `arXiv:2306.10064v2` directly corrected the scaling domain in Equations (14)–(17)
   to $\zeta_{\phi_j}, \zeta_{\Psi_j} \in \mathbb{R}^+$ (`bijOn_exteriorRightMap_iff`,
   `bijOn_exteriorLeftMap_iff`), corrected the merged state vector in Equation (21) to $\tilde{\Psi}_2$,
   explicitly specified Dirichlet zero boundary conditions at infinity (`IsScmInfinityDirichlet`) and
   non-negative attenuation filtering (`0 ≤ Im(k_x) < 15`), and added the PML coordinate-stretching
   Appendix (`PmlAnalogy.lean`).
