# Note on the Summational Invariant and Corresponding Local Maxwellian for the Enskog Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shigeru Takata and Aoto Takahashi**, *Note on the summational invariant and corresponding local Maxwellian for the Enskog equation* (`arXiv:2312.03183` / `arXiv:2312.03183v1`, `Note20231128.tex`; *Kinetic and Related Models*, DOI: `10.3934/krm.2023040`, 2024).

## Formalization Notes

Source audited: Shigeru Takata and Aoto Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the Enskog equation*, `arXiv:2312.03183` (`arXiv:2312.03183v1`, `Note20231128.tex`, DOI: `10.3934/krm.2023040`).

### 1. Far-Field Quadratic Asymptotic Coefficient in Section 5 (`Note20231128.tex`, line 980)

- **Compiled source statement**: Following the Lambert $W$ far-field radial density approximation Eq. (61) (lines 965–967),
  $$\rho(P) \simeq C \exp\left(-W_0\left(\frac{4\pi}{3}\frac{\sigma^3}{m} C \exp\left(\frac{\omega^2 P^2}{2 R T}\right)\right) + \frac{\omega^2 P^2}{2 R T}\right),$$
  where $C > 0$ and $W_0$ denotes the principal branch of the Lambert $W$ function, line 980 states:
  > Since $W_0(x)\approx \ln(x)-\ln(\ln(x))+\cdots$ as $x\to\infty$, $\rho(P)\approx [C \omega^2/(2RT)]P^2$ as $P\to\infty$.
- **Note**: Using the defining identity $W_0(x) e^{W_0(x)} = x$ for $x = \frac{4\pi}{3}\frac{\sigma^3}{m} C \exp\left(\frac{\omega^2 P^2}{2 R T}\right) > 0$, the expression in Eq. (61) simplifies identically to
  $$\rho(P) = \frac{3 m}{4\pi \sigma^3} W_0\left(\frac{4\pi}{3}\frac{\sigma^3}{m} C \exp\left(\frac{\omega^2 P^2}{2 R T}\right)\right)$$
  (`lambertWRadialProfile_eq_mul_lambertW` in `FarFieldAsymptotics.lean`), so the multiplicative integration constant $C$ outside the exponential cancels against the factor $\frac{4\pi}{3}\frac{\sigma^3}{m} C$ in the denominator of $e^{-W_0(x)} = W_0(x)/x$. Because $W_0(x) / \ln x \to 1$ as $x \to \infty$, the leading quadratic asymptotic as $P \to \infty$ (for $\sigma, m, R, T, C > 0$ and $\omega \ne 0$) is independent of $C$:
  $$\lim_{P \to \infty} \frac{\rho(P)}{P^2} = \frac{3 m \omega^2}{8 \pi \sigma^3 R T}.$$
  This agrees with the printed coefficient $\frac{C \omega^2}{2 R T}$ if and only if $C = \frac{3 m}{4\pi \sigma^3}$ (`paperFarFieldAsymptoticCoeff_eq_true_iff` in `SourceErrata.lean`).
- **Counterexample and formalization**:
  - `Papers.arxiv_2312_03183.farFieldCoeff_counterexample` (`Papers/arxiv_2312_03183/SourceErrata.lean`): for the positive physical parameter choice $\sigma = m = R = T = \omega = C = 1$ satisfying all standing hypotheses of Section 5, $\rho(P) / P^2 \to \frac{3}{8\pi}$ as $P \to \infty$, whereas $\frac{C \omega^2}{2 R T} = \frac{1}{2} \ne \frac{3}{8\pi}$.
  - `Papers.arxiv_2312_03183.tendsto_lambertWRadialProfile_div_sq` (`Papers/arxiv_2312_03183/FarFieldAsymptotics.lean`): proves the sharp asymptotic limit $\lim_{P \to \infty} \rho(P) / P^2 = \frac{3 m \omega^2}{8 \pi \sigma^3 R T}$ for all $\sigma, m, R, T, C > 0$ and $\omega \ne 0$.

### 2. Explicit Regularity and Geometry Hypotheses (`Note20231128.tex`, Sections 3 and 4.2)

- **Spatial $C^2$ regularity on an interior preconnected open subdomain (`SummationalRigidity.lean`)**: Following Remark 3.1 (`Note20231128.tex`, lines 375–384), `eq_affine_rot_of_isSummationalInvariantOn` makes explicit the assumption that $U \subseteq D$ is a nonempty preconnected open interior subdomain ($\bm{X} - \sigma\bm{\alpha} \in D$ for all $\bm{X} \in U$, $\bm{\alpha} \in S^2$) on which $\Psi(\cdot, \bm{\xi})$ is $C^2$ and $\Psi(\bm{Y}, \cdot)$ is differentiable.
- **Boundary non-uniformity domain and continuity hypotheses (`BoundedDomain.lean`)**: For the radial-uniformity impossibility proofs at the cylindrical wall ($P = R_{\mathrm{cyl}}$, lines 775–788) and spherical wall ($r = R_{\mathrm{sph}}$, lines 916–926), `cylinder_not_radially_uniform` and `sphere_not_radially_uniform` explicitly require $0 < \sigma < 2 R_{\mathrm{cyl}}$ (resp. $0 < \sigma < 2 R_{\mathrm{sph}}$) so that an open spherical cap of inward collision directions remains inside the domain, together with continuity and strict positivity of $\rho$ and $g_2(\bm{X}, \cdot)$ on the domain.

## Source & Attribution

- **Title**: *Note on the summational invariant and corresponding local Maxwellian for the Enskog equation*
- **Author(s)**: Shigeru Takata, Aoto Takahashi
- **Copyright**: Copyright © 2024 Shigeru Takata, Aoto Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03183 (`arXiv:2312.03183` / `arXiv:2312.03183v1`); DOI: https://doi.org/10.3934/krm.2023040; Kinetic and Related Models
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, conservation law, variational derivation, kinetic reduction, symmetry argument, boundary-layer impossibility proof, and analytical far-field asymptotic result in Sections 2–5 and Appendices A–B of `Note20231128.tex` (`arXiv:2312.03183v1`) is formalized inside `namespace Papers.arxiv_2312_03183` and proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

In Section 5, the numerical quadrature curves plotted in Figure 1 are empirical illustrations rather than mathematical theorems; all analytical statements and definitions in Section 5—the normalized volume fraction $\hat{\rho} = \frac{\pi}{6}\frac{\sigma^3}{m}\rho$, the hard-sphere close-packing fraction $\frac{\sqrt{2}\pi}{6}$, the two-term radial Taylor spherical integral, the Footnote 4 Boltzmann–Enskog equation of state and compressible Navier–Stokes–Fourier hydrostatic balance, the exact Lambert $W$ radial profile Eq. (61), its strict monotonicity and sub-Boltzmann growth rate, and its sharp $P \to \infty$ quadratic asymptotic—are formalized and proved. One printed coefficient in the $P \to \infty$ asymptotic formula on line 980 of `Note20231128.tex` is documented with a compiling counterexample and adjusted formulation in `## Formalization Notes` and `SourceErrata.lean`.

## Module Map

All declarations live in `Papers/arxiv_2312_03183/*.lean` under `namespace Papers.arxiv_2312_03183`:

| Module | Paper Section(s) | Summary of Formalized Results |
|:--- |:--- |:--- |
| `Kinematics.lean` | Secs. 2–3 | Three-dimensional Euclidean collision kinematics (`postVel`, `postVelStar`), momentum/energy/angular-momentum conservation (Eqs. (9a)–(9c)), Footnote 1 constraint rank defect, and spherical surface measure `sphereMeasure` on $S^2$ (area $4\pi$, orthogonal/antipodal invariance, isotropic moments, open-cap positivity). |
| `EnskogEquation.lean` | Secs. 2–3, App. A | Domain-adjusted correlation `domainCorr` (Eq. (5a)), Enskog gain/loss/net collision operators (Eqs. (1a)–(1c)), summational invariant functional equation (Eq. (8)), Lagrange multiplier stationarity (Eqs. (10)–(11)), velocity-space integration (Eq. (12)), and Appendix A jump relations (Eq. (64)). |
| `SummationalRigidity.lean` | Sec. 3, App. A | Three-dimensional conformal-Killing rigidity on connected open sets (`eq_const_add_linear_crossVec_of_conformalKillingOn`) and full converse characterization of spatially $C^2$ summational invariants (`eq_affine_rot_of_isSummationalInvariantOn`, Remark 3.1). |
| `CorrelationSymmetry.lean` | App. B, Sec. 4 | $N$-particle hard-sphere exclusion factorization (Eqs. (67d), (69b), (69c)), configuration integrals $Y$, $\Phi$, $\rho$ (Eqs. (67)–(68)), modified pair correlation `modifiedPairCorr` (Eq. (69a)), meridian and axial reflection symmetries (Appendix B, Cases I–II), Euclidean isometry propagation, bounded-domain positivity witnesses, and finite-volume / thermodynamic-limit reductions. |
| `MaxwellianCollision.lean` | Sec. 4 | Rigid-body flow `rigidFlowVel` (Eq. (13b)), local Maxwellian `localMaxwellian` (Eq. (13a)), Gaussian density and centred first-moment integrals, Lagrange multiplier dictionary (Eq. (14)), and Enskog collision reduction `enskogCollision_localMaxwellian` (Eqs. (18)–(21)). |
| `LocalMaxwellian.lean` | Sec. 4, App. A | Streaming operator (Eq. (22)), Grad moment system equivalence (Eqs. (23)–(26)) and continuity equation, admissible rigid-flow Maxwellian PDE characterization (Eqs. (29), (30), (33)), Remark 4.1 radial Boltzmann solution at $\sigma = 0$, and Appendix A conformal-Killing + chord derivation. |
| `CurvilinearFrames.lean` | Secs. 4.1–4.2 | Impermeable boundary predicate `IsImpermeable`, axial rotations `zRot`, axisymmetric flow characterization `rigidFlowVel_zRot_comm_iff`, and cylindrical `(eP, ePhi, eZ)` and spherical `(eR, eTheta, ePhi)` orthonormal frames. |
| `UnboundedDomain.lean` | Sec. 4.1 | Unbounded-domain ($D = \mathbb{R}^3$) Case 1 uniform-density rigidity (Eqs. (34)–(35) $\implies \bm{\omega} = \bm{0}$, $\bm{u} = \mathrm{const}$), global stationary Maxwellian solutions, and Case 2 cylindrical system (Eqs. (36a)–(36d)), $\omega_z = \mathrm{const}$, and Subcases 2a–2d (Eq. (39)). |
| `BoundedDomain.lean` | Sec. 4.2 | Bounded-domain impermeable-wall reductions: Case 1 circular cylinder (Eqs. (42a)–(42d), $\omega_z = \mathrm{const}$, Subcase 1a radial-uniformity impossibility, Subcase 1b Eq. (44), Subcase 1c) and Case 2 sphere (Eqs. (47)–(50), $\omega_z = \mathrm{const}$, $u_z = 0$, Eqs. (57)–(58), Subcase 2a radial-uniformity impossibility, Subcase 2b resting radial ODE). |
| `FarFieldAsymptotics.lean` | Sec. 5 | Normalized volume fraction and close-packing threshold (Figure 1), two-term radial Taylor spherical integral, Footnote 4 Boltzmann–Enskog equation of state and hydrostatic balance equivalence, Lambert $W$ profile `lambertWRadialProfile` (Eq. (61)), ODE uniqueness, sub-Boltzmann growth comparison, strict monotonicity, and sharp quadratic far-field limit $\frac{3 m \omega^2}{8\pi \sigma^3 R T}$. |
| `SourceErrata.lean` | Sec. 5 (line 980) | Parameter equivalence `paperFarFieldAsymptoticCoeff_eq_true_iff` and concrete unit-parameter counterexample `farFieldCoeff_counterexample` for the printed far-field quadratic coefficient. |
