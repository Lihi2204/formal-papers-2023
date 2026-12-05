# Constant Vorticity Two-Layer Water Flows in the $\beta$-Plane Approximation

Formalization in Lean 4 of Yuchao He, Yongli Song, and Yonghui Xia, *Constant vorticity two-layer water flows in the $\beta$-plane approximation with centripetal forces* (`arXiv:2307.08522v2`).

## Formalization Notes

The notes below record mathematical discrepancies between literal formulas or claims in `3D_wave_8_Aug-2023.tex` (`arXiv:2307.08522v2`, by Yuchao He, Yongli Song, and Yonghui Xia) and the governing equations of the paper. Each discrepancy below is shown not to hold as stated via counterexample on a genuine $\beta$-plane fluid flow in `Papers/arxiv-2307.08522/Errata.lean` (under standard Lean axioms), while the corresponding amended statement is proved in the main modules.

### 1. Sign of Centripetal and Gravitational Terms in the Modified Pressure $\widetilde{P}$

- **Source location**: Section 2, unnumbered display preceding Eq. (2.3) (`3D_wave_8_Aug-2023.tex`, line 109).
- **Source statement**: Defines $\widetilde{P}$ by
  $$\frac{\widetilde{P}}{\rho} = \frac{P}{\rho} - \frac{\Omega^2}{2} y^2 + (\Omega^2 R - g) z$$
  and asserts that this transformation converts Eq. (2.1) (lines 97–103) into Eq. (2.3) (lines 110–116).
- **Note**: Differentiating the literal expression yields $\widetilde{P}_y/\rho = P_y/\rho - \Omega^2 y$ and $\widetilde{P}_z/\rho = P_z/\rho + \Omega^2 R - g$, which doubles the centripetal and gravitational terms instead of canceling $+\Omega^2 y$ and $-\Omega^2 R - g$ in Eq. (2.1).
- **Formalization & counterexample**: Using $\widetilde{P}/\rho = P/\rho + \frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z$ (`modifiedPressure` in `Defs.lean`), `isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn` (`VorticityPDE.lean`) proves equivalence of Eq. (2.1) and Eq. (2.3). The literal formula (`modifiedPressurePaperLiteral`) is disproved on a steady zonal $\beta$-plane Euler solution in `exists_counterexample_modifiedPressurePaperLiteral` (`Errata.lean`).

### 2. Vertical Pressure Gradient Sign in Theorem 3.1 and Eq. (3.5)

- **Source location**: Section 3, Theorem 3.1 (lines 147–156), proof lines 225, 228, 238, and Eq. (3.5) (line 241).
- **Source statement**: States $u_1 = -\Omega^2/\beta$ (line 150) alongside $+\frac{\Omega^2}{2} y^2$ in $P_1$ (line 225) and $a(t) = \Omega^2/\beta$ (line 238), concluding that
  $$P_1 = \rho_1 \left[\left(\frac{2\Omega^3}{\beta} - \Omega^2 R + g\right) z + c_1(t)\right].$$
- **Note**: Substituting $u_1 = -\Omega^2/\beta$, $v_1 = w_1 = 0$ into the vertical momentum equation $P_{1z} = \rho_1 (2\Omega u_1 + \Omega^2 R - g)$ in Eq. (2.1) (line 101) gives $P_{1z} = \rho_1 \left(-\frac{2\Omega^3}{\beta} + \Omega^2 R - g\right) = -\rho_1 k$, where $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$, so the linear-in-$z$ coefficient is $-k$ rather than $+k$.
- **Formalization & counterexample**: `theorem1_lowerLayer_solution` (`LowerLayer.lean`) proves $u_1 = (-\Omega^2/\beta, 0, 0)$ and $P_1(p, t) = \rho_1 (-k z + c_1(t))$, while `exists_counterexample_theorem1_pressure_sign` (`Errata.lean`) disproves the $+k z$ representation on a genuine lower-layer flow satisfying all hypotheses of Theorem 3.1.

### 3. Sign of $k$ and Omitted $P_{\mathrm{atm}}$ in Theorem 3.3's Pressure Formulas

- **Source location**: Section 3, Theorem 3.3 (`3D_wave_8_Aug-2023.tex`, lines 256, 260, 297, 301).
- **Source statement**: With $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$, states
  $$P_2 = k \rho_2 (z - \eta_2(x, y, t)) + P_{\mathrm{atm}} \quad \text{and} \quad P_1 = \rho_1 k z + (\rho_2 - \rho_1) k \eta_1(x, y, t) - \rho_2 k \eta_2(x, y, t).$$
- **Note**: First, $P_{2z} = -\rho_2 k$ together with $P_2|_{z=\eta_2} = P_{\mathrm{atm}}$ gives $P_2 = -\rho_2 k (z - \eta_2) + P_{\mathrm{atm}}$ (with $-k$ rather than $+k$). Second, continuity of pressure across $z = \eta_1$ transfers $+P_{\mathrm{atm}}$ into $P_1$ (as in line 301, apart from the sign of $k$), whereas line 260 omits $+P_{\mathrm{atm}}$ in addition to using $+k$.
- **Formalization & counterexample**: `theorem2_twoLayer_solution` (`TwoLayer.lean`) proves $P_2 = -\rho_2 k (z - \eta_2) + P_{\mathrm{atm}}$ and $P_1 = -\rho_1 k z + (\rho_1 - \rho_2) k \eta_1 + \rho_2 k \eta_2 + P_{\mathrm{atm}}$. Both literal formulas from lines 256 and 260 are disproved on a genuine two-layer flow with $P_{\mathrm{atm}} = 5$ in `exists_counterexample_theorem2_pressure_formula` (`Errata.lean`).

### 4. Omitted Density Factor $\rho_1$ and Sign of $k$ in Remarks 3.4 and 3.6

- **Source location**: Section 3, Remark 3.4 (`3D_wave_8_Aug-2023.tex`, line 306) and Remark 3.6 (line 334).
- **Source statement**: For equal densities $\rho_1 = \rho_2$ in Remark 3.4, writes $P_1 = \left(\frac{2\Omega^3}{\beta} - \Omega^2 R + g\right)(z - \eta_2(x, y, t)) + P_{\mathrm{atm}}$. For an $n$-layer flow with flat top $\eta_n = d_0$ and $\rho_1 = \dots = \rho_n$ in Remark 3.6, writes $P = \left(\frac{2\Omega^3}{\beta} - \Omega^2 R + g\right)(z - d_0) + P_{\mathrm{atm}}$.
- **Note**: Both formulas omit the common fluid density factor $\rho_1$ multiplying $z - \eta_2$ (respectively $z - d_0$) and retain $+k$ in place of $-k$.
- **Formalization & counterexample**: `remark33_equalDensity_twoLayer` (`TwoLayer.lean`) and `remark35_flatTop_equalDensity` (`MultiLayer.lean`) establish $P = -\rho_1 k (z - \eta_2) + P_{\mathrm{atm}}$ and $P = -\rho_1 k (z - d_0) + P_{\mathrm{atm}}$, respectively, while `exists_counterexample_remark33_and_remark35_density_factor` (`Errata.lean`) disproves the $\rho_1$-free expression for $\rho_1 = \rho_2 = 2$.

### 5. Vertical Interface Ordering $\eta_j \le \eta_{j+1}$ for $n \to \infty$ Convergence in Remark 3.5

- **Source location**: Section 3, Remark 3.5 (`3D_wave_8_Aug-2023.tex`, lines 311–320).
- **Source statement**: Writes the $i$-th layer pressure Eq. (3.6) with $+\rho_i k z$ instead of $-\rho_i k z$, bounds $|P_1^{n+p} - P_1^n| \le k \sup_{j \ge 1} \rho_j \sum_{j=n}^{n+p} |\eta_j - \eta_{j+1}|$, and asserts that $\{P_1^n(x, y, z, t)\}_{n \ge 1}$ converges uniformly whenever $\{\rho_i\}_{i \ge 1}$ is bounded and $\{\eta_i(x, y, t)\}_{i \ge 1}$ converges uniformly.
- **Note**: Without the vertical ordering $\eta_j \le \eta_{j+1}$ of the stratified layers (under which $\sum_{j=n}^{n+p-1} |\eta_j - \eta_{j+1}| = \eta_{n+p} - \eta_n$ telescopes), bounded densities $1 \le \rho_j \le 3$ and uniformly convergent surfaces $\eta_j \to 0$ allow alternating oscillations for which $\sum_{j=0}^{n-1} \rho_{j+1}(\eta_j - \eta_{j+1})$ is not Cauchy.
- **Formalization & counterexample**: `remark34_lowestLayer_cauchy_bound` and `remark34_lowestLayer_tendstoUniformly` (`MultiLayer.lean`) prove the telescoping Cauchy bound and uniform convergence under $0 \le \rho_j \le M_\rho$ and $\eta_j \le \eta_{j+1}$, while `exists_counterexample_remark34_unmonotone_divergence` (`Errata.lean`) exhibits $\rho_j \in \{1, 3\}$ and $\eta_j(x, y, t) = (-1)^j / (j + 1) \to 0$ for which $\{P_1^n\}_{n \ge 1}$ diverges everywhere.

### 6. Minor Intermediate Typographical Notes in the Section 3 Characteristic Expansion

- **Source location**: Section 3, proof of Theorem 3.1 (`3D_wave_8_Aug-2023.tex`, lines 179, 184, 185, 212).
- **Note**: Lines 179 and 184 print $r_2, r_3$ for $\Lambda_2, \Lambda_3$; line 184 omits $+\alpha V_{1n}$ (where $\alpha = \frac{\beta(\Lambda_3 + \beta y)}{\Lambda_2 + 2\Omega}$) in the first curl component; line 185 prints $+\beta y V_{1m}$ in place of $-\beta y V_{1m}$; and line 212 prints $-\Lambda_2$ instead of $-\Lambda_2 x$ in $w_1 = b(t) - \Lambda_2 x + \Lambda_1 y$. The exact algebraic identities are formalized in `Papers/arxiv-2307.08522/Characteristics.lean`.

## Source & Attribution

- **Title**: *Constant vorticity two-layer water flows in the $\beta$-plane approximation with centripetal forces*
- **Author(s)**: Yuchao He, Yongli Song, Yonghui Xia
- **Copyright**: Copyright © 2023 Yuchao He, Yongli Song, Yonghui Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.08522 (`arXiv:2307.08522v2`); arXiv `math.CA` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate propositions, theorems, and remarks from `arXiv:2307.08522v2` (`3D_wave_8_Aug-2023.tex`) are formalized inside `namespace Papers.«arxiv-2307.08522»` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- Several displayed formulas in `arXiv:2307.08522v2` contain sign or factor slips (notably the signs in the modified pressure $\widetilde{P}$, the sign of $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$ in the vertical pressure gradient, the omitted $P_{\mathrm{atm}}$ in Theorem 3.3's $P_1$, the omitted density factor $\rho_1$ in Remarks 3.4 and 3.6, and the vertical interface monotonicity condition $\eta_j \le \eta_{j+1}$ needed for the $n \to \infty$ convergence claim in Remark 3.5). The main theorems prove the mathematically corrected formulas, while `Papers/arxiv-2307.08522/Errata.lean` provides compiling counterexamples on genuine layered $\beta$-plane flows for the literal source expressions (see `## Formalization Notes`).

## Module Map & Source Correspondence

| Module | Source section (`arXiv:2307.08522v2`) | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2307.08522.lean` | Umbrella export | Publicly re-exports all seven leaf modules |
| `Papers/arxiv-2307.08522/Defs.lean` | Section 2 & Section 3 setup | `spatialPos`, `coriolisVec`, `pressureCoeffK`, `modifiedPressure`, `layerDomain`, `IsBetaPlaneEulerOn`, `IsTransformedBetaPlaneEulerOn`, `HasConstantVorticityOn`, `IsLinearizedVorticityPDEOn`, `HasFlatBedKinematicBC`, `HasInterfaceKinematicBC`, `HasBoundedYDeriv`, `HasBoundedSurfacePressureYDeriv`, `IsLowerLayerBetaPlaneFlow`, `IsTwoLayerBetaPlaneFlow`, `IsMultiLayerBetaPlaneFlow` |
| `Papers/arxiv-2307.08522/VorticityPDE.lean` | Section 2 (Eqs. (2.1)–(2.5)) | `isBetaPlaneEulerOn_iff_coords`, `isTransformedBetaPlaneEulerOn_iff_coords`, `hasConstantVorticityOn_iff_coords`, `isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn`, `IsTransformedBetaPlaneEulerOn.isLinearizedVorticityPDEOn`, `IsBetaPlaneEulerOn.isLinearizedVorticityPDEOn` |
| `Papers/arxiv-2307.08522/Characteristics.lean` | Section 3 method of characteristics (Theorem 3.1 proof, part 1) | `charCoordM`, `charCoordN`, `charInvPoint`, `charInvPoint_charCoord`, `local_characteristic_velocity_derivs`, `constantVorticity_velocity_structure`, `constantVorticity_flatBed_structure` |
| `Papers/arxiv-2307.08522/LowerLayer.lean` | Section 3 Theorem 3.1, Eq. (3.5) & Remark 3.2 | `zonalFlow_pressure_quadratic`, `zonalFlow_speed_of_bounded_surface_pressure_yDeriv`, `zonalFlow_speed_of_bounded_interior_pressure_yDeriv`, `theorem1_lowerLayer_solution`, `theorem1_lowerLayer_solution_of_interior_pressure_bdd`, `remark32_singleLayer_flat_surface` |
| `Papers/arxiv-2307.08522/TwoLayer.lean` | Section 3 Theorem 3.3 & Remark 3.4 | `upperLayer_vorticity_and_transverse_velocity_eq_zero`, `theorem2_twoLayer_solution`, `remark33_equalDensity_twoLayer` |
| `Papers/arxiv-2307.08522/MultiLayer.lean` | Section 3 Remark 3.5 (Eq. (3.6)), Remark 3.6 & non-vacuity | `multiLayerPressureFormula`, `lowestLayerPressureSeq`, `remark34_multiLayer_solution`, `remark34_lowestLayer_cauchy_bound`, `remark34_lowestLayer_tendstoUniformly`, `remark35_flatTop_equalDensity`, `remark35_multiLayer_flow_flatTop_equalDensity`, `exists_nonvacuous_timeDependent_twoLayerFlow` |
| `Papers/arxiv-2307.08522/Errata.lean` | Source discrepancy counterexamples | `exists_counterexample_modifiedPressurePaperLiteral`, `exists_counterexample_theorem1_pressure_sign`, `exists_counterexample_theorem2_pressure_formula`, `exists_counterexample_remark33_and_remark35_density_factor`, `exists_counterexample_remark34_unmonotone_divergence` |
