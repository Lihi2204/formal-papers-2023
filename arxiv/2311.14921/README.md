# Formalization of *Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`)

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems,
analytical model derivations, spectral-graph transition criteria, and isolated edge-mode
calculations in Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands*
(`arXiv:2311.14921v1`, including Supplemental Material Sections (I)–(IV)).

All proofs are verified solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Numerical diagonalization plots (Figs. 2–4, S2, S3) and heuristic physical
discussions (such as the finite-size numerical DOS comparison in SM Sec. (II)(C)) are outside the
formal theorem inventory; every analytical claim and both numbered theorems (Theorems S1 and S2)
are formalized, and four localized typographical discrepancies in intermediate displays are
formally refuted and repaired (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

This file records factual mathematical discrepancies identified during the Lean 4 formalization of
Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`,
source file `arXiv_Graph_NH_bands_manuscript.tex`). Every item below
is a localized typographical discrepancy whose downstream physical and mathematical conclusions
remain valid after repair; each discrepancy is formally refuted on a concrete witness and repaired
under standard Lean axioms.

### 1. Hatano–Nelson local potential and intermediate linear DOS displays

- **Location**: `arXiv_Graph_NH_bands_manuscript.tex:79` (main text),
  `arXiv_Graph_NH_bands_manuscript.tex:222–225` (SM Sec. (II)(A), Eq. (S17)), and
  `arXiv_Graph_NH_bands_manuscript.tex:227–232` (SM Sec. (II)(A), Eq. (S18)),
  `arXiv:2311.14921v1`.
- **Note**:
  1. Main text line 79 writes the Hatano–Nelson local potential as
     $\Phi(E) = \frac{1}{2}\log\max(|E \pm \sqrt{E^2 - 4 t_R t_L}|)$ rather than
     $\Phi(E) = \log\left(\frac{1}{2}\max(|E \pm \sqrt{E^2 - 4 t_R t_L}|)\right)$.
     At $t_L = t_R = 1$, $E = 0$, the true local potential from Eq. (3) is $\Phi(0) = 0$, whereas
     the displayed formula gives $\frac{1}{2}\log 2 \ne 0$.
  2. SM Sec. (II)(A) (Eq. (S17), line 223) omits the logarithm altogether, writing
     $\Phi(E) = |t_L|\max(|\beta_+|, |\beta_-|)$ instead of
     $\log(|t_L|\max(|\beta_+|, |\beta_-|))$. At $t_L = t_R = 1$, $E = 0$, the displayed formula
     gives $1 \ne 0$.
  3. The intermediate lines of Eq. (S18) (lines 228–229) omit the $\frac{1}{2\pi}$
     factor from Eq. (S16) (line 211) and the logarithm on line 229. The final
     closed-form linear DOS $\frac{d\rho}{dE} = \frac{1}{\pi\sqrt{4 t_L t_R - E^2}}$ (main text
     line 79 and SM line 230) is exact.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2311_14921.hatanoNelson_mainText_potential_counterexample` and
    `Papers.arxiv_2311_14921.hatanoNelson_eqS9_counterexample`.
  - Repaired potential and exact linear DOS: `Papers.arxiv_2311_14921.hatanoNelson_localPotential`
    and `Papers.arxiv_2311_14921.hatanoNelson_linearDOS`.

### 2. Fan model Cardano root formula and intermediate linear DOS displays

- **Location**: `arXiv_Graph_NH_bands_manuscript.tex:238` and
  `arXiv_Graph_NH_bands_manuscript.tex:242,246–247` (SM Sec. (II)(B)), `arXiv:2311.14921v1`.
- **Note**:
  1. Line 238 writes the Cardano roots of $\beta^3 - E\beta + 1 = 0$ as
     $\beta_j(E) = e^{i\frac{2\pi}{3}j} C_+ + \frac{1}{3} E e^{-i\frac{2\pi}{3}j} C_+$ instead of
     $e^{i\frac{2\pi}{3}j} C_+ + \frac{E}{3 C_+} e^{-i\frac{2\pi}{3}j}$ (since $C_+ C_- = E/3$,
     giving $C_- = E/(3 C_+)$ rather than $\frac{1}{3} E C_+$). At $E = 0$, $C_+ = 0$, so the
     displayed expression evaluates to $0$ (not a root of $\beta^3 + 1 = 0$); at the endpoint
     $E = 3/4^{1/3}$ ($j = 0$), where $C_+ = C_- = -2^{-1/3}$, it evaluates to
     $-2^{-1/3}(1 + 2^{-2/3})$ instead of the actual root $C_+ + C_- = -2^{2/3}$.
  2. Lines 242 and 246–247 omit the logarithm around $|\beta_a \beta_b|$ in the difference
     quotients. The branch simplification on line 240
     ($\beta_j(E) = e^{i\frac{2\pi}{3}j} C_+ + e^{i\frac{2\pi}{3}(m-j)} C_-$) and the final linear
     DOS formula in Eq. (S19) (main text line 79 and SM line 251) are exact.
- **Formalization**:
  - Disproof: `Papers.arxiv_2311_14921.fan_cardano_line238_counterexample`.
  - Repaired branch roots and exact linear DOS: `Papers.arxiv_2311_14921.fan_cardano_roots_on_branch`
    and `Papers.arxiv_2311_14921.fan_linearDOS`.

### 3. Sylvester matrix display and entrywise index bounds

- **Location**: `arXiv_Graph_NH_bands_manuscript.tex:281–298` (SM Sec. (III)), `arXiv:2311.14921v1`.
- **Note**: The displayed Sylvester matrix (lines 281–288) omits the constant terms $f_0$
  and $g_0$, and the entrywise definition (lines 292–297) uses strict inequalities $0 \le j - i < n$
  and $0 < i - j \le m$ instead of $0 \le j - i \le n$ and $0 \le i - j \le m$. Dropping $f_0$ and
  $g_0$ breaks Theorem S2 ($\det \mathrm{Syl}_x[f, g] = \mathrm{Res}_x[f, g]$): for
  $f(x) = x - 1$ and $g(x) = x - 2$, the literal entrywise matrix is
  $\begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ with determinant $0$, while
  $\mathrm{Res}_x[f, g] = -1$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2311_14921.sylvesterPaperLiteral_counterexample`.
  - Repaired Sylvester matrix and Theorem S2: `Papers.arxiv_2311_14921.sylvesterPaper` and
    `Papers.arxiv_2311_14921.det_sylvesterPaper_eq_resultant`.

### 4. Diagonal entries of `M_edge(E)` in Case II of the nonzero edge-mode model

- **Location**: `arXiv_Graph_NH_bands_manuscript.tex:439–445` (SM Sec. (IV)(B), Case II display and
  line 445), `arXiv:2311.14921v1`.
- **Note**: For $H(\beta) = t_1 \sigma_0 + [u + \frac{v}{2}(\beta + \beta^{-1})]\sigma_x + \frac{v}{2i}(\beta - \beta^{-1})\sigma_y + i(g + t_2)\sigma_z$,
  the diagonal entries of the integrand in Eq. (S33) (lines 404–410) are
  $E - t_1 + i(g + t_2)$ and $E - t_1 - i(g + t_2)$. At $E = t_1 + i(g + t_2)$ (resp.
  $E = t_1 - i(g + t_2)$), only the $(2,2)$ (resp. $(1,1)$) entry vanishes, while the $(1,1)$
  (resp. $(2,2)$) entry equals $2i(g + t_2)$ (resp. $-2i(g + t_2)$), giving a nonzero contour
  integral whenever $g + t_2 \ne 0$ (including the Fig. S3(b) parameters $t_1 = 0.3, t_2 = 0.1,
  g = 0.3, v = 0.5$). Thus the reduced integrand display (lines 439–444) and the claim
  $[M_{\mathrm{edge}}(E)]_{11} = [M_{\mathrm{edge}}(E)]_{22} = 0$ on line 445 are false when
  $g + t_2 \ne 0$. However, because the *other* diagonal entry vanishes identically,
  $[M_{\mathrm{edge}}]_{11}[M_{\mathrm{edge}}]_{22} = 0$ still holds, so the off-diagonal display
  (lines 446–451) and the main conclusion $\det M_{\mathrm{edge}}(E) = 0 \iff |u| < |v|$ remain
  completely valid.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2311_14921.nonzeroEdge_caseII_diag_ne_zero` and
    `Papers.arxiv_2311_14921.nonzeroEdge_figS3b_counterexample`.
  - Repaired matrix entries and determinant characterization:
    `Papers.arxiv_2311_14921.nonzeroEdge_caseII_plus_entries_lt`,
    `Papers.arxiv_2311_14921.nonzeroEdge_caseII_plus_entries_gt`,
    `Papers.arxiv_2311_14921.nonzeroEdge_caseII_minus_entries_lt`,
    `Papers.arxiv_2311_14921.nonzeroEdge_caseII_minus_entries_gt`,
    `Papers.arxiv_2311_14921.nonzeroEdge_mode_iff`, and
    `Papers.arxiv_2311_14921.nonzeroEdge_mode_iff_real`.

## Source & Attribution

- **Title**: *Graph Morphology of Non-Hermitian Bands*
- **Author(s)**: Yuncheng Xiong, Haiping Hu
- **Copyright**: Copyright © 2023 Yuncheng Xiong, Haiping Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.14921 (`arXiv:2311.14921v1`); arXiv cond-mat.mes-hall (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2311_14921.lean`](Papers/arxiv_2311_14921/): Top-level export module.
- [`Papers/arxiv_2311_14921/Defs.lean`](Papers/arxiv_2311_14921/Defs.lean): Characteristic polynomials over
  `LaurentPolynomial ℂ`, sorted root moduli (`sortedRootNorms`, `nthRootNorm`), spectral graphs
  (`spectralGraph`), generalized Brillouin zones (`gbz`), rescaled spectra (`rescaledSpectrum`),
  integral and local potentials (`integralPotential`, `localPotential`), one-sided normal
  derivatives and linear DOS (`HasOneSidedDeriv`, `HasLinearDOS`), Pauli matrices via
  `TauCeti.pauli`, and block edge matrices (`edgeMatrix`, `edgeMatrixOne`).
- [`Papers/arxiv_2311_14921/LocalPotential.lean`](Papers/arxiv_2311_14921/LocalPotential.lean): Rescaled-spectrum
  intersection theorem (Eq. (2)), Jensen-formula derivation of the local potential from the
  integral potential (Eq. (3); SM Sec. (I), Eqs. (S11)–(S13)),
  openness and harmonicity of `Φ(E)` outside `G_H` (Eq. (4); SM Sec. (II), Eq. (S15)),
  finite-`N` Coulomb potential harmonicity (SM Sec. (I), Eq. (S10)), and a
  non-vacuity witness on the symmetric Hatano–Nelson polynomial.
- [`Papers/arxiv_2311_14921/HatanoNelson.lean`](Papers/arxiv_2311_14921/HatanoNelson.lean): Full analytical treatment of
  the Hatano–Nelson model (`H(β) = t_L β + t_R β⁻¹`): PBC ellipse and foci, OBC spectral graph and
  GBZ, exact local potential, linear DOS and endpoint divergence (SM Sec. (II)(A),
  Eq. (S18)), plus counterexamples to the intermediate potential typos (main text
  line 79 and SM Sec. (II)(A), Eq. (S17)).
- [`Papers/arxiv_2311_14921/FanModel.lean`](Papers/arxiv_2311_14921/FanModel.lean): Full analytical treatment of the
  three-fold symmetric fan model (`H(β) = β² + β⁻¹`): `ℤ₃`-symmetry, Cardano branch roots, exact
  OBC spectral graph, junction at `E = 0`, linear DOS along all three branches and endpoint
  divergence (SM Sec. (II)(B), Eq. (S19)), plus a counterexample to the Cardano typo
  on SM line 238.
- [`Papers/arxiv_2311_14921/ResultantAndTransitions.lean`](Papers/arxiv_2311_14921/ResultantAndTransitions.lean): Euler
  formula `n_V - n_E + n_F = 2` (Eq. (5)) and transition delta identity via
  `CombinatorialMap.SphericalGraph`, Theorems S1–S2 for polynomial resultants and Sylvester
  matrices (with counterexample and repair for the literal entrywise display on SM lines 292–297),
  endpoint and transition resultant criteria (Eqs. (6)–(7)), and the UVY, PT-like, and
  self-crossing transition models.
- [`Papers/arxiv_2311_14921/IsolatedEdgeModes.lean`](Papers/arxiv_2311_14921/IsolatedEdgeModes.lean): Contour-integral
  residue analysis of `M_edge(E)` (Eq. (8); SM Sec. (IV), Eq. (S23)) for the
  non-Hermitian SSH chain (zero modes iff `|t₁² - γ²/4| < t₂²`) and the chiral-symmetry-breaking
  model with nonzero edge modes (`E = t₁ ± i(g + t₂)` iff `|u| < |v|`), including counterexamples
  and repairs for the nonzero diagonal entries in Case II (SM Sec. (IV)(B), lines 439–445).

## Paper-to-Lean Correspondence

| Paper Reference | Formal Declaration (`Papers.arxiv_2311_14921.*`) | Module | Status |
| --- | --- | --- | --- |
| Eq. (1); SM Sec. (I) Eq. (S9) | `chpLaurent`, `sortedRootNorms`, `spectralGraph`, `gbz` | `Defs.lean` | Proved |
| Eq. (2) | `spectralGraph_eq_iInter_rescaledSpectrum` | `LocalPotential.lean` | Proved |
| Eq. (3); SM Sec. (I) Eqs. (S11)–(S13) | `integralPotential_eq_localPotential`, `integralPotential_indep_radius` | `LocalPotential.lean` | Proved |
| Eq. (4); SM Sec. (I) Eq. (S10), Sec. (II) Eq. (S15) | `isOpen_compl_spectralGraph`, `harmonicOnNhd_localPotential`, `harmonicOnNhd_coulombPotential` | `LocalPotential.lean` | Proved |
| Main text L50, L79; SM Sec. (II)(A) | `hatanoNelson_pbc_ellipse`, `hatanoNelson_spectralGraph`, `hatanoNelson_gbz`, `hatanoNelson_localPotential`, `hatanoNelson_linearDOS`, `hatanoNelson_linearDOS_tendsto_top` | `HatanoNelson.lean` | Proved (intermediate typos repaired; see `## Formalization Notes`) |
| Main text L79; SM Sec. (II)(B) | `fanPoly_z3_symm`, `fan_cardano_roots_on_branch`, `fan_spectralGraph`, `fan_junction_zero`, `fan_linearDOS`, `fan_linearDOS_tendsto_top` | `FanModel.lean` | Proved (Cardano typo repaired; see `## Formalization Notes`) |
| Eq. (5), Figs. 3–4 | `euler_formula_spectralGraph`, `euler_transition_delta`, `fig3_euler_faceCount`, `uvy_ptLike_transition_delta`, `selfCrossing_transition_delta` | `ResultantAndTransitions.lean` | Proved |
| SM Sec. (III) Theorem S1 | `resultant_eq_prod_roots`, `resultant_eq_zero_iff_common_root` | `ResultantAndTransitions.lean` | Proved |
| SM Sec. (III) Theorem S2 | `sylvesterPaper`, `det_sylvesterPaper_eq_resultant`, `sylvesterPaperLiteral_counterexample` | `ResultantAndTransitions.lean` | Proved (entrywise bounds repaired; see `## Formalization Notes`) |
| Eqs. (6)–(7), Transitions (i)–(iii) | `endpoint_resultant_eq_zero_iff`, `transition_nested_resultant_eq_zero_iff`, `uvy_fRes_eq`, `ptLike_nested_resultant_zero`, `ptLike_triple_root`, `uvy_cusp_factor`, `selfCrossing_transition_factor`, `selfCrossing_nested_resultant_zero` | `ResultantAndTransitions.lean` | Proved |
| Eq. (8); SM Sec. (IV)(A) (SSH) | `sshHam_det_sub`, `ssh_caseI_entries`, `ssh_caseI_det_ne_zero`, `ssh_caseII_entries_lt`, `ssh_caseII_entries_gt`, `ssh_zero_mode_iff`, `ssh_zero_mode_iff_real` | `IsolatedEdgeModes.lean` | Proved |
| Eq. (8); SM Sec. (IV)(B) (Nonzero edge modes) | `nonzeroEdgeHam_det_sub`, `nonzeroEdge_caseI_det_ne_zero`, `nonzeroEdge_caseII_diag_ne_zero`, `nonzeroEdge_figS3b_counterexample`, `nonzeroEdge_mode_iff`, `nonzeroEdge_mode_iff_real` | `IsolatedEdgeModes.lean` | Proved (Case II diagonal entries repaired; see `## Formalization Notes`) |
