# Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, constructions, calculations, and
theorems in Christos Savvopoulos and Panayiotis Stavrinos, *Anisotropic Conformal Dark Gravity on
the Lorentz Tangent Bundle Spacetime*, `arXiv:2308.13308v1` (Physical Review D 108, 044048
(2023)).

## Source & Attribution

- **Title**: *Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime*
- **Author(s)**: Christos Savvopoulos, Panayiotis Stavrinos
- **Copyright**: Copyright © 2023 Christos Savvopoulos, Panayiotis Stavrinos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13308 (`arXiv:2308.13308v1`); DOI: https://doi.org/10.1103/PhysRevD.108.044048; Physical Review D 108, 044048 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Domain representation**: Base manifolds and tangent-bundle coordinates are represented on
  canonical `EuclideanSpace ℝ (Fin n)` / `Fin 4` coordinate charts using `Mathlib` linear/matrix
  algebra and `TauCeti` / `PaperLib` calculus, Christoffel, and Minkowski bilinear-form APIs
  (`FinslerGeometry.partialDeriv`, `christoffelSecondKind`, `minkowskiBilin4CLM`).
* **Equation numbering convention**: Throughout the Lean docstrings and identifier names,
  parenthetical references such as `Eq. (245)` or `Eqs. (457)--(497)` refer to line numbers in
  `apssamp.tex`. See [Formalization Notes](#formalization-notes) for the mapping to compiled
  sections and `apssamp.tex` line numbers.
* **Figures, conceptual diagram, and prose footnotes**:
  * `Graph 1` (`apssamp.tex`, Section 5, lines 553–562) is a conceptual flowchart summarizing
    qualitative relationships among dark matter, dark energy, the conformal factor `f(x, y)`, the
    vertical `S`-curvature, and the dynamical `Λ` term; its underlying mathematical formulas are
    formalized in `FLRWConformalRicci.lean`, `Cosmology.lean`, and `CosmologyPaperEqs.lean`.
  * `Fig1.pdf` (Fig. 1, `apssamp.tex` lines 601–612) and `Fig2.pdf` (Fig. 2, `apssamp.tex` lines
    630–642) are numerical plots and observational comparisons (`Ω_DE`, `Ω_m`, `w_DE`, and 580 SN Ia
    data points from the Union2.1 sample against `Λ`CDM). The analytical formulas for `dustDensity`,
    `matterDensityParam`, `deDensityParam`, `effDEEoS`, `cosmoRedshift`, `luminosityDistance`, and
    `distanceModulus` are formalized in `CosmologyLinear.lean`, while plotting and numerical curve
    fitting are outside the scope of theorem formalization.
  * Footnotes 1–4 (`apssamp.tex`, lines 215, 286, 299, 398) are prose scope remarks (omitting the
    `P`-curvature study, setting `G = 1`, assuming unequal Ricci curvatures unless stated, and
    leaving vertical thermodynamic properties outside the scope).

## Module Map

Modules directory: [Papers/arxiv_2308_13308/](Papers/arxiv_2308_13308/) (concrete leaf modules are imported directly; no umbrella root `.lean` module).

| Module | Source Section | Contents |
| --- | --- | --- |
| [Defs.lean](Papers/arxiv_2308_13308/Defs.lean) | Sec. 2 | Base metric `γ`, inverse `γ⁻¹`, Christoffel symbols, Cartan `N^a_μ`, adapted frame `{δ_μ, ∂̄_a}`, non-integrability `R^c_{ρσ}`, conformal Sasaki metric `𝒢`. |
| [AdaptedCalculus.lean](Papers/arxiv_2308_13308/AdaptedCalculus.lean) | Sec. 2 | Inverse-metric derivatives, exponential/logarithmic rules, Leibniz rules, commutator `[δ_σ, δ_ρ]`. |
| [DConnection.lean](Papers/arxiv_2308_13308/DConnection.lean) | Sec. 2 | Metrical d-connection `(L, L̃, C, C̃)`, torsion-freeness, horizontal/vertical metric compatibility. |
| [Curvature.lean](Papers/arxiv_2308_13308/Curvature.lean) | Sec. 2 | Curvature d-tensors `(R, P, S)` and exact decompositions in terms of `K` and `f`. |
| [RicciCurvature.lean](Papers/arxiv_2308_13308/RicciCurvature.lean) | Sec. 2 | Horizontal/vertical/base Ricci tensors and scalars, symmetry, repaired conformal decompositions, and paper formulas for comparison. |
| [FieldEquations.lean](Papers/arxiv_2308_13308/FieldEquations.lean) | Sec. 2 | Bundle Einstein equations, scalar trace `ℛ = -𝒯/(n - 1)`, Ricci form, sector equivalence, flat vacuum witness. |
| [Geodesics.lean](Papers/arxiv_2308_13308/Geodesics.lean) | Sec. 3 | Absolute energy `ℰ`, vertical Hessian metric `g̃_{ab}`, inverse vs. raised `g̃^{ab}`, spray `G^a`, `r^a`/`l^a`, Riemannian reduction. |
| [Minkowski.lean](Papers/arxiv_2308_13308/Minkowski.lean) | Sec. 4 | 4D Minkowski base `η = diag(1,-1,-1,-1)`, curvatures, direction-only `f(y)` non-flatness, and fluid field equations. |
| [MinkowskiAnsatz.lean](Papers/arxiv_2308_13308/MinkowskiAnsatz.lean) | Sec. 4 | Separated ansatz `F(x, y)`, spatial equality, domain constancy, thermodynamic metric law `g = χ (ρ - φ)² η`, and global witness. |
| [FLRWBase.lean](Papers/arxiv_2308_13308/FLRWBase.lean) | Sec. 5, App. A | 4D FLRW metric, 19 non-zero Christoffel symbols, 16 Cartan `N^a_μ` components, non-integrability, App. A `N^1_3` comparison. |
| [FLRWRicci.lean](Papers/arxiv_2308_13308/FLRWRicci.lean) | Sec. 5 | 4D FLRW base Riemannian Ricci tensor `K_{νρ}` and scalar `K`. |
| [FLRWConformalRicci.lean](Papers/arxiv_2308_13308/FLRWConformalRicci.lean) | Sec. 5 | 4D FLRW conformal Ricci components, scalars, isotropic `f(x, y⁰)` case, and stated Section 5 expressions. |
| [Cosmology.lean](Papers/arxiv_2308_13308/Cosmology.lean) | Sec. 5.1 | FLRW fluid stress–energy, traces, true generalized Friedmann equations, GR limit, isotropic `f(x, y⁰)` equation. |
| [CosmologyPaperEqs.lean](Papers/arxiv_2308_13308/CosmologyPaperEqs.lean) | Sec. 5.1 | Printed Friedmann-like equations (`X, Φ, Ψ, 𝔇, ρ_DE, p_DE`), GR and dynamical-`Λ` reductions, and `apssamp.tex` line 546. |
| [CosmologyLinear.lean](Papers/arxiv_2308_13308/CosmologyLinear.lean) | Sec. 5.1 | Linear conformal model `β t + μ y⁰ + ν y¹`, `Ω_m + Ω_DE = 1`, `d_L(z)`, `μ(d_L)`, and exact witnesses. |
| [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean) | Secs. 2–4, App. A | Explicit counterexamples to stated formulas in Sections 2, 3, 4, and Appendix A. |
| [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean) | Sec. 5 | Explicit counterexamples to stated FLRW Ricci, scalar, isotropic, and linear cosmology formulas in Section 5. |

## Formalization Notes

Discrepancies identified between stated formulas in `arXiv:2308.13308v1` and their underlying
geometric derivations—together with compiling Lean counterexamples and repaired formulations—are
documented in [Formalization Notes](#formalization-notes).

This document records mathematical discrepancies identified during the Lean 4 formalization of
Christos Savvopoulos and Panayiotis Stavrinos, *Anisotropic Conformal Dark Gravity on the Lorentz
Tangent Bundle Spacetime* (`arXiv:2308.13308v1`, Physical Review D 108, 044048 (2023)). Every item
below is accompanied by a compiling Lean 4 counterexample verifying all standing assumptions of the
paper and by the corresponding repaired statement proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

> **Line-number convention**: Throughout the Lean modules (`RicciCurvature.lean`, `Geodesics.lean`,
> `Minkowski.lean`, `FLRWBase.lean`, `FLRWConformalRicci.lean`, `Cosmology.lean`,
> `CosmologyPaperEqs.lean`, `CosmologyLinear.lean`, `ErrataCounterexamples.lean`, `FLRWErrata.lean`),
> parenthetical citations such as `Eq. (245)` or
> `Eqs. (457)--(497)` refer to **line numbers in `apssamp.tex`**.
> Each entry below also cites the compiled paper section and `apssamp.tex` line numbers.

### Section 2: General Conformal Ricci Tensors and Scalars

1. **Horizontal Ricci Hessian and gradient parts `\mathcal{L}_{\nu\rho}` and `M_{\nu\rho}`**
   (Sec. 2, `apssamp.tex` lines 245, 249):
   * *Stated formula*: `paperRicciL` omits the `-(n - 1) ∇_ρ(δ_ν f)` trace terms (`-(n - 1) δ_ρ δ_ν f
     + (n - 1) γ^κ_{νρ} δ_κ f` from contracting `curvDecompL`), so `repairedRicciL - paperRicciL =
     -(n - 1) horizCovDerivF` everywhere and `paperRicciL = ∂_ρ ∂_ν f - γ_{νρ} □_H f` on flat
     `γ, N = 0` (canceling to `0` at `(1, 1)` for `f = (x¹)²`, rather than yielding
     `-(n - 2) ∇_ρ(δ_ν f) - γ_{νρ} □_H f`), while `paperRicciM` reads
     `γ_{νρ} |\nabla_H f|² - δ_ν f δ_ρ f`, omitting the dimensional factor `(n - 2)` and carrying
     the opposite overall sign (`repairedRicciM = -(n - 2) paperRicciM` for symmetric `γ`).
   * *Counterexamples*: `eq245_paperRicciL_counterexample` (`repairedRicciL ... 1 1 = -6 ≠ 0`) and
     `eq249_paperRicciM_counterexample` (`repairedRicciM ... 1 1 = 2 ≠ -1`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `repairedRicciL`, `repairedRicciM`, and `horizRicci_eq_decomp` in
     [RicciCurvature.lean](Papers/arxiv_2308_13308/RicciCurvature.lean).

2. **Vertical Ricci tensor `S_{bc}`** (Sec. 2, `apssamp.tex` line 257):
   * *Stated formula*: `paperVertRicci` carries mismatched dimensional contraction factors relative
     to contracting `vertCurvS` (`S_b^a_{ca}`).
   * *Counterexample*: `eq257_paperVertRicci_counterexample` (`vertRicci ... 0 0 = -3 ≠ 0`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `vertRicci_eq_decomp` in [RicciCurvature.lean](Papers/arxiv_2308_13308/RicciCurvature.lean).

3. **Horizontal and vertical curvature scalars `R`, `S`, and `\tilde{S}`** (Sec. 2, `apssamp.tex`
   lines 269–271, 279, 283):
   * *Stated formula*: `paperScalarL` simplifies identically for every `C²` symmetric nondegenerate
     `γ` to `-(n - 1) Δ_H f` (half of the true trace `tr_γ(repairedRicciL) = -2(n - 1) Δ_H f`, so
     `2⁻¹ paperScalarL` halves `-(n - 1) Δ_H f` in `horizScalarR`), and line 271 (`paperScalarM`)
     gives `(e^{-f}/4)(n - 1) |\nabla_H f|²` instead of `-(n - 1)(n - 2) |\nabla_H f|²`
     (introducing a spurious `e^{-f}/4`, flipping the sign, and omitting `n - 2`). Meanwhile,
     `paperVertScalarSTilde` (line 283) yields `(1/3)(-2(n - 1) Δ_V f + (n - 1) |\nabla_V f|²)`,
     so `paperVertScalarS = (3/4) e^{-f} paperVertScalarSTilde` (line 279) yields
     `e^{-f} (-((n - 1)/2) Δ_V f + ((n - 1)/4) |\nabla_V f|²)`, halving the negative `Δ_V f`
     coefficient `-(n - 1)` and flipping the sign and `(n - 2)` factor on `|\nabla_V f|²` (whereas
     `\Delta_V f` flips sign in Section 5, `apssamp.tex` line 497).
   * *Counterexamples*: `eq269_271_horizScalarR_counterexample` (`horizScalarR = -15/2 ≠ -45/16`)
     and `eq279_283_vertScalarS_counterexample` (`vertScalarS = -3/2 ≠ 3/4` for `f = y⁰`, and
     `vertScalarS = -6 ≠ -3` for `f = (y⁰)²`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `horizScalarR_eq_decomp`, `vertScalarS_eq_decomp`, and
     `bundleScalarR_eq_decomp` in [RicciCurvature.lean](Papers/arxiv_2308_13308/RicciCurvature.lean).

### Section 3: Geodesic Metric Inverse, Spray, and Lagrange Part

4. **Vertical geodesic inverse metric `\tilde{g}^{ab}` and `\sigma`-power convention** (Sec. 3,
   `apssamp.tex` line 316):
   * *Stated formula*: Defines `\tilde{g}^{ab}` by index-raising `\tilde{g}_{cd}` via
     `g^{ac} g^{db} \tilde{g}_{cd}` (`paperGeodMetricTildeRaised`) rather than the matrix inverse
     `(\tilde{g}_{cd})^{-1}` (`geodMetricTildeInv`). In addition, line 316 uses powers
     `\sigma^{-3} \sigma^{ab}` and `\sigma^{-2} \sigma^a` (consistent with `\gamma`-raised
     `\sigma^{ab}, \sigma^a`), which clashes with the `g`-raised convention `\sigma^a = g^{ab}
     \bar{\partial}_b \sigma` used in line 327 / line 324.
   * *Counterexamples*: `eq316_geodMetricTildeInv_counterexample` (`geodMetricTildeInv ... 0 0 =
     2/(7e) ≠ 7/(2e) = paperGeodMetricTildeRaised ... 0 0`) and
     `eq316_sigma_power_clash_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `geodMetricTildeInv` and `sprayCoeff_eq_decomp` in
     [Geodesics.lean](Papers/arxiv_2308_13308/Geodesics.lean).

5. **Geodesic spray bracket and spray coefficient `G^a`** (Sec. 3, `apssamp.tex` lines 324–325):
   * *Stated formula*: Line 325 prints `+ \delta^\mu_b (\mathcal{E}/\sigma)\sigma_\mu` where
     differentiating `-\partial_b \mathcal{E}` produces `-(\mathcal{E}/\sigma)\partial_b \sigma`
     (`paperEq325SprayBracket`). Line 324 (`paperEq324SprayCoeff`) inherits both the raised-index
     prefactor `paperGeodMetricTildeRaised` from line 316 and this `+` sign error.
   * *Counterexamples*: `eq325_sprayBracket_counterexample` (`sprayBracket = 1 ≠ 3 =
     paperEq325SprayBracket`) and `eq324_sprayCoeff_counterexample` (`sprayCoeff = 1/7 ≠ 7/2 =
     paperEq324SprayCoeff`, and `repairedRaisedSprayCoeff = 7/4 ≠ 7/2`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `sprayBracket_eq`, `sprayCoeff`, and `sprayCoeff_eq_decomp` in
     [Geodesics.lean](Papers/arxiv_2308_13308/Geodesics.lean).

6. **Generalized-Lagrange geodesic deviation `l^a`** (Sec. 3, `apssamp.tex` line 341):
   * *Stated formula*: `paperEq341La` omits a factor of `2` in `2 \sigma \gamma_{bc\mu} y^c y^\mu`,
     repeats the `+` sign error from line 325, and omits `1/2` and `\sigma` factors in the trailing
     terms.
   * *Counterexample*: `eq341_lagrangeGeodPart_counterexample` (`trueLagrangeGeodPart = -3/14 ≠ 6`,
     and `raisedLagrangeGeodPart = 3 ≠ 6`) in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `trueLagrangeGeodPart` and `isBundleGeodesic_iff_riem_of_baseOnly` in
     [Geodesics.lean](Papers/arxiv_2308_13308/Geodesics.lean).

### Section 4: Anisotropic Conformal Minkowski Spacetime

7. **4D Minkowski Ricci tensors and scalars** (Sec. 4, `apssamp.tex` lines 373–376):
   * *Stated formula*: `paperMinkowskiRicciR`, `paperMinkowskiRicciS`, `paperMinkowskiR`, and
     `paperMinkowskiS` specialize the Section 2 contraction formulas to 4D Minkowski space.
   * *Counterexamples*: `eq373_374_minkowskiRicci_counterexample` and
     `eq375_376_minkowskiScalars_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `horizRicci_minkowskiPlusMinus`, `vertRicci_minkowskiPlusMinus`,
     `horizScalarR_minkowskiPlusMinus`, and `vertScalarS_minkowskiPlusMinus` in
     [Minkowski.lean](Papers/arxiv_2308_13308/Minkowski.lean).

8. **Spatial fluid stress signature** (Sec. 4, `apssamp.tex` lines 387, 395):
   * *Stated formula*: Prints `g_{ij} p = e^f I_3 p` and `g_{ij} \psi = e^f I_3 \psi`, whereas
     under the paper's signature `\eta = diag(1, -1, -1, -1)` (`minkowskiPlusMinus`), the spatial
     conformal metric block satisfies `g_{ij} = -e^f \delta_{ij}`.
   * *Counterexample*: `eq387_395_fluid_sign_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
   * *Repaired statements*: `diagFluidStress` and `satisfiesBundleFieldEqs_minkowski_diag` in
     [Minkowski.lean](Papers/arxiv_2308_13308/Minkowski.lean).

9. **Diagonal flat-base field equations and thermodynamic metric law** (Sec. 4, `apssamp.tex` lines 406–443):
   * *Stated formula*: `paperFlatFieldEquations` is bidirectionally inequivalent to the true
     bundle Einstein field equations `SatisfiesBundleFieldEqs`: the separated quadratic witness
     `(f_sep, (0, 0))` satisfies `paperFlatFieldEquations` while violating `SatisfiesBundleFieldEqs`
     for all `(pH, pV)`, whereas `f_time(x, y) = (x⁰)²` satisfies `SatisfiesBundleFieldEqs` while
     violating `paperFlatFieldEquations` for all `(pH, pV)`. Moreover, the thermodynamic metric law
     `g = χ (ρ - φ)² η` (lines 439–443) holds under `paperFlatFieldEquations`
     (`conformal_metric_thermodynamic_law`), whereas taking the separated ansatz
     `F(x, y) = 2 + (x¹)² + (x²)² + (x³)²` (`μ_j = 0`) with `f = -2 ln F` and strictly base-only
     `ρ(x), p(x) : M → ℝ` solving `SatisfiesBundleFieldEqs` globally violates
     `∃ χ, ∀ q, exp (f q) = χ (ρ q.1 - φ q)²` (`1/36 ≠ 1/4`).
   * *Counterexamples*: `sec4_flatFieldEquations_counterexample` in
     [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean), and
     `eq441_thermodynamic_law_trueFieldEqs_counterexample` in
     [MinkowskiAnsatz.lean](Papers/arxiv_2308_13308/MinkowskiAnsatz.lean).
   * *Repaired statements*: `satisfiesBundleFieldEqs_minkowski_diag` and
     `satisfiesBundleFieldEqs_minkowski_spatial_diff` in [Minkowski.lean](Papers/arxiv_2308_13308/Minkowski.lean).

### Section 5: Anisotropic Conformal FLRW Cosmology

10. **FLRW horizontal conformal Ricci perturbations `\mathcal{L}_{00..33}`, `M_{00..33}`, and
    `R_{00..33}`** (Sec. 5, `apssamp.tex` lines 457–460, 464–471):
    * *Stated formula*: `paperFRWL00` contains `2\kappa a² r/(1 - \kappa r²)²` instead of `-3` on
      `\delta_{00} f` and `(2 - \kappa r²)` instead of `(2 - 3\kappa r²)` on `\delta_1 f`;
      `paperFRWL11`–`33` omit `-3 \delta_{ii} f` and carry altered lower-order coefficients
      (including the misprinted `- \cot\theta\,\delta_3 f` in line 468 for `-\cot\theta\,\delta_2 f`);
      `paperFRWM00`–`33` add a spurious `+2(\delta_i f)²` term and omit the overall factor of `-2`
      relative to `repairedRicciM` (`repairedRicciM ... i i = 0 ≠ 2 = paperFRWM11`–`33` on `f = x^i`);
      and `paperFRWR00`–`33` inherit the `\mathcal{L}_{ii}` and `M_{ii}` discrepancies.
    * *Counterexamples*: `sec5_eq457_465_L00_M00_counterexample` (`\kappa = 0` and `\kappa = 1`),
      `sec5_eq466_470_L11_L22_L33_counterexample`, and `sec5_eq458_471_R11_33_M11_33_counterexample`
      in [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean).
    * *Repaired statements*: `repairedRicciL_flrw_00`..`33`, `repairedRicciM_flrw_00`..`33`, and
      `horizRicci_flrw_00`..`33` in [FLRWConformalRicci.lean](Papers/arxiv_2308_13308/FLRWConformalRicci.lean).

11. **FLRW vertical Ricci components `S_{00..33}` and off-diagonal `S_{bc}`** (Sec. 5,
    `apssamp.tex` lines 477–483):
    * *Stated formula*: `paperFRWS00` prints a cubic `(\bar{\partial}_3 f)³` typo, all four
      diagonal components `paperFRWS00`–`33` omit `-(3/2) \bar{\partial}_{ii} f` and print `-4⁻¹`
      in place of `+2⁻¹` on the vertical gradient-squared terms, and `paperFRWSOffdiag` inherits
      the Section 2 dimensional mismatch.
    * *Counterexamples*: `sec5_eq477_478_S00_S11_counterexample`,
      `sec5_eq479_482_S22_S33_counterexample`, and `sec5_eq483_S_offdiag_counterexample` in
      [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean).
    * *Repaired statements*: `vertRicci_flrw_00`..`33` and `vertRicci_flrw_of_ne` in
      [FLRWConformalRicci.lean](Papers/arxiv_2308_13308/FLRWConformalRicci.lean).

12. **FLRW conformal scalar curvatures `R`, `S`, `\mathcal{R}`, and `\tilde{S}`** (Sec. 5,
    `apssamp.tex` lines 488–497):
    * *Stated formula*: `paperFRWR`, `paperFRWS`, and `paperFRWBundleR` inherit the Section 2
      and Section 5 preamble discrepancies, and `paperFRWSTilde` (line 497) flips the sign of
      `\Delta_V f` relative to line 283 (`paperVertScalarSTilde`).
    * *Counterexample*: `sec5_eq488_497_scalars_counterexample` in
      [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean).
    * *Repaired statements*: `horizScalarR_flrw_coord`, `vertScalarS_flrw_coord`, and
      `bundleScalarR_flrw_coord` in [FLRWConformalRicci.lean](Papers/arxiv_2308_13308/FLRWConformalRicci.lean).

13. **Isotropic vertical reduction `f(x, y⁰)`** (Sec. 5.1, `apssamp.tex` lines 544–546):
    * *Stated formula*: Line 544 asserts `S_{00} = 0` and an altered `S_{ij}` for `f(x, y⁰)`,
      leading to the isotropic vertical field equation (`apssamp.tex` line 546),
      `\rho - 5\phi = 3 e^f (p + \psi)`. In fact,
      `vertRicci_flrw_timeOnly_00 = -(3/2)\bar{\partial}_{00} f`, so both `S_{00} = 0` and that
      relation fail whenever `\bar{\partial}_{00} f ≠ 0`.
    * *Counterexample*: `sec5_line544_546_isotropic_counterexample` (jointly satisfying
      `SatisfiesBundleFieldEqs`) in [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean).
    * *Repaired statements*: `vertRicci_flrw_timeOnly_00`, `vertRicci_flrw_timeOnly_diag`, and
      `vertEq00_flrw_timeOnly_harmonic_true` in [FLRWConformalRicci.lean](Papers/arxiv_2308_13308/FLRWConformalRicci.lean)
      and [Cosmology.lean](Papers/arxiv_2308_13308/Cosmology.lean).

14. **Linear conformal model `f(x, y) = \beta t + \mu y⁰ + \nu y¹` and Friedmann-like equations**
    (Sec. 5.1, `apssamp.tex` lines 516–533, 564–590):
    * *Stated formula*: The printed Friedmann-like equations (`PaperPreHorizFriedmann`,
      `PaperHorizFriedmann`, `paperFRWRhoDE`, `paperFRWPDE` in
      [CosmologyPaperEqs.lean](Papers/arxiv_2308_13308/CosmologyPaperEqs.lean)) inherit the Section 2 and Section 5
      preamble Ricci/scalar discrepancies. In addition, line 579 states `X = -3\beta H` where
      substituting the linear ansatz into the definition of `X` (`apssamp.tex` line 521) yields
      `X = +3\beta H` (`paperFRW_X_linear`), whereas lines 588–590 follow from the misprinted
      `-3\beta H` (`paper_eq588_590_from_printedX`) in [CosmologyLinear.lean](Papers/arxiv_2308_13308/CosmologyLinear.lean).
    * *Counterexample*: `sec5_line579_590_linear_counterexample` in
      [FLRWErrata.lean](Papers/arxiv_2308_13308/FLRWErrata.lean).
    * *Repaired statements*: `horizFriedmann1_true`, `horizFriedmann2_true`,
      `horizFriedmannHubble1_true`, `horizFriedmannHubble2_true` in
      [Cosmology.lean](Papers/arxiv_2308_13308/Cosmology.lean), and `horizFriedmann_linear_true`, `rhoDE_true_linear`,
      `pDE_true_linear` in [CosmologyLinear.lean](Papers/arxiv_2308_13308/CosmologyLinear.lean).

### Appendix A: FLRW Cartan Nonlinear Connection

15. **Component `N¹₃`** (App. A, `apssamp.tex` line 682):
    * *Stated formula*: Prints `N¹₃ = -r(1 - \kappa r²) y² \sin²\theta\, y³` (`paperAppendixAN13`)
      with a spurious factor `y²`, whereas the Cartan nonlinear connection component is
      `\gamma¹_{33} y³ = -r(1 - \kappa r²) \sin²\theta\, y³`.
    * *Counterexamples*: `cartanNonlinearConn_flrw_13_ne_paperAppendixAN13`,
      `cartanNonlinearConn_flrw_13_counterexample` in [FLRWBase.lean](Papers/arxiv_2308_13308/FLRWBase.lean), and
      `appendixA_eq682_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2308_13308/ErrataCounterexamples.lean).
    * *Repaired statement*: `cartanNonlinearConn_flrw_13` in [FLRWBase.lean](Papers/arxiv_2308_13308/FLRWBase.lean).
