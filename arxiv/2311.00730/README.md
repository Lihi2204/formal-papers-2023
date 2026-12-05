# What is the physical origin of the gradient flow structure of variational fracture models?

Lean 4 formalization of Masato Kimura, Takeshi Takaishi, and Yoshimi Tanaka, *"What is the physical origin of the gradient flow structure of variational fracture models?"* (`arXiv:2311.00730`, compiled TeX source `V-dep-Gc-v7.tex`).

## Formalization Notes

Source: Masato Kimura, Takeshi Takaishi, Yoshimi Tanaka, *"What is the physical origin of the gradient flow structure of variational fracture models?"*, `arXiv:2311.00730` (`V-dep-Gc-v7.tex`).

### 1. Coercivity Hypothesis Needed for the Inverse Mobility Formulation (`\eqref{HGcV}`, Theorem `\ref{P1}`, Remark `\ref{wp}`)

- **Location in compiled TeX**: `V-dep-Gc-v7.tex`, Section 3.2, Condition `\eqref{HGcV}` (lines 495–501), Theorem `\ref{P1}` (lines 516–535, equation `\eqref{V=beta}`), and Remark `\ref{wp}` (lines 556–574, ODE `\eqref{G2I2}`).
- **Note**: Condition `\eqref{HGcV}` states only that $G_c^*(V) = G_c + \alpha^*(V)$ for $V \in [0, \infty)$ with $G_c > 0$, where $\alpha^*$ is continuous and strictly increasing on $[0, \infty)$ with $\alpha^*(0) = 0$. Under `\eqref{HGcV}` alone, the complementarity system `\eqref{G2}` is unconditionally equivalent to $\alpha^*(V) = (G - G_c)_+$ (`\eqref{aV}`). However, passing from `\eqref{aV}` to $V = \beta^*(G - G_c)$ (`\eqref{V=beta}`) and the initial value problem `\eqref{G2I2}` in Remark `\ref{wp}` evaluates $(\alpha^*)^{-1}(s)$ for arbitrary $s \ge 0$, which requires $(G - G_c)_+ \in \alpha^*([0, \infty))$ pointwise (or globally $\lim_{V \to \infty} \alpha^*(V) = +\infty$, so that $\alpha^*([0, \infty)) = [0, \infty)$).
- **Compiling counterexample (`Papers/arxiv_2311_00730/VelocityLaw.lean`)**:
  - `boundedVelocityDissipation` defines $\alpha^*(V) := V / (1 + V)$, which satisfies all hypotheses of Condition `\eqref{HGcV}` with $G_c = 1$ (`isVelocityDissipation_boundedVelocityDissipation`) and is smooth with strictly positive derivative on $[0, \infty)$ (`contDiffOn_boundedVelocityDissipation`, `derivWithin_boundedVelocityDissipation_pos`), yet $\alpha^*([0, \infty)) = [0, 1)$.
  - At $G = 2$ and $G_c = 1$, `not_exists_isVelocityGriffithState_boundedVelocityDissipation` proves that `\eqref{G2}` admits no solution $V \ge 0$, and `not_exists_nonneg_response_equiv_boundedVelocityDissipation` proves that no nonnegative response function $\beta : \mathbb{R} \to \mathbb{R}$ makes `\eqref{G2}` equivalent to $V = \beta(G - G_c)$.
- **Formalized repairs (`Papers/arxiv_2311_00730/VelocityLaw.lean`)**:
  - `isVelocityGriffithState_iff_eq_posPart` formalizes the unconditional equivalence between `\eqref{G2}` and `\eqref{aV}` under `\eqref{HGcV}` alone.
  - `isVelocityGriffithState_iff_eq_inverseMobility_of_mem_image` proves the equivalence between `\eqref{G2}` and $V = \beta^*(G - G_c)$ (`\eqref{V=beta}`) under the pointwise range condition $(G - G_c)_+ \in \alpha^*([0, \infty))$.
  - `isVelocityGriffithState_iff_eq_inverseMobility` proves the global equivalence between `\eqref{G2}` and $V = \beta^*(G - G_c)$ under `\eqref{HGcV}` together with coercivity $\lim_{V \to \infty} \alpha^*(V) = +\infty$.

## Source & Attribution

- **Title**: *What is the physical origin of the gradient flow structure of variational fracture models?*
- **Author(s)**: Masato Kimura, Takeshi Takaishi, Yoshimi Tanaka
- **Copyright**: Copyright © 2023 Masato Kimura, Takeshi Takaishi, Yoshimi Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00730 (`arXiv:2311.00730`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All definitions, lemmas, propositions, remarks, and theorems from Sections 2–5 and Appendices A–B of `V-dep-Gc-v7.tex` are formalized on canonical `EuclideanSpace ℝ (Fin d)`, normalized Euclidean Hausdorff measure (`μHE[d - 1]`), and fourth-order elasticity tensor (`Elasticity.FourthOrderTensor`) carriers. Consistent with the paper's formulation (*"Under suitable assumptions"* in Section 2.1 and *"sufficiently smooth solution"* in Section 4.1), PDE weak/classical solution existence, regularity, dominated differentiation under the integral sign, and Green's integration-by-parts identities are formulated as explicit hypotheses rather than derived from elliptic/parabolic PDE regularity theory; non-vacuity and joint satisfiability are verified on concrete planar slit-crack and infinite-strip benchmarks.
- **Statement discrepancy (`## Formalization Notes`)**: In Section 3.2 (`Condition (3.1)` / `\eqref{HGcV}`), passing from `\alpha^*(V) = (G - G_c)_+` (`\eqref{aV}`) to `V = \beta^*(G - G_c)` (`\eqref{V=beta}`) and the crack-tip ODE (`\eqref{G2I2}`) requires `(G - G_c)_+ \in \alpha^*([0, \infty))` pointwise, or globally `\lim_{V \to \infty} \alpha^*(V) = +\infty`. Both the adjusted formulations and a compiling counterexample (`\alpha^*(V) = V / (1 + V)`) are formalized in `VelocityLaw.lean` and documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_00730.lean` | Root export module | Re-exports all five formalization modules |
| `Papers/arxiv_2311_00730/CrackEvolution.lean` | Appendix A, Section 2.1, Appendix B | `posPart`, `eq_posPart_iff`, `eq_posPart_sub_iff`, `admissibleCracks`, `connectedAdmissibleCracks`, `crackMeasure`, `IsCrackEvolution`, `IsContinuousCrackEvolution`, `IsCrackPath`, `IsCrackPathOn`, `existsUnique_isCrackPathOn_of_isContinuousCrackEvolution`, `planarRect`, `planarSlit`, `planarArrestPropagationEvolution` |
| `Papers/arxiv_2311_00730/VelocityLaw.lean` | Section 3.1, Section 3.2 | `IsVelocityDissipation`, `velocityFractureEnergy`, `inverseMobility`, `IsVelocityGriffithState`, `isVelocityGriffithState_iff_eq_posPart`, `isVelocityGriffithState_iff_eq_inverseMobility`, `boundedVelocityDissipation`, `not_exists_isVelocityGriffithState_boundedVelocityDissipation`, `IsVelocityGriffithODESol`, `locallyLipschitz_inverseMobility`, `exists_local_unique_isVelocityGriffithODESol`, `linearVelocityDissipation`, `tentReleaseRate` |
| `Papers/arxiv_2311_00730/VariationalFracture.lean` | Section 2, Section 3.2 | `linearStrain`, `linearStress`, `strainEnergyDensity`, `elasticEnergy`, `minElasticEnergy`, `minElasticEnergy_eq_of_weak_equilibrium`, `minElasticEnergy_le_of_subset`, `energyInjectionRate`, `hasDerivAt_minElasticEnergy_of_eq_energyInjectionRate`, `energyProfile`, `energyReleaseRate`, `totalEnergy`, `IsClassicalGriffithSol`, `hasDerivWithinAt_totalEnergy_of_isClassicalGriffithSol`, `hasDerivWithinAt_totalEnergy_of_isVelocityGriffithODESol`, `benchmark_planarSlit_variational_dissipation` |
| `Papers/arxiv_2311_00730/PhaseFieldFracture.lean` | Section 4.1, Section 4.3, Section 5 (`\eqref{F-PFM2}`) | `scalarGrad`, `scalarLaplacian`, `pfmStrain`, `pfmStress`, `regElasticEnergy`, `regSurfaceEnergy`, `minRegElasticEnergy`, `regTotalEnergy`, `regEnergyInjectionRate`, `hasDerivAt_regTotalEnergy_fpfm`, `hasDerivAt_regTotalEnergy_nonlinear_fpfm`, `regKineticEnergy`, `hasDerivAt_regDynamicEnergy_fpfm`, `hasDerivAt_regEnergy_friction_fpfm` |
| `Papers/arxiv_2311_00730/TravelingWaveFracture.lean` | Section 4.2 | `stripDomain`, `stripBoundaryTop`, `stripBoundaryBottom`, `partial1`, `partial2`, `travelingWaveProfile`, `travelingWaveProfile_shift_invariance`, `travelingWave_strip_bvp_iff_stationary`, `waveCrackLengthIncrement`, `waveElasticEnergyIncrement`, `hasDerivAt_waveCrackLengthIncrement`, `hasDerivAt_waveElasticEnergyIncrement`, `hasDerivAt_waveTotalEnergyIncrement`, `effectiveFractureEnergy`, `effectiveFractureEnergy_eq`, `stripBenchmark_kinetic_factor_pos`, `stripBenchmark_moving_frame_joint` |
