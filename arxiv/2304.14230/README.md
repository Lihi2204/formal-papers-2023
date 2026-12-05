# Divergence-free cut finite element methods for Stokes flow (`arXiv:2304.14230v1`)

Lean 4 formalization of *Divergence-free cut finite element methods for Stokes flow* by Thomas Frachon, Erik Nilsson, and Sara Zahedi (`arXiv:2304.14230v1`, published in *BIT Numerical Mathematics*, DOI `10.1007/s10543-024-01040-x`).

This package formalizes all continuous Stokes operators and 2D/3D de Rham complexes, the unfitted cut finite element meshes, spaces (`W_{k+1,h}`, `V_{k,h}`, `Q_{\hat{k},h}`, `Q_{\hat{k},h}^0`, `V_{k,h}^0`, `Q_{\tilde{k},h}^{\partial\Omega}`), ghost-penalty and macro-patch stabilization operators and coercivity estimates, Methods NC, C1, C2, and Appendix A standard baseline schemes, Theorem 1 (`thm_divfree`), the Section 5.1/5.1.1 Lagrange multiplier analysis, Remark 3 lowest-order variants, Section 7.1.2 Modifications 1 & 2, Section 7.2 pressure-robustness invariance, analytical verification of the 2D/3D Section 7 benchmarks, a vorticity integration-by-parts boundary sign repair with unit-disk counterexample, and an unconditional unfitted two-triangle CutFEM non-vacuity witness — all proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Divergence-free cut finite element methods for Stokes flow*
- **Author(s)**: Thomas Frachon, Erik Nilsson, Sara Zahedi
- **Copyright**: Copyright © 2023 Thomas Frachon, Erik Nilsson, Sara Zahedi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14230 (`arXiv:2304.14230v1`); DOI: https://doi.org/10.1007/s10543-024-01040-x; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Vorticity–velocity integration-by-parts boundary sign (Section 4.1, `arXiv:2304.14230v1`)**:
   In Section 2.2, the paper fixes the 2D curl conventions $\mathrm{curl}\,\mathbf{u} = \partial_2 u_1 - \partial_1 u_2$, $\mathrm{curl}\,\phi = (-\partial_2 \phi, \partial_1 \phi)^T$, and the boundary tangent $\mathbf{t} = \mathrm{rot}_{\pi/2}(\mathbf{n}) = (-n_2, n_1)^T$ obtained by counterclockwise $\pi/2$ rotation of the outward unit normal $\mathbf{n}$. Applying Gauss–Green to $\mathbf{F} = \phi\,\mathrm{rot}_{\pi/2}(\mathbf{u}) = (-\phi u_2, \phi u_1)^T$ yields
   $$\int_\Omega \left(\mu^{-1}\omega\phi - \mathbf{u}\cdot\mathrm{curl}\,\phi\right)\mathrm{d}x = -\int_{\partial\Omega} (\mathbf{g}\cdot\mathbf{t})\phi\,\mathrm{d}s,$$
   whereas the Section 4.1 vorticity-velocity integration-by-parts derivation (and downstream Method C1, Method C2, Remark 2 alternative-BC, and Appendix A standard weak formulations) display a `+` sign on the boundary integral.
   - `Papers.arxiv_2304_14230.vorticityIBP_repaired` and `Papers.arxiv_2304_14230.vorticityStokesIBP_repaired` establish the exact identity with the `-` boundary sign.
   - `Papers.arxiv_2304_14230.vorticityIBP_paper_witness_disproof` and `Papers.arxiv_2304_14230.not_vorticityIBP_paper_identity` exhibit an explicit unit-disk counterexample ($\Omega = \overline{B(0,1)}$, $\mathbf{u}(\mathbf{x}) = \mathbf{g}(\mathbf{x}) = (-x_2, x_1)^T$, $\mu = 1$, $\omega = -2$, $\phi = 1$) refuting the printed `+` identity under all standing hypotheses.
   - Both the literal printed formulations (`IsMethodC1Solution`, `IsMethodC2Solution`, `IsStandardMethodC1Solution`, etc.) and the sign-repaired formulations (`*_repaired`) are formalized and proved to satisfy all downstream divergence-free and Lagrange multiplier theorems.

2. **Numerical experiments (`NumericalExample.tex`)**:
   The empirical MATLAB convergence plots, condition number scalings, and solver tables (`Section 7` and `Appendix B`) are numerical experiments rather than formal theorems and are not reproduced as finite-precision runs; every analytical benchmark solution (Examples 1, 2, 3, and 3D), divergence-free property, Modification 1/2 identity, and pressure-robustness invariance principle is formally verified.

## Module Overview

| Module | Source Sections | Main Contents |
| :--- | :--- | :--- |
| `StokesOperators.lean` | `Introduction.tex`, `Mesh.tex` §2.2, `NumericalMethods.tex` §4, `NumericalExample.tex` §7.4 | Continuous 2D/3D differential operators, de Rham sequences (`eq:2Dcomplex`, `eq:3Dcomplex`), strong Stokes and vorticity-Stokes systems |
| `CutMesh.lean` | `Mesh.tex` §2.1, `NumericalMethods.tex` §6.1 | `MeshEdge2D`, `CutMesh2D`, boundary inner products, `IsAdmissibleCutBoundary`, `MacroElement2D`, `MacroElementPartition2D` |
| `DiscreteSpaces.lean` | `Mesh.tex` §2.3, `NumericalMethods.tex` §4.1.2, Remark 1 | `HDivFamily`, `BrokenPolySpace`, `VorticitySpace`, `VelocitySpace`, `ZeroMeanPressureSpace`, `ZeroFluxVelocitySpace`, `BoundaryLagrangeSpace`, `discreteDiv`, `discreteCurl`, `discreteDiv_discreteCurl` |
| `PolynomialVanishing.lean` | `NumericalMethods.tex` §5 | Iterated normal derivatives `D_{\mathbf{n}}^j` and bivariate polynomial vanishing / rigidity lemmas |
| `GhostPenalty.lean` | `NumericalMethods.tex` §§3–5 | Edge jumps and standard ghost-penalty forms `stabA`, `stabB`, `stabM`, `stabC`, `stabLagrange`, `stabP`, coercivity |
| `MacroPatchStab.lean` | `NumericalMethods.tex` §6.2 | Macro-patch inner product and `macroPatchStabA/B/C/M/P` (Section 6.2), coercivity |
| `EdgeAndNormalForms.lean` | `NumericalMethods.tex` §3 | Smoothness/integrability helpers, `edgeTangentialJump`, `edgeTangentialNormalGradAvg`, `formT` (Section 3), `vecNormalGrad` |
| `ViscousForms.lean` | `NumericalMethods.tex` §3, `NumericalExample.tex` §7.2 | `formA`, `calA`, split-penalty `formASplit`, `calASplit`, symmetry and coincidence |
| `DiscreteForms.lean` | `NumericalMethods.tex` §3 | `formB0`, `formB`, `calB`, `calB0`, `rhsF`, `rhsFSplit`, `calB0_const_right` |
| `VorticityAndMacroForms.lean` | `NumericalMethods.tex` §§4.1, 6.2 | `formM`, `formC`, `formACheck`, macro-patch discrete forms |
| `BoundaryIBPErratum.lean` | `NumericalMethods.tex` §4.1 | Repaired vorticity IBP (`vorticityIBP_repaired`) and unit-disk disproof (`not_vorticityIBP_paper_identity`) |
| `Methods.lean` | `NumericalMethods.tex` §§3–5, Remark 2 | `IsMethodNCSolution`, `IsMethodC1Solution`, `IsMethodC2Solution`, `*_repaired`, `thm_divfree` (Theorem 1) |
| `MacroAndStandardMethods.lean` | `NumericalMethods.tex` §6.2, `Main.tex` Appendix A | Macro-patch schemes, fitted normal-trace subspaces, Appendix A standard baseline schemes |
| `StandardLagrangeMultipliers.lean` | `NumericalMethods.tex` §5.1 | Standard pressure-mean Lagrange multiplier (Section 5.1), `\alpha` formula, `\mathrm{div}\,\mathbf{u}_h = -\alpha` |
| `MixedLagrangeMethods.lean` | `NumericalMethods.tex` §5.1.1 | Mixed Lagrange multiplier implementations (Section 5.1.1) and existence equivalences |
| `LagrangeModifications.lean` | `NumericalExample.tex` §7.1.2 | Modifications 1 and 2 (Section 7.1.2) and divergence error characterizations |
| `LowestOrderAndRobustness.lean` | `NumericalMethods.tex` Remark 3, `NumericalExample.tex` §§7.2, 7.4 | Lowest-order variants, continuous/discrete pressure-robustness invariance (Section 7.2), 3D alternative BCs |
| `Benchmarks.lean` | `NumericalExample.tex` §§7.1–7.4 | Analytical verification of 2D Examples 1–3 and Example 3D |
| `ConcreteCutMeshWitness.lean` | `Mesh.tex`, `NumericalMethods.tex` §§2–5, 6.1 | Concrete unfitted two-triangle `CutMesh2D`, `MacroElementPartition2D`, `IsAdmissibleCutBoundary`, nonzero divergence-free velocity in `\mathbf{V}_{k,h}^0`, unconditional `joint_nonvacuity_unfitted_cutfem` |
