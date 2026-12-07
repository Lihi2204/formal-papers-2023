# Formalization of `arXiv:2308.09394v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Eigenvalue-Free Implementation of the Log-Conformation Formulation* (`arXiv:2308.09394v2`).

## Source & Attribution

- **Title**: *An Eigenvalue-Free Implementation of the Log-Conformation Formulation*
- **Author(s)**: Florian Becker, Katharina Rauthmann, Lutz Pauli, Philipp Knechtges
- **Copyright**: Copyright © 2023 Florian Becker, Katharina Rauthmann, Lutz Pauli, Philipp Knechtges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.09394 (`arXiv:2308.09394v2`); DOI: https://doi.org/10.1016/j.jnnfm.2023.105133; Journal of Non-Newtonian Fluid Mechanics 322 (2023) 105133
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, operator identities, exact-arithmetic error bounds, PDE equivalence and consistency proofs, and counterexample/repair results in `Papers/arxiv_2308_09394/` compile with zero `sorry`s and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero imported megatheorems.

Scope boundaries and formalization notes:

- **Exact real/complex arithmetic**: All matrix and scalar identities, including Algorithm 2 well-posedness (`algHx_intermediate_posDef`, `algHx_intermediate_posDef_of_inv_64`), Frobenius-norm truncation/doubling error bounds (`algHx_frobNorm_sub_cfc_le`, `algHx_scaleSteps_four_error`, `scalar_algHx_scaleSteps_four_error`), and end-to-end Algorithm 1 + Algorithm 2 bounds at `X4 = (1/4) • matX3 Ψ` (`algFopAdWith_algHx_scaleSteps_error`), are proved over exact real and complex arithmetic (`ℝ` and `ℂ`). Finite-precision IEEE-754 rounding errors and numerical conditioning sensitivity (remarked in `main.tex:587`) are not modeled.
- **Discretized benchmarks and empirical tables**: Section 4.1–4.2 mathematical equations (continuous Navier–Stokes + log-conformation + Kramers PDE system, Backward-Euler Picard fixed-point consistency with positivity and classical regularity guards, and operator-level SIMPLEC decoupling) and Section 5 algebraic/integral quantities (`dragCoefficient`, `cauchyStress`, `weissenbergNumber`, `dragCorrection`, first-order Richardson extrapolation) are formalized. Finite-volume mesh setups, RheoTool/OpenFOAM C++ implementation details, and benchmark plots/tables (`Tab. 1`–`Tab. 5`, `Fig. 2`–`Fig. 6`) are empirical computational experiments and carry no mathematical theorem statements.
- **Statement discrepancy (`main.tex:216`)**: A minor velocity-gradient index-ordering discrepancy between `main.tex:216` (`[\nabla u]_{ij} = \partial_i u_j`) and Eq. `(2)` / Appendix A (`main.tex:212`, `1045–1059`) is documented in [Formalization Notes](#formalization-notes), explicitly refuted under the literal transpose convention (`Papers.arxiv_2308_09394.poiseuille_transpose_grad_fails_upperConvected`), and resolved using the canonical velocity Jacobian `Matrix.deformationMatrix` (`[Du]_{ij} = \partial_j u_i`, `Papers.arxiv_2308_09394.poiseuille_jacobian_solves_upperConvected`) throughout all downstream PDE and equivalence theorems.

## Module Architecture

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2308_09394` | Top-level umbrella re-exporting all paper modules | Re-exports all eight submodules |
| [`ScalarFunctions.lean`](Papers/arxiv_2308_09394/ScalarFunctions.lean) | Hyperbolic symbols `f`, `g`, `h` on `ℝ`/`ℂ` (`complexG`, pole/branch-cut safe `scalarG`), Bernoulli Taylor series, pole/radius obstructions, Horner polynomial & bounds, `tanh` doubling, `expDivDiff` | `scalarF`, `complexF`, `complexF_of_ne_zero`, `scalarG`, `complexG`, `hasSum_complexG`, `scalarH`, `hornerH4`, `taylorH4Poly`, `abs_scalarH_sub_hornerH4_le_of_abs_le_three_div_512`, `abs_scalarH_sub_hornerH4_le_of_abs_le_inv_64`, `abs_scalarH_sub_hornerH4_le_of_abs_le_inv_256`, `scalarH_double`, `expDivDiff`, `scalarF_expDivDiff_identity` |
| [`PoiseuilleAndSIMPLEC.lean`](Papers/arxiv_2308_09394/PoiseuilleAndSIMPLEC.lean) | Oldroyd-B & Giesekus models, canonical kinematics (`EuclideanSpace ℝ (Fin d)`), guarded `dragCoefficient` / `dragCorrection`, `main.tex:216` discrepancy disproof & repair, SIMPLEC algebraic decoupling, Richardson extrapolation, Appendix A Poiseuille log-conformation | `oldroydBP`, `giesekusP`, `tendsto_giesekusP_zero`, `kramersStress`, `dragCoefficient`, `dragCorrection_dragCoefficient`, `abs_dragCoefficient_le`, `poiseuille_transpose_grad_fails_upperConvected`, `poiseuille_jacobian_solves_upperConvected`, `simplec_pressure_correction`, `simplec_velocity_correction`, `richardson_extrapolation_order_one_bound`, `poiseuilleLogConf`, `exp_poiseuilleLogConf`, `poiseuilleConf_posDef` |
| [`AdjointCalculus.lean`](Papers/arxiv_2308_09394/AdjointCalculus.lean) | Adjoint commutator `adOp`, $4\times 4$ matrix `adMat2`, `MazurTangent` symmetric/skew split, scaled Frobenius product, functional calculus, spectral projections, Stone--Weierstrass & Bernoulli series | `adOp`, `adMat2`, `reshapeMat2_adOp`, `isCompl_symmSubmodule_skewSymmSubmodule`, `scaledFrobInner`, `adOp_sq_scaledFrobInner_selfAdjoint`, `fOpAd`, `gOpAd2`, `hOpAd2`, `fOpAd_eq_gOpAd2`, `fOpAd_eq_add_quarter_ad_hOpAd2_ad`, `projOp`, `cfcAdOp_eq_limit_polynomial`, `hasSum_fOpAd` |
| [`DunfordCauchy.lean`](Papers/arxiv_2308_09394/DunfordCauchy.lean) | Rectangular contour integration and Cauchy integral formula for Banach-space-valued holomorphic functions `ℂ → E` | `rectBoundaryIntegral`, `RectBoundaryIntegrable`, `rectBoundaryIntegral_sub_inv`, `rectBoundaryIntegral_sub_inv_smul`, `rectBoundaryIntegral_sub_inv_smul_eq` |
| [`FormulationEquivalence.lean`](Papers/arxiv_2308_09394/FormulationEquivalence.lean) | Polymeric free energy, Eq. `(2)` $\iff$ Eq. `(3)` on `EuclideanSpace ℝ (Fin d)`, Hulsen equivalence, Fattal--Kupferman equivalence, Dunford/Cauchy horizontal rectangular contour integral (arbitrary spectrum), pole blow-ups & joint witnesses | `freeEnergyC`, `freeEnergyPsi`, `freeEnergyC_exp_eq_freeEnergyPsi`, `freeEnergyPsi_nonneg`, `freeEnergyPsi_eq_zero_iff`, `conf_iff_logconf_spacetime`, `conf_iff_logconf_oldroydB`, `conf_iff_logconf_giesekus`, `eqn_sameashulsen`, `eqn_fattal_kupferman`, `dunfordCauchy_eq_fOpAd`, `dunfordCauchy_eq_fOpAd_box`, `dunfordCauchy_large_spectrum_witness`, `tendsto_norm_complexF_two_pi_mul_I`, `tendsto_abs_scalarG_neg_pi_sq`, `formulationEquivalence_joint_nonvacuity` |
| [`Algorithm3D.lean`](Papers/arxiv_2308_09394/Algorithm3D.lean) | Rank-3 dimension reduction, orthonormal skew basis `{E₁, E₂, E₃}` and symmetric 6-packing via `MazurTangent`, explicit `v`, `X`, `Y`, functional-calculus intertwining, Algorithm 1 exactness, 2D block specialization | `skewE`, `skewEquiv3`, `packSymm3`, `unpackSymm3`, `symmEquiv6`, `rank_adOpSymmRestricted_le_three`, `rank_fOpAdSubOneSymm_le_three`, `vecV3`, `matX3`, `matX3_posSemidef`, `matY63`, `hOpAd2_skewEquiv3`, `algFopAdExact_eq_packSymm3_fOpAd`, `fOpAd_twoDim_exp`, `fOpAd_eq_self_iff_adOp_eq_zero`, `algorithm3d_joint_nonvacuity` |
| [`ScalingSquaring.lean`](Papers/arxiv_2308_09394/ScalingSquaring.lean) | Matrix `exp` scaling & squaring, Algorithm 2 exactness, SPD well-posedness, `j₀ = 4` `Int.tdiv` `10⁻¹⁶` scalar & matrix error bounds, Appendix A Kramers link, Algorithm 2 non-vacuity witness | `exp_eq_exp_div_two_pow_pow`, `hornerH4Mat`, `algHxLoop_exact`, `algHx_intermediate_posDef_of_inv_64`, `algHx_scaleSteps_four_error`, `scalar_algHx_scaleSteps_four_error`, `algHxScaleSteps_frobNorm_lt`, `algFopAdWith_algHx_scaleSteps_error`, `kramersStress_poiseuilleLogConf`, `algHx_joint_nonvacuity` |
| [`ViscoelasticPDE.lean`](Papers/arxiv_2308_09394/ViscoelasticPDE.lean) | Regularity- and positivity-guarded Navier--Stokes + log-conformation + Kramers PDEs, Backward-Euler / Picard steady consistency over `EuclideanSpace ℝ (Fin d)` via `TauCeti.PDE`, `Elasticity`, `Matrix.deformationMatrix`, and `gradient`, SIMPLEC & PDE witnesses | `SteadyViscoelasticPDE`, `BackwardEulerPicardStep`, `steady_picard_backwardEuler_consistency`, `simplec_joint_nonvacuity`, `steadyViscoelasticPDE_joint_nonvacuity` |

## Verification

Build, lint, module-system, and axiom audits pass cleanly on `Papers.arxiv_2308_09394`:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2308_09394
```

## Formalization Notes

This document records statement discrepancies identified while formalizing Florian Becker, Katharina Rauthmann, Lutz Pauli, and Philipp Knechtges, *An Eigenvalue-Free Implementation of the Log-Conformation Formulation* (`main.tex`, `arXiv:2308.09394v2`), together with the machine-checked counterexamples and verified repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Velocity-Gradient Index Convention in Eq. `(2)` (`main.tex:216` vs `main.tex:212, 1045–1059`)

#### Source statement discrepancy

In Section 2 (`main.tex:209–216`), Eq. `(2)` states the constitutive equation for the conformation tensor $\mathbf{C}$ as

$$\partial_t \mathbf{C} + (\mathbf{u} \cdot \nabla)\mathbf{C} - \nabla\mathbf{u}\,\mathbf{C} - \mathbf{C}\,\nabla\mathbf{u}^T = -P(\mathbf{C}),$$

and `main.tex:216` specifies the index convention $[\nabla\mathbf{u}]_{ij} = \partial_i u_j$ while referring to $\nabla\mathbf{u}$ as "the Jacobian of the velocity field $\mathbf{u}$, such that the left-hand side of the equation corresponds to the upper-convected derivative of the conformation tensor."

With $[\nabla\mathbf{u}]_{ij} = \partial_i u_j$ (the transpose of the standard Jacobian $[D\mathbf{u}]_{ij} = \partial_j u_i$), the upper-convected derivative requires $-\nabla\mathbf{u}^T\mathbf{C} - \mathbf{C}\nabla\mathbf{u}$ rather than $-\nabla\mathbf{u}\,\mathbf{C} - \mathbf{C}\,\nabla\mathbf{u}^T$. Indeed, for the steady planar Poiseuille shear flow in Appendix A (`main.tex:1045–1059`), where $\mathbf{u}(x, y) = (u_x(y), 0)$, $l = \lambda \partial_y u_x$, and $\mathbf{C} = \begin{pmatrix} 1 + 2l^2 & l \\ l & 1 \end{pmatrix}$:

- Under the literal transpose convention $[\nabla\mathbf{u}]_{ij} = \partial_i u_j$, one has $\nabla\mathbf{u} = \begin{pmatrix} 0 & 0 \\ \partial_y u_x & 0 \end{pmatrix}$, so the $(1, 1)$-entry of $\nabla\mathbf{u}\,\mathbf{C} + \mathbf{C}\,\nabla\mathbf{u}^T$ is $0$, whereas the $(1, 1)$-entry of the Oldroyd-B relaxation term $P(\mathbf{C}) = \frac{1}{\lambda}(\mathbf{C} - \mathbf{1})$ is $2\lambda(\partial_y u_x)^2 \ne 0$ whenever $\lambda \ne 0$, $\bar{u} \ne 0$, $R \ne 0$, and $y \ne 2R$.
- Under the standard Jacobian convention $[D\mathbf{u}]_{ij} = \partial_j u_i$, one has $D\mathbf{u} = \begin{pmatrix} 0 & \partial_y u_x \\ 0 & 0 \end{pmatrix}$, and Eq. `(2)` (`main.tex:212`), the log-conformation equation Eq. `(3)` (`main.tex:222–228`), and Appendix A (`main.tex:1045–1059`) hold identically.

#### Machine-checked disproof and repair

In [`PoiseuilleAndSIMPLEC.lean`](Papers/arxiv_2308_09394/PoiseuilleAndSIMPLEC.lean):

- `Papers.arxiv_2308_09394.poiseuilleConf_convectiveDeriv_zero`: proves that the convective derivative $(\mathbf{u} \cdot \nabla)\mathbf{C}$ vanishes identically along the steady Appendix A Poiseuille flow.
- `Papers.arxiv_2308_09394.poiseuille_transpose_grad_fails_upperConvected` and concrete witness `Papers.arxiv_2308_09394.poiseuille_transpose_grad_fails_upperConvected_witness`: prove under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the literal transpose convention `(Matrix.deformationMatrix (poiseuilleVel ubar R) xy)ᵀ` from `main.tex:216` fails Eq. `(2)` on the Appendix A Poiseuille conformation tensor for all $\lambda \ne 0$, $\bar{u} \ne 0$, $R \ne 0$, and $y \ne 2R$.
- `Papers.arxiv_2308_09394.poiseuille_jacobian_solves_upperConvected`: proves that under the repaired canonical velocity Jacobian `Matrix.deformationMatrix` ($[D\mathbf{u}]_{ij} = \partial_j u_i$), the Appendix A Poiseuille conformation tensor satisfies Eq. `(2)` identically.

All downstream equivalence and PDE theorems in [`FormulationEquivalence.lean`](Papers/arxiv_2308_09394/FormulationEquivalence.lean) and [`ViscoelasticPDE.lean`](Papers/arxiv_2308_09394/ViscoelasticPDE.lean) use `Matrix.deformationMatrix` consistently.

### 2. Prior Literature Erratum Already Addressed in Appendix A (`main.tex:1074–1075`)

As noted by the authors at `main.tex:1074–1075`, Appendix A corrects an earlier typographical omission of factors of $l$ in the off-diagonal and $(2,2)$ entries of $\mathbf{\Psi}$ printed in Knechtges et al. (2014). The repaired Appendix A formula (`main.tex:1064–1066`) is formalized directly as `Papers.arxiv_2308_09394.poiseuilleLogConf`, and `Papers.arxiv_2308_09394.exp_poiseuilleLogConf` verifies $\exp(\mathbf{\Psi}(l)) = \mathbf{C}(l)$ for all $l \in \mathbb{R}$.
