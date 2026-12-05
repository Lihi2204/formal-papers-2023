# Formalization of arXiv:2306.06287v1 (`Generalized optimal transport and mean field control problems for reaction-diffusion systems with high-order finite element computation`)

## Source & Attribution

- **Title**: *Generalized optimal transport and mean field control problems for reaction-diffusion systems with high-order finite element computation*
- **Author(s)**: Guosheng Fu, Stanley Osher, Will Pazner, Wuchen Li
- **Copyright**: Copyright © 2023 Guosheng Fu, Stanley Osher, Will Pazner, Wuchen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06287 (`arXiv:2306.06287v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

This directory formalizes Sections 2–4 and the Appendix of `arXiv:2306.06287v1` (the compiled LaTeX document `ams.tex`, lines `1–2796`; trailing uncompiled draft notes after `\end{document}` at lines `2797–4242` are excluded). All definitions, variational reformulations, KKT equivalences, space-time finite-element discretizations, quadrature-positivity/singularity characterizations, augmented Lagrangian (ALG2) splitting algorithms, benchmark specifications (`ex1`–`ex6`), and decoupling theorems are proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero conjectured axioms and zero external axiomatized pillars.

Five minor compiled display discrepancies in `arXiv:2306.06287v1` (at `ams.tex:771`, `1419`, `1759`, `1828`, and `1893`) are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes); every downstream variational equivalence and algorithmic fixed-point theorem is proved against the repaired formulation. Section 4 simulation plots and solver timing graphics (`figs/*.png`) are empirical visualizations rather than theorem statements; the formalization verifies the exact mathematical specifications, regularity/convexity/mass-conservation properties, `β = 0` decoupling, cyclic reaction graph (`cycleGraph 12`), and zero-reaction splitting across Examples 1–6 (parameterizing Example 4 by the background image densities `img2`, `img3`).

## Canonical Carrier Reuse and Reusable Library Additions

Wherever upstream libraries already provide the mathematical machinery, declarations are built directly on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Graphs, networks, and incidence matrices**: `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`), `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (`SimpleGraph.cycleGraph 12`), and `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF` (`ElectricalNetwork.directedIncidenceMatrix`).
- **Convex analysis, Sobolevs, and Gauss–Green domains**: `TauCeti.Analysis.Convex.EffectiveDomain`, `TauCeti.Analysis.Convex.FenchelMoreau`, `TauCeti.Data.EReal.Operations`, `TauCeti.Analysis.Sobolev.W1p.Basic` (`TauCeti.W1p`), `Mathlib.Analysis.InnerProductSpace.LaxMilgram`, `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen`, `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces`, and `PaperLib.Analysis.CliffordAnalysis.BallGaussGreen`.
- **Three new paper-independent `PaperLib` leaf modules**:
  1. `PaperLib/Analysis/Convex/MobilityPerspective.lean`: jointly convex vector and scalar perspective functionals `(ρ, v) ↦ ‖v‖² / V(ρ)` on `[0, ∞) × E` for concave nonnegative mobilities `V`, plus concavity of arithmetic/geometric/harmonic/logarithmic means.
  2. `PaperLib/NumericalAnalysis/Quadrature/TensorGaussLegendre.lean`: tensor-product Legendre orthogonal polynomials, Gauss–Legendre nodes/weights on `[a, b]` (`glNode`, `glWeight`), exactness up to degree `2q - 1`, and composite multi-interval quadrature (`compositeGLQuad1D`).
  3. `PaperLib/Optimization/AugmentedLagrangian/PrimalDualSplitting.lean`: Hilbert-space primal-dual saddle points, Fenchel–Rockafellar dual split and augmented Lagrangians (`primalSaddle_tfae`), standard/modified ALG2 steps, and sequential 2-block Gauss–Seidel fixed-point equivalences.

## Module Map (`Papers.arxiv_2306_06287`)

Root export module: [`Papers/arxiv_2306_06287.lean`](Papers/arxiv_2306_06287/).

| Module | Section | Summary of Formalized Content |
| :--- | :--- | :--- |
| `GradientFlows.lean` | §2.1 | Scalar and multi-species reaction-diffusion gradient flows, L² variational derivatives, mass conservation (`isMassConservingMatrix`), Fisher information, and energy dissipation (`scalar_energy_dissipation_eq_neg_fisher`, `system_energy_dissipation_eq_neg_fisher`). |
| `Distances.lean` | §2.1 | Generalized optimal transport distances `scalarDistSq`, `scalarDistMomentumSq`, `scalarDistSq_eq_momentum`, `systemDistSq`, Table 1–2 energy balances and means, and unit-ball witness `exists_ball_gradientFlow_and_distance_witness`. |
| `ScalarMFC.lean` | §2.2, App. | Scalar velocity/momentum MFC problems (`smfc`), Fisher-regularized reformulation `smfc2_action_identity`, `smfc2_equiv`, and potential/terminal absorption `smfc2_FG_shift`. |
| `ScalarKKTPrep.lean`, `ScalarKKT.lean` | §2.2, App. | Scalar KKT Lagrangian, directional Gâteaux optimality equivalence `smfcKKT_iff` with `(SBPI)`, kinetic subgradient inequalities, and convex global optimality `smfcKKT_minimizer`. |
| `ScalarKKTModels.lean` | §2.2, Table 1 | Table 1 potential/terminal convexity (`concaveOn_table1*`, `convexOn_table1*`), Remark 2.4 mean-field planning penalty convergence & `urOMT` comparisons, and unit-ball witness `exists_ball_scalarMFC_witness`. |
| `SystemMFC.lean` | §2.3, App. | Multi-species MFC (`vmfc`), `vmfc2_action_identity`, `vmfc2_equiv`, repaired `vmfc2_FG_shift`, unit-ball counterexample `exists_counterexample_vmfc2_FG_literal_omitted_gamma` (`ams.tex:771`), `pairwiseReactionMatrix`/`pairwiseReactionGraph`, Table 2 models, and `exists_ball_systemMFC_witness`. |
| `SystemKKTPrep.lean`, `SystemKKT.lean` | §2.3, App. | Multi-species KKT optimality `vmfcKKT_iff` with `(SBPI)`, `vmfcKKT_minimizer`, `isSystemMFCSBPI_fin_one_iff`, and unit-ball witness `exists_ball_systemKKT_witness`. |
| `MeshQuadrature.lean` | §3.1 | Uniform space-time Cartesian box meshes (`openBox`, `spaceTimeBox`, `spaceTimeCellBox`) and composite tensor Gauss–Legendre quadratures (`spatialGLQuad`, `spaceTimeGLQuad`). |
| `FEMSpaces.lean`, `NodalBasis.lean` | §3.1 | Space-time continuous/normal-zero finite-element spaces `V_h^k` (`SpaceTimeFEMFun`), `[V_h^k]_0^d` (`SpaceTimeNormalZeroFEMFun`), piecewise-polynomial DG spaces `W_h^{k-1}`, `M_h^{k-1}`, and nodal Gauss–Legendre Lagrange bases. |
| `Checkerboard1D.lean`, `FEMEmbedding.lean`, `FEMPositivity.lean` | §3.1 | 1D checkerboard Legendre modes, `W^{1,2}`/`L²` finite-element embeddings, `k`-point Gauss–Legendre singularity counterexamples (`exists_nonzero_stepA1Bilin_eq_zero_of_k_pts`, `exists_nonzero_stepA2Bilin_eq_zero_of_k_pts`), and `(k + 1)`-point SPD (`stepA1Bilin_posDef_of_k_add_one_pts`, `stepA2Bilin_posDef_of_k_add_one_pts`). |
| `NodalDuality.lean`, `EllipticStepA.lean` | §3.1 | Quadrature-weighted Hilbert spaces `WeightedPiL2`, pointwise Fenchel/Moreau decoupling, finite-element evaluation cores, and Gauss–Seidel Step A Lax–Milgram solvability (`alg2GaussSeidelStepA`). |
| `ScalarScheme.lean`, `ScalarALG2.lean` | §3.1, §3.1.1 | Scalar discrete saddle-point schemes `(SD-scalarh1)`–`(SD-scalarh3)` (`scalarSaddle_tfae`), `(SD-scalarh2)` dual collapse counterexamples (`scalarDualSaddleLagLiteral_counterexample`), Algorithm 1 (`scalarAlg1Step`), strong convexity of Step B1, and non-vacuity witness `scalarAlg1_nonvacuity_witness`. |
| `SystemPointSpace.lean`, `SystemScheme.lean` | §3.2 | Multi-species discrete spaces, `(SY-scalarh1)` & `(SY-scalarh3)` duality (`systemSaddle_tfae`), `spaceTimeGLQuad_spaceOnly_eq_mul_T`, `systemAugSaddleLagLiteral_eq_of_T_eq_one`, and `T = 2` counterexample `exists_counterexample_systemAugSaddleLagLiteral` (`ams.tex:1759`). |
| `SystemALG2StepA.lean`, `SystemALG2.lean`, `SystemALG2Errata.lean` | §3.2 | Coupled/sequential Step A solvers (`IsSystemCoupledStepA`, `IsSystemCompPhiStep`, `IsSystemCompSigmaStep`), Step B–C Moreau–proximal reduction, Algorithm 2 fixed-point equivalence `systemAlg2FullStep_eq_self_iff_isPrimalSaddle`, non-vacuity `systemAlg2_nonvacuity_witness`, and §3.2 counterexamples `exists_counterexample_eqn_sigma1_literal_sum` (`ams.tex:1828`) and `exists_counterexample_ustarX4_literal_overbar` (`ams.tex:1893`). |
| `Examples.lean` | §4 | Planning `β = 0` decoupling (`SD-scalarh3X`), Examples `ex1`–`ex6` (Gaussian/cosine/image-transfer models, 12-species cyclic zodiac network `zodiacGraph_eq_cycleGraph`), and `V_{2,p} = 0` decoupling into `M` scalar OT problems (`systemPlanningPhi_zero_V2_eq_sum_scalarPlanningPhi`). |

## Paper-to-Lean Fidelity Summary

| Source Claim (`arXiv:2306.06287v1`) | Lean 4 Declaration (`Papers.arxiv_2306_06287.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| §2.1 Mass conservation & energy dissipation | `system_total_mass_deriv_eq_zero`, `scalar_energy_dissipation_eq_neg_fisher`, `system_energy_dissipation_eq_neg_fisher` | `GradientFlows.lean` | Proved |
| §2.1 Generalized OT distances & convexity | `scalarDistSq_eq_momentum`, `convexOn_scalarMomentumIntegrand_pos`, `convexOn_systemMomentumIntegrand_pos` | `Distances.lean` | Proved |
| §2.2 & App. `smfc` ↔ `smfc2` & `(SBPI)` | `smfc2_action_identity`, `smfc2_equiv`, `smfc2_FG_shift`, `smfcKKT_iff`, `smfcKKT_minimizer` | `ScalarMFC.lean`, `ScalarKKT.lean` | Proved |
| §2.2 Table 1 & Remark 2.4 (`urOMT`/planning) | `concaveOn_table1*`, `convexOn_table1*`, `scalarMFC_planning_penalty_tendsto_zero`, `urOMT_objective_diff` | `ScalarKKTModels.lean` | Proved |
| §2.3 & App. `vmfc` ↔ `vmfc2` & `(SBPI)` | `vmfc2_action_identity`, `vmfc2_equiv`, `vmfc2_FG_shift`, `vmfcKKT_iff`, `vmfcKKT_minimizer`, `exists_counterexample_vmfc2_FG_literal_omitted_gamma` | `SystemMFC.lean`, `SystemKKT.lean` | Repaired (`ams.tex:771`) |
| §3.1 Quadrature SPD & `k`-pt singularity | `exists_nonzero_stepA1Bilin_eq_zero_of_k_pts`, `exists_nonzero_stepA2Bilin_eq_zero_of_k_pts`, `stepA1Bilin_posDef_of_k_add_one_pts`, `stepA2Bilin_posDef_of_k_add_one_pts` | `FEMPositivity.lean` | Proved |
| §3.1 `(SD-scalarh1)`–`(SD-scalarh3)` & Alg. 1 | `scalarSaddle_tfae`, `scalarAlg1Step_eq_self_iff_isPrimalSaddle`, `scalarDualSaddleLagLiteral_counterexample` | `ScalarScheme.lean`, `ScalarALG2.lean` | Repaired (`ams.tex:1419`) |
| §3.2 `(SY-scalarh1)`–`(SY-scalarh3)` & Alg. 2 | `systemSaddle_tfae`, `systemCompStepA_eq_self_iff_isSystemCoupledStepA`, `systemAlg2FullStep_eq_self_iff_isPrimalSaddle`, `exists_counterexample_systemAugSaddleLagLiteral`, `exists_counterexample_eqn_sigma1_literal_sum`, `exists_counterexample_ustarX4_literal_overbar` | `SystemScheme.lean`, `SystemALG2StepA.lean`, `SystemALG2.lean`, `SystemALG2Errata.lean` | Repaired (`ams.tex:1759, 1828, 1893`) |
| §4 `β = 0`, `ex1`–`ex6`, `V_{2,p} = 0` decoupling | `scalarAlg1Step_zero_beta_invariant`, `isPrimalSaddle_scalarPlanning_zero_beta_iff_reduced`, `zodiacGraph_eq_cycleGraph`, `systemPlanningPhi_zero_V2_eq_sum_scalarPlanningPhi` | `Examples.lean` | Proved |

## Formalization Notes

This document records the minor compiled display discrepancies identified while formalizing `arXiv:2306.06287v1` (`ams.tex`, lines `1–2796`). All five discrepancies are localized and repairable: each has a formally verified counterexample and a sharp repair in `namespace Papers.arxiv_2306_06287` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems are established for the repaired expressions.

---

### Verified Display Discrepancies and Repairs

### 1. Omitted Stoichiometric Factors in Potential Absorption (§2.3, `ams.tex:771`)

- **Source location**: `ams.tex:771` (§2.3), defining the absorbed potential `\widetilde{\mathcal{F}}` after rewriting `vmfc2`.
- **Discrepancy**: The compiled display writes
  $$\widetilde{\mathcal{F}}(\bmr(t,\cdot)) = \mathcal{F}(\bmr(t,\cdot)) - \int_{\Omega}\sum_{p=1}^R \frac{\beta^2}{2}\frac{\left|\sum_{j=1}^M \frac{\delta\mathcal{E}_j}{\delta\rho}(\rho_j)\right|^2}{V_{2,p}(\bmr)}\,dx,$$
  omitting the stoichiometric coefficients `\gamma_{j,p}` inside the sum over `j`. By contrast, the action expansion `(vmfc2A1)` at `ams.tex:746` retains `\gamma_{j,p}`: `\left|\sum_{j=1}^M \gamma_{j,p}\frac{\delta\mathcal{E}_j}{\delta\rho}(\rho_j)\right|^2`.
- **Counterexample**: [`Papers.arxiv_2306_06287.exists_counterexample_vmfc2_FG_literal_omitted_gamma`](Papers/arxiv_2306_06287/SystemMFC.lean) constructs an explicit two-species (`M = 2`, `R = 1`, `Γ = directedIncidenceMatrix ![1] ![0]`) admissible flow on the unit ball `ball 0 1 ⊂ ℝ^d` (`d ≥ 1`) with entropy energy `e(r) = r \log r` at constant density `exp 1`, where the omitted-`\gamma_{j,p}` formula alters the objective value.
- **Sharp repair**: Including `\gamma_{j,p}` in the integrand gives the exact potential/terminal shift identity [`Papers.arxiv_2306_06287.vmfc2_FG_shift`](Papers/arxiv_2306_06287/SystemMFC.lean), matching `ams.tex:746`.

### 2. Primal Argument `u_h` Inside `\mathcal{H}^*` in `(SD-scalarh2)` (§3.1, `ams.tex:1419`)

- **Source location**: `ams.tex:1419` (§3.1), display `(SD-scalarh2)`.
- **Discrepancy**: The literal equation evaluates `\mathcal{H}^*` at the primal-side multiplier `u_h` rather than the dual argument `u_h^*` (which is used in `(SD-scalarh3)` at `ams.tex:1434`). Because `u_h^*` then appears only linearly in `\langle u_h, \mathcal{D}(\phi_h, \sigma_h) - u_h^*\rangle`, taking `\inf_{u_h^*}` collapses the objective to `-\infty` whenever `u_h \neq 0` and nodal conjugates are finite.
- **Counterexamples**: [`Papers.arxiv_2306_06287.scalarDualSaddleLagLiteral_iInf_eq_bot_of_ne_zero`](Papers/arxiv_2306_06287/ScalarScheme.lean) proves the general collapse to `⊥` whenever `z.ofLp.1 ≠ 0`, and [`Papers.arxiv_2306_06287.scalarDualSaddleLagLiteral_counterexample`](Papers/arxiv_2306_06287/ScalarScheme.lean) exhibits an explicit standing-hypothesis witness (`V = 1`, `F(ρ) = -ρ²`, `G(ρ) = ρ²`, `u_h = (1, 0, 0, 0)`) where the literal Lagrangian infimum is `⊥` while the repaired dual split infimum is finite.
- **Sharp repair**: Evaluating `\mathcal{H}^*` at `u_h^*` (`scalarDualSaddleLag`) aligns `(SD-scalarh2)` with `(SD-scalarh3)` and yields the full three-way primal/dual-split/augmented-Lagrangian equivalence [`Papers.arxiv_2306_06287.scalarSaddle_tfae`](Papers/arxiv_2306_06287/ScalarScheme.lean).

### 3. Space-Time Quadrature on Initial Term in `(SY-scalarh3)` (§3.2, `ams.tex:1759`)

- **Source location**: `ams.tex:1759` (§3.2), display `(SY-scalarh3)`.
- **Discrepancy**: The initial-density boundary term is written using the space-time quadrature `\langle\!\langle \bm{\rho}^0 \cdot \bm{\phi}_h(0,\cdot)\rangle\!\rangle_h` instead of the purely spatial quadrature `\langle \bm{\rho}^0 \cdot \bm{\phi}_h(0,\cdot)\rangle_h` appearing in `(SY-scalarh1)` (`ams.tex:1700`) and `(SY-scalarh3X)` (`ams.tex:1941`). Since the composite temporal Gauss–Legendre weights on `[0, T]` sum to `T` (`Papers.arxiv_2306_06287.spaceTimeGLQuad_spaceOnly_eq_mul_T`), the space-time quadrature scales the initial-time boundary functional by `T` (`Papers.arxiv_2306_06287.systemInitLiteralCLM_eq_smul`).
- **Counterexample**: While the literal expression coincides with the spatial formulation at `T = 1` (`Papers.arxiv_2306_06287.systemAugSaddleLagLiteral_eq_of_T_eq_one`), [`Papers.arxiv_2306_06287.exists_counterexample_systemAugSaddleLagLiteral`](Papers/arxiv_2306_06287/SystemScheme.lean) gives an explicit `T = 2` (`M = 2`, `R = 1`, `q = k + 1`) triple `(z, Φ, zStar)` that is a primal saddle point and a saddle point of the repaired augmented Lagrangian, yet fails to be a saddle point of `systemAugSaddleLagLiteral`.
- **Sharp repair**: Using spatial quadrature `systemInitCLM` in `systemAugSaddleLag` restores consistency with `(SY-scalarh1)` and `(SY-scalarh3X)` and proves [`Papers.arxiv_2306_06287.systemSaddle_tfae`](Papers/arxiv_2306_06287/SystemScheme.lean) for all `T > 0`.

### 4. Stray Outer Species Sum `\sum_{i=1}^M` in `(eqn-sigma1)` (§3.2, `ams.tex:1828`)

- **Source location**: `ams.tex:1828` (§3.2), the specieswise `H(\mathrm{div})` subproblem `(eqn-sigma1)` inside Algorithm 2's Gauss–Seidel Step A sweep.
- **Discrepancy**: In the equation solving for the `i`-th species flux variable `\bm{\sigma}_{i,h}^\ell`, the right-hand side retains a stray `\sum_{i=1}^M` summation over all species, colliding with the outer species index `i` and coupling all species' residuals into every species' subproblem.
- **Counterexample**: [`Papers.arxiv_2306_06287.exists_counterexample_eqn_sigma1_literal_sum`](Papers/arxiv_2306_06287/SystemALG2Errata.lean) exhibits an explicit `M = 2`, `q = k + 1` solution `Φ` of the coupled global Step A equation (`IsSystemCoupledStepA`) that satisfies every specieswise equation `(eqn-phi1)` and repaired `(eqn-sigma1)`, yet violates `IsSystemCompSigmaStepLiteral` at `i = 0`.
- **Sharp repair**: Dropping the stray `\sum_{i=1}^M` so the `i`-th equation depends only on species `i`'s residual (`Papers.arxiv_2306_06287.IsSystemCompSigmaStep`) yields exact fixed-point equivalence with the coupled global Step A solver ([`Papers.arxiv_2306_06287.isSystemCompStepA_fixed_iff_isSystemCoupledStepA`](Papers/arxiv_2306_06287/SystemALG2StepA.lean) and [`Papers.arxiv_2306_06287.systemCompStepA_eq_self_iff_isSystemCoupledStepA`](Papers/arxiv_2306_06287/SystemALG2StepA.lean)).

### 5. Overbar Typo `\overline{s}_{p,ij}^\ell` on LHS of `(ustarX4)` (§3.2, `ams.tex:1893`)

- **Source location**: `ams.tex:1893` (§3.2), Step C reaction-rate update `(ustarX4)`.
- **Discrepancy**: The left-hand side writes `\overline{\mathrm{s}}_{p,ij}^\ell` instead of `\mathrm{s}_{p,ij}^\ell`:
  $$\overline{\mathrm{s}}_{p,ij}^\ell = \frac{r V_{2,p}(\bm{\uprho}_{ij}^\ell)}{r + V_{2,p}(\bm{\uprho}_{ij}^\ell)}\overline{\mathrm{s}}_{p,ij}^\ell.$$
  Since `r V_{2,p} / (r + V_{2,p}) = 1` holds only if `(r - 1) V_{2,p} = r`, this literal equation admits no solution whenever `\overline{\mathrm{s}}_{p,ij}^\ell \neq 0` and `(r - 1) V_{2,p} \neq r` (in particular for all `0 < r ≤ 1` and `V_{2,p} ≥ 0`).
- **Counterexamples**: [`Papers.arxiv_2306_06287.ustarX4_literal_overbar_iff`](Papers/arxiv_2306_06287/SystemALG2Errata.lean), [`Papers.arxiv_2306_06287.ustarX4_literal_overbar_contradiction`](Papers/arxiv_2306_06287/SystemALG2Errata.lean), and the concrete `r = 1` witness [`Papers.arxiv_2306_06287.exists_counterexample_ustarX4_literal_overbar`](Papers/arxiv_2306_06287/SystemALG2Errata.lean).
- **Sharp repair**: Updating `s_{p,ij}^\ell` on the LHS (`Papers.arxiv_2306_06287.systemStepCPt`) matches the Moreau–proximal Step B/C solution ([`Papers.arxiv_2306_06287.systemModifiedAlg2StepC_stepCPt_eq`](Papers/arxiv_2306_06287/SystemALG2.lean)) and yields full Algorithm 2 saddle-point equivalence ([`Papers.arxiv_2306_06287.systemAlg2FullStep_eq_self_iff_isPrimalSaddle`](Papers/arxiv_2306_06287/SystemALG2.lean)).

---

### Formalization Notes (Non-Discrepancy Conventions)

1. **Initial boundary multiplier and previous-iterate indexing in Algorithm 2 (`ams.tex:1790, 1813–1814, 1867, 1870`)**: In `(eqn-Phi)` (`ams.tex:1790`) and `(eqn-phi1)` (`ams.tex:1813`), the dual initial-density variable `\rho_{i,0}^*` is constrained to zero in the quadratic penalty, leaving the initial-time boundary term `-\int \frac{\rho_{i,0}}{r}\psi_{i,h}(0,\cdot)`. In `(eqn-phi1)` (`ams.tex:1814`) and `(barX)` (`ams.tex:1867, 1870`), since Step A runs before Steps B and C in `Algorithm 2` (`ams.tex:1906–1913`), the dual/primal variables held fixed from the previous sweep carry iteration index `ℓ - 1`.
2. **Compiled TeX scope (`ams.tex:1–2796`)**: `ams.tex` ends with `\end{document}` on line `2796`; the uncompiled draft material in lines `2797–4242` is excluded from formalization.
3. **Extended-real domain conventions**: Perspective and entropy functionals take value `+⊤ : EReal` outside `ρ ≥ 0` (and when `V = 0` with nonzero flux/reaction/gradient variables), matching Lean's `EReal` Fenchel–Moreau convention without introducing division-by-zero artifacts.
