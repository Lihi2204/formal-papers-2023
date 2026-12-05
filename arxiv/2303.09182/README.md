# Stochastic Gradient Descent for Linear Inverse Problems in Variable Exponent Lebesgue Spaces (`arXiv:2303.09182v1`)

Lean 4 formalization of the mathematical definitions, algorithms, propositions, and theorems of
Marta Lazzaretti, Zeljko Kereta, Luca Calatroni, and Claudio Estatico, *"Stochastic gradient
descent for linear inverse problems in variable exponent Lebesgue spaces"* (`arXiv:2303.09182v1`),
inside `namespace Papers.«arxiv-2303.09182»` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stochastic gradient descent for linear inverse problems in variable exponent Lebesgue spaces*
- **Author(s)**: Marta Lazzaretti, Zeljko Kereta, Luca Calatroni, Claudio Estatico
- **Copyright**: Copyright © 2023 Marta Lazzaretti, Zeljko Kereta, Luca Calatroni, Claudio Estatico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.09182 (`arXiv:2303.09182v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, propositions, and theorems from Sections 1–4 of
`arXiv:2303.09182v1` (along with the theoretical step-size schedule properties referenced in
Section 5) are formalized on canonical shared carriers (`MusielakOrliczSeq.LargeModularSeq`,
`NormedSpace.dualitySetP`, `NormedSpace.dualityMapP`, `NormedSpace.dualityMapInv`,
`NormedSpace.IsPConvexWith`, `NormedSpace.IsUniformlySmooth`, `NormedSpace.bregmanDist`,
`TauCeti.subdifferential`, `ProbabilityTheory.iIndepFun`, and `MeasureTheory.Measure.infinitePi`)
and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5
empirical computed-tomography (CT) experiments, synthetic phantom/walnut reconstructions, and CPU
timing tables are numerical benchmarks rather than mathematical theorems.

## Module & Theorem Map

| Paper Item | Description | Lean Module | Primary Declarations (`namespace Papers.«arxiv-2303.09182»`) |
| :--- | :--- | :--- | :--- |
| Section 1, Eq. (1)–(4) | Linear inverse problem $y = Ax + \eta$, discrepancy objective, Landweber and Banach dual Landweber schemes | `Papers/arxiv-2303.09182/Defs.lean` | `LinearInverseProblem`, `LinearInverseProblem.norm_sub_le_noiseLevel`, `discrepancyObjective`, `powerDiscrepancyObjective`, `landweberStep`, `landweberIter`, `dualLandweberStep`, `dualLandweberIter` |
| Subsection 2.1, Def. 2.2 | Variable exponent family $\mathcal{P}$ and modular functions $\rho_{(p_n)}$, $\bar{\rho}_{(p_n)}$ | `Papers/arxiv-2303.09182/Defs.lean` | `IsVariableExponentSeq`, `VariableExponentSeq`, `seqModularRho`, `seqModularRhoBar`, `VarExpSeq.seqModularRhoBar_bounds` |
| Subsection 2.1, Def. 2.3 | Variable exponent sequence Banach space $\ell^{(p_n)}(\mathbb{R})$ and Luxemburg norm | `Papers/arxiv-2303.09182/Defs.lean` | `VarExpSeq`, `VarExpSeq.memLargeModularSeq_iff_exists_seqModularRho_lt_one`, `VarExpSeq.norm_eq_sInf_seqModularRho`, `VarExpSeq.norm_le_iff_seqModularRho_le_one`, `VarExpSeq.seqModularRho_div_norm_eq_one` |
| Section 2, Def. 2.1 & Thm. 2.1 | $p$-duality map $\mathbf{J}_{\mathcal{X}}^p$ and Asplund's Theorem $\mathbf{J}_{\mathcal{X}}^p = \partial(\frac{1}{p}\|\cdot\|_{\mathcal{X}}^p)$ | `Papers/arxiv-2303.09182/BanachDuality.lean` | `banachDualitySet`, `mem_banachDualitySet_iff`, `normPowerPotential`, `asplund_dualitySetP_eq_subdifferential` |
| Section 2, Prop. 2.1 | Invertibility of $\mathbf{J}_{\mathcal{X}}^p$ via $\mathbf{J}_{\mathcal{X}^*}^{p^*}$ and dual Landweber fixed-point property | `Papers/arxiv-2303.09182/BanachDuality.lean` | `dualityMapPInv`, `dualityMapPInv_dualityMapP`, `dualityMapP_dualityMapPInv`, `dualityMapP_dualityMapPInv_of_uniformConvex`, `inclusionInDoubleDual_dualityMapPInv_mem_dualitySetP`, `dualLandweberStep_eq_self_of_grad_eq_zero` |
| Subsection 2.1, Thm. 2.2 & Eq. (5) | Single-valued $r$-duality map $\mathbf{J}_{\ell^{(p_n)}}^r$, smoothness of $\ell^{(p_n)}(\mathbb{R})$, and constant-exponent $\ell^p$ specialization | `Papers/arxiv-2303.09182/BanachDuality.lean` | `VarExpSeq.varExpDualityDenom`, `VarExpSeq.varExpDualityMapCLM`, `VarExpSeq.varExpDualityMapCLM_apply`, `VarExpSeq.varExpDualityMapCLM_mem_dualitySetP`, `VarExpSeq.dualitySetP_eq_singleton`, `VarExpSeq.isSmoothNorm`, `VarExpSeq.dualityMapP_eq_varExpDualityMapCLM`, `VarExpSeq.varExpDualityMapCLM_const_apply` |
| Subsection 2.1, Prop. 2.2 | Gateaux differentiability of $\rho_{(p_n)}$ and $\bar{\rho}_{(p_n)}$ with derivatives $\mathbf{J}_{\rho_{(p_n)}}$, $\mathbf{J}_{\bar{\rho}_{(p_n)}}$ | `Papers/arxiv-2303.09182/BanachDuality.lean` | `VarExpSeq.jRhoCLM`, `VarExpSeq.jRhoBarCLM`, `VarExpSeq.hasDerivAt_seqModularRho_line`, `VarExpSeq.hasDerivAt_seqModularRhoBar_line` |
| Section 3, Prop. 3.1 | Bijectivity and pointwise inverse of $\mathbf{J}_{\bar{\rho}_{(p_n)}} : \ell^{(p_n)}(\mathbb{R}) \to (\ell^{(p_n)})^*(\mathbb{R})$ | `Papers/arxiv-2303.09182/ModularGD.lean` | `VarExpSeq.jRhoBarInv`, `VarExpSeq.jRhoBarInv_jRhoBarCLM`, `VarExpSeq.jRhoBarCLM_jRhoBarInv`, `VarExpSeq.jRhoBarCLM_bijective` |
| Section 3, Alg. 1 & Eq. (10) | Modular-based gradient descent in $\ell^{(p_n)}(\mathbb{R})$, variational optimality, and stationary points | `Papers/arxiv-2303.09182/ModularGD.lean` | `modularGDStep`, `modularGDIter`, `modularGDStep_coord_abs_mul_realSign`, `modularGDStep_eq_self_of_grad_eq_zero`, `modularGDStep_eq_self_iff`, `modularGDVariationalObj`, `modularGDVariationalObj_le`, `modularGDVariationalObj_eq_iff` |
| Section 3, A.1, A.2 & Prop. 3.2 | Hölder gradient assumption A.1, modular coercivity A.2, $O(k^{-(\mathtt{p}-1)})$ objective convergence rate, and modular discrepancy objective $f(x) = \bar{\rho}_{(q_n)}(Ax - y)$ | `Papers/arxiv-2303.09182/ModularGD.lean` | `IsHolderContinuousGrad`, `IsModularCoercive`, `IsAdmissibleModularGDStepSize`, `modularGDIter_sufficient_decrease_norm`, `modularGDIter_sufficient_decrease_grad`, `modularGDIter_sub_min_le_rate`, `exists_pos_modularGDIter_convergence_rate`, `exists_pos_modularGDIter_convergence_rate_of_isBounded`, `modularDiscrepancyObj`, `modularDiscrepancyGrad`, `hasDerivAt_modularDiscrepancyObj_line`, `exists_nonvacuous_modularGD_convergence` |
| Section 4, Alg. 2 & Eq. (12) | Coordinate-partition separability $f = \sum_i f_i$, $\nabla f = \sum_i \nabla f_i$, block sub-objectives, and Algorithm 2 variational optimality | `Papers/arxiv-2303.09182/Algorithm2.lean` | `stochasticDualLandweberStep`, `stochasticDualLandweberIter`, `modularSubObj`, `modularSubGrad`, `stochasticModularGDStep`, `stochasticModularGDIter`, `stochasticModularGDStep_coord`, `stochasticModularGDVariationalObj_le`, `blockVariableExponentSeq`, `blockRestrictCLM`, `modularDiscrepancyObj_eq_sum_modularSubObj`, `modularDiscrepancyGrad_eq_sum_modularSubGrad`, `exists_nonvacuous_algorithm2_partition` |
| Section 4, Eq. (11) & Thm. 4.1 | Banach space SGD iteration under i.i.d. uniform sampling, Bregman decrease from $p$-convexity, almost-sure distance convergence, and $L^1$ / dual-$L^{p^*}$ expectation convergence | `Papers/arxiv-2303.09182/StochasticModularGD.lean` | `PartitionedLinearProblem`, `banachSGDStep`, `banachSGDIter`, `banachSGDPath`, `bregmanDist_dualityMapPInv_sub_le`, `bregmanDist_banachSGDStep_le`, `continuous_dualityMapP`, `banachSGD_ae_exists_tendsto_mem_solutionSet`, `banachSGD_ae_tendsto_infDist_zero`, `banachSGD_tendsto_expectation_norm_and_dual_zero` |
| Section 4, Alg. 2 & Section 5 | Polynomial step-size decay $\mu_k = \mu_0 / (1 + \eta (k / N_s)^\gamma)$ satisfying Theorem 4.1 conditions and stochastic 2-block Kaczmarz non-vacuity | `Papers/arxiv-2303.09182/Defs.lean`, `Papers/arxiv-2303.09182/StochasticModularGD.lean` | `alg2StepSize`, `not_summable_alg2StepSize`, `summable_rpow_alg2StepSize`, `alg2StepSize_satisfies_thm41_conditions`, `alg2StepSize_footnote1_satisfies_thm41_conditions`, `kaczmarz2Problem`, `kaczmarz2ProbMeasure`, `nonvacuity_kaczmarz2_banachSGD_thm41` |

## Formalization Notes

- **Paper**: Marta Lazzaretti, Zeljko Kereta, Luca Calatroni, and Claudio Estatico, *"Stochastic gradient descent for linear inverse problems in variable exponent Lebesgue spaces"*, `arXiv:2303.09182v1` (2023).
