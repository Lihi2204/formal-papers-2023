# Exact Linearization of Minimally Underactuated Configuration Flat Lagrangian Control Systems by Quasi-Static Feedback of Classical States

## Source & Attribution

- **Title**: *Exact Linearization of Minimally Underactuated Configuration Flat Lagrangian Control Systems by Quasi-Static Feedback of Classical States*
- **Author(s)**: Georg Hartl, Conrad Gstöttner, Bernd Kolar, Markus Schöberl
- **Copyright**: Copyright © 2023 Georg Hartl, Conrad Gstöttner, Bernd Kolar, Markus Schöberl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.13371 (`arXiv:2310.13371v2`); DOI: https://doi.org/10.1016/j.ifacol.2024.08.290; IFAC-PapersOnLine Volume 58, Issue 6, 2024, Pages 256-261
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, theorems, corollaries, remarks, the unactuated Rathinam–Murray parity appendix, and the nonlinear planar VTOL aircraft application in `main.tex` (`arXiv:2310.13371v2`). Every declaration is proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Reusable Jet-Space Library (`PaperLib/`)

- `PaperLib/Optimization/Control/MultiIndexJet.lean` (`namespace Dynamics`): multi-index jet spaces `JetIdx A B`, `JetSpace A B`, restrictions `jetRestrict`, coordinate splittings `jetSplitCLE`, upward shifts `jetShiftCLE` / `jetShiftCLM`, curve prolongations `jetProlong`, polynomial jet interpolants `jetPolyCurve`, and total time derivative `jetTotalDeriv` with top-order Jacobian identities `coordJacobian_jetTotalDeriv_top` and `coordJacobian_jetTotalDeriv_succ_of_vanish_above`.

### Paper Formalization (`Papers.arxiv_2310_13371`)

- `Papers/arxiv_2310_13371.lean`: root export module importing all seven paper modules below.
- `Papers/arxiv_2310_13371/MechanicalControl.lean`: Euler–Lagrange equations for mechanical Lagrangians (`mechanicalLagrangian`, `eulerLagrangeLHS`, `IsEulerLagrangeTrajectoryOn`, `mechanicalAccel`), time-reversal parity (`classicalState_timeReversal`, `parityFlipJet`), adapted configuration coordinate diffeomorphisms (`adaptedConfigMap`, `exists_adaptedConfigDiffeo`), tangent-bundle state transformations (`tangentStateMap`, `transformedAccel`, `tangentStateMap_jetTotalDeriv`), and the unactuated Rathinam–Murray parity vanishing theorem at equilibrium jets (`exists_rathinamMurrayImplicitSolution`, `coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero`, `rathinamMurray_jetTotalDeriv_orderTwo_equilibrium_eq_zero`).
- `Papers/arxiv_2310_13371/FlatnessDefs.lean`: multi-index jet splittings (`jetSplitNatCLE`, `jetSplitSubOneCLE`), differential flatness on open jet domains (`IsFlatParameterizationOn`, `IsMinimalFlatOrder`), differential independence (`DifferentiallyIndependentProlongationsOn`), and general quasi-static feedback synthesis via the Implicit Function Theorem for Corollary 3.2 (`partialJacLower`, `squarePartialJacLower`, `extendedFeedbackJacobian`, `exists_quasiStaticFeedbackLaw`, `closedLoop_trajectory_of_quasiStaticFeedback`, `quasiStaticFeedback_iff`).
- `Papers/arxiv_2310_13371/LagrangianFlatness.lean`: configuration-flat Lagrangian control systems (`IsLagrangianFlatParamOn`), order-drop structure of `F_q` (`coordJacobian_qParam_top_eq_zero`, `exists_qParam_factorization_subTwo`), lower order bound `R j ≥ 2` and top-order velocity sensitivity (`coordJacobian_lagrangianVel_top`, `lagrangianFlatOrder_ge_two`), configuration submersion (`surjective_fderiv_configFlatOut_at_flatPoint`), structural parameterization theorem assuming `R j ≤ 4` (`lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four`), and Proposition 4.2 quasi-static feedback equivalence (`lagrangianFeedbackJacobian`, `squareLagrangianFeedbackJacobian`, `lagrangian_quasiStaticFeedback_iff`).
- `Papers/arxiv_2310_13371/LagrangianOrderBound.lean`: unconditional proof of the upper order bound `R j ≤ 4` (`lagrangianFlatOrder_le_four`) via `(3n) × (3n - 1)` rank factorization in adapted configuration coordinates and the unconditional Theorem 4.1 (`lagrangianFlatOrder_bounds_and_explicit_derivs`).
- `Papers/arxiv_2310_13371/CanonicalIntegratorChains.lean`: canonical integrator-chain multi-indices (`canonicalKappa`, `IsCanonicalKappa`), adapted-coordinate determinant formula `± (∂F^n_{qBar} / ∂y^{j₀}_{[2]})^2` (`det_adaptedLagrangianFeedbackJacobian_canonicalKappa`), equilibrium singularity of every non-canonical multi-index (`not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical`), and Theorem 4.3 (`canonicalKappa_quasiStaticFeedback_and_equilibrium_classification`, `canonicalKappa_intrinsic_and_equilibrium_parity_classification`).
- `Papers/arxiv_2310_13371/PlanarVTOL.lean`: nonlinear planar VTOL aircraft dynamics (`vtolInputMatrix`, `vtolAccel`, `vtolAccel_eq_mechanicalAccel`, `vtolInputMatrix_mulVec_injective`), configuration flat output and adapted coordinates (`vtolFlatOutput`, `vtolAdaptedConfig`, `vtolAdaptedConfigInv`), flat parameterization (`vtolParamTheta`, `vtolParamQ`, `vtolParamV`, `vtolParamU`, `vtolParam_satisfies_dynamics`), `6 × 6` Jacobian at hover equilibria (`coordJacobian_vtolAdaptedParamState_equilibrium`), regularity of `κ₁ = (4, 2)` vs. singularity of `κ₂ = (2, 4)` (`isUnit_vtolKappa1Submatrix`, `not_isUnit_vtolKappa2Submatrix`), and closed-form linearizing quasi-static feedback (`vtolLinearizingFeedback`, `vtol_closedLoop_linearization`, `vtol_equilibrium_closedLoop_witness`).
- `Papers/arxiv_2310_13371/PlanarVTOLBridge.lean`: end-to-end instantiation of `IsLagrangianFlatParamOn`, `IsFlatParameterizationOn`, `IsMinimalFlatOrder` at a non-hover jet `vtolRegularJet`, and unconditional Theorem 4.1, Proposition 4.2, Theorem 4.3, Remark 4.4, and Appendix A on the planar VTOL aircraft (`vtol_isLagrangianFlatParamOn`, `vtol_isFlatParameterizationOn`, `vtol_isMinimalFlatOrder_regularJet`, `vtol_instantiates_main_theorems`).

## Source-to-Lean Correspondence

| Paper Location | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2 | Multi-index jet notation `y_{[A, B]}`, `#A`, total derivative | `Dynamics.JetIdx`, `Dynamics.JetSpace`, `Dynamics.multiIndexWeight`, `Dynamics.jetTotalDeriv` |
| Section 3.1 (Definition 3.1, Eq. (3)) | Differential flatness and minimal parameterization order `R` | `IsFlatParameterizationOn`, `IsMinimalFlatOrder`, `DifferentiallyIndependentProlongationsOn` |
| Section 3.1 (Corollary 3.2) | Linearization by quasi-static state feedback iff regular extended Jacobian | `extendedFeedbackJacobian`, `linearIndependent_extendedFeedbackJacobian_iff`, `quasiStaticFeedback_iff` |
| Section 3.2 (Eqs. (5)–(6)) | Mechanical Lagrangian, Euler–Lagrange equations, first-order state form | `mechanicalLagrangian`, `eulerLagrangeLHS`, `IsEulerLagrangeTrajectoryOn`, `mechanicalAccel`, `isEulerLagrangeTrajectoryOn_iff_classicalState` |
| Section 3.2 (Eqs. (7)–(9)) | Configuration-flat Lagrangian control system | `IsLagrangianFlatParamOn` |
| Section 4 (Theorem 4.1, Eq. (12)) | Order bounds `2 ≤ R^j ≤ 4`, `R^{j₀} = 4`, explicit `y^{j₀}_{[2]}`, `y^{j₀}_{[3]}`, `y^{j₀}_{[4]}` | `lagrangianFlatOrder_ge_two`, `lagrangianFlatOrder_le_four`, `lagrangianFlatOrder_bounds_and_explicit_derivs` |
| Section 4 (Proposition 4.2, Eq. (16)) | Quasi-static feedback existence iff `2n × 2n` Jacobian `∂(F_q, F_v)/∂y_{[0, κ-1]}` is regular | `lagrangianFeedbackJacobian`, `squareLagrangianFeedbackJacobian`, `lagrangian_quasiStaticFeedback_iff` |
| Section 4 (Theorem 4.3, Eqs. (18)–(19), Remark 4.4) | Canonical integrator-chain orders `κ` (`(4, 2, …, 2)` up to permutation) and equilibrium singularity | `canonicalKappa`, `IsCanonicalKappa`, `det_adaptedLagrangianFeedbackJacobian_canonicalKappa`, `canonicalKappa_quasiStaticFeedback_and_equilibrium_classification`, `canonicalKappa_intrinsic_and_equilibrium_parity_classification` |
| Appendix A (Eqs. (20), (A.1)) | Rathinam–Murray parity vanishing `∂²F^n_{qBar}/∂t ∂y^j_{[2]}(y_s) = 0` at equilibria | `exists_rathinamMurrayImplicitSolution`, `coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero`, `rathinamMurray_jetTotalDeriv_orderTwo_equilibrium_eq_zero` |
| Section 5 (Eqs. (25)–(29)) | Planar VTOL aircraft model, flat parameterization, `κ₁ = (4, 2)` vs. `κ₂ = (2, 4)`, feedback law | `vtolAccel`, `vtolFlatOutput`, `vtolParamQ`, `vtolParamV`, `vtolParamU`, `vtolKappa1Submatrix`, `vtolKappa2Submatrix`, `vtolLinearizingFeedback`, `vtol_closedLoop_linearization`, `vtol_instantiates_main_theorems` |
