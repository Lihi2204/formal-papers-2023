# Formalization of `arXiv:2310.17856`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A new mathematical model and algorithm for the optimal path to intercept a moving target** by M. Akter, M. M. Rizvi, and M. Forkan.

## Source & Attribution

- **Title**: *A new mathematical model and algorithm for the optimal path to intercept a moving target*
- **Author(s)**: M. Akter, M. M. Rizvi, M. Forkan
- **Copyright**: Copyright © 2023 M. Akter, M. M. Rizvi, M. Forkan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17856 (`arXiv:2310.17856v2`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the continuous-time optimal control formulation, Pontryagin Maximum Principle necessary optimality conditions, exact closed-form Dubins segment integration, finite-dimensional nonlinear programming (NLP) interception model, objective equivalence between total path length and interception time, turning-circle non-interception geometry, trajectory discretization algorithm, turning-radius speed dynamics, and analytical special-case and benchmark parameter properties of `arXiv:2310.17856` (`Pursuer_moving_target.tex`).

Two formalization conventions reflect the compiled source directly:

1. **Turning-circle center sign pairing and branch convention**: In Step 3(a) of the trajectory simulation algorithm, the compiled TeX writes the left- and right-turn circle centers compactly as $(\alpha_L, \alpha_R) = x_{P_0} \pm R\sin\theta_{P_0}$ and $(\beta_L, \beta_R) = y_{P_0} \pm R\cos\theta_{P_0}$. The formalization resolves the exact sign pairing $(\alpha_L, \beta_L) = (x_{P_0} - R\sin\theta_{P_0}, y_{P_0} + R\cos\theta_{P_0})$ and $(\alpha_R, \beta_R) = (x_{P_0} + R\sin\theta_{P_0}, y_{P_0} - R\cos\theta_{P_0})$, and formalizes the Step 3(b)(ii) right-turn arc discretization starting from $(x_{P_0}, y_{P_0}, \theta_{P_0})$ on the $RS + S_T$ branch ($\bar{\xi}_1 = 0$).
2. **Numerical solver benchmarks**: Empirical AMPL/Ipopt/KNITRO runtime and floating-point solver outputs reported in Section 6 (`\label{sec6}`, Tables 1–7) are numerical software experiments rather than formal mathematical theorems; the formalization specifies the exact benchmark problem instances, verifies exact analytical special cases and speed-radius identities, and proves universal existence of both $LS + S_T$ and $RS + S_T$ feasible interception solutions whenever pursuer speed exceeds target speed.

Every declaration in `Papers.arxiv_2310_17856` is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. No mathematical statement discrepancies were identified in `arXiv:2310.17856` (see `## Formalization Notes`).

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 & Subsection 2.1 | `Papers/arxiv_2310_17856/ControlFormulation.lean` | `planeVec`, `unitTangent`, `planarCurve`, `IsDubinsPursuerTrajectory`, `pursuerSpeedNorm_eq`, `pursuerArcLength_eq`, `pursuerCurvature_eq`, `IsTargetTrajectory`, `targetTrajectory_eq`, `pmpHamiltonian`, `IsPmpAdjointTrajectory`, `pmpSwitchingFunction_conservation`, `pmpHamiltonian_isMinOn_iff`, `pmpOptimalControl_bangBang` |
| Sections 3 & 4 | `Papers/arxiv_2310_17856/InterceptionModel.lean` | `dubinsArcX`, `dubinsArcY`, `dubinsArc_isTrajectory`, `dubinsArc_unique`, `dubinsStraightX`, `dubinsStraightY`, `dubinsStraight_isTrajectory`, `dubinsStraight_unique`, `pursuerEndX`, `pursuerEndY`, `pursuerEndPos`, `pursuerEnd_from_segments`, `InterceptionProblem`, `PathLengths`, `InterceptionProblem.IsFeasible`, `InterceptionProblem.IsOptimal`, `isFeasible_iff_coincidence_and_equal_time`, `isOptimal_iff_min_pursuerLength_and_duration`, `exists_isLSFeasible_of_lt_speed`, `exists_isRSFeasible_of_lt_speed` |
| Section 5 | `Papers/arxiv_2310_17856/TurningCircleAndAlgorithm.lean` | `leftTurnCenter`, `rightTurnCenter`, `norm_dubinsLeftArc_sub_leftTurnCenter`, `norm_dubinsRightArc_sub_rightTurnCenter`, `tangentRay_norm_sq_eq`, `tangentRay_length_eq_sqrt`, `no_interception_inside_left_turning_circle`, `no_interception_inside_right_turning_circle`, `gridArcLength`, `dubinsLeftArc_periodic_circumference`, `dubinsRightArc_periodic_circumference`, `targetGridPoint`, `leftTurnGridPoint`, `rightTurnGridPoint`, `straightGridPoint` |
| Section 6 | `Papers/arxiv_2310_17856/ScenariosAndDynamics.lean` | `turningRadiusFromSpeeds`, `curvatureFromSpeeds`, `chord_le_pursuerLength`, `collinear_straight_feasible`, `collinear_straight_global_optimal`, `exists_equalSpeed_collinear_feasible`, `headOn_equalSpeed_global_optimal`, `targetInsideTurningCircleProblem`, `targetInsideTurningCircleProblem_exists_ls`, `targetInsideTurningCircleProblem_ls_exits_circle`, `example1Problem`, `example2Problem`, `example3Problem`, `lookerComparisonProblem`, `example2SpeedDynamicsRadii`, `benchmarkProblems_have_feasible_paths` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2310_17856'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2310_17856'`
