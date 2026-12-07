# Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning (`arXiv:2303.01631v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source of Weiqiao Han, Ashkan Jasour, and Brian Williams, *Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear Systems in Uncertain Environments via Motion Primitives*, `arXiv:2303.01631v2` (`https://arxiv.org/abs/2303.01631`).

---

### 1. Missing Sign Negation on $E[g_i]$ in the Second SOS Equation (Theorem 2 / Eqs. (8)–(9))

- **Source location**: `sec/method/method_2_tube_verification.tex`, Theorem 2 (citing Theorem 3 of Jasour, Wang, and Williams 2021), Eqs. (8)–(9), lines 17–20 of `arXiv:2303.01631v2`.
- **Note**: With $g_i = -p_i(\mathbf{x}, \tilde{\omega}, t)$ and $P_{2i}(\mathbf{x}, t) = E[g_i]$, the inner risk contour Eq. (5) requires $E[g_i] \leq 0$, i.e., $-P_{2i}(\mathbf{x}, t) \geq 0$. Equations (8)–(9) write
  $$P_{2i}(\mathcal{P}(t) + \hat{\mathbf{x}}_0, t) = \sigma_{3i}(t, \hat{\mathbf{x}}_0) + \sigma_{4i}(t, \hat{\mathbf{x}}_0)(t - t_0)(t_f - t) + \sigma_{5i}(t, \hat{\mathbf{x}}_0)(1 - \hat{\mathbf{x}}_0^T Q \hat{\mathbf{x}}_0),$$
  which certifies $E[g_i] \geq 0$ rather than $E[g_i] \leq 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_unsigned_sos_tube_counterexample`](Papers/arxiv_2303_01631/TubeVerification.lean) and [`erratum1_sos_sign_witness`](Papers/arxiv_2303_01631/ErrataWitnesses.lean). On the deterministic unit-disc obstacle $p(x, y, w, t) = x^2 + y^2 - 1$ with $\mathcal{P}(t) = (0, 0)$, $Q = 4 I_2$, $[t_0, t_f] = [0, 1]$, and $\Delta = 1/10$, the unnegated SOS decomposition holds ($\sigma_3 = 3/4$, $\sigma_4 = 0$, $\sigma_5 = 1/4$), whereas every point in $\mathcal{Q}(\mathcal{P}(t))$ lies inside the obstacle with collision probability $1 > 1/10$, and no repaired certificate exists on $\mathcal{P}(t) = (0, 0)$.
  - Repair: Negating the left-hand side to $-P_{2i}(\mathcal{P}(t) + \hat{\mathbf{x}}_0, t)$ in [`IsSOSTubeCertificate`](Papers/arxiv_2303_01631/TubeVerification.lean) yields [`ellipsoidTube_subset_innerRiskContour_of_sos`](Papers/arxiv_2303_01631/TubeVerification.lean) and [`ellipsoidTube_subset_riskContour_of_sos`](Papers/arxiv_2303_01631/TubeVerification.lean).

---

### 2. 2D Disc-Tube Matrix Parameterization $\phi = r^{-1}$ vs. $Q = r^{-2} I_2$ (Eq. (12))

- **Source location**: `sec/method/method_4_tube_construction.tex`, Eq. (12), lines 11–14 of `arXiv:2303.01631v2`.
- **Note**: The 2D disc tube of radius $r$ is defined as
  $$\mathcal{Q}_\phi(\bar{\mathbf{x}}(t)) = \{\mathbf{x} \in \mathbb{R}^2 : \|(\mathbf{x} - \bar{\mathbf{x}}(t))\|^2 \leq r^2\},$$
  and the text states $\phi = r^{-1}$ for $Q_\phi = \phi I_2$. Under the general ellipsoidal tube definition $(\mathbf{x} - \bar{\mathbf{x}}(t))^T Q_\phi (\mathbf{x} - \bar{\mathbf{x}}(t)) \leq 1$, $Q_\phi = r^{-1} I_2$ defines $\|\mathbf{x} - \bar{\mathbf{x}}(t)\|^2 \leq r$, which agrees with the disc of radius $r$ if and only if $r = 1$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_discTube_inv_smul_one_iff_eq_one`](Papers/arxiv_2303_01631/TubeConstruction.lean) and [`erratum2_disc_exponent_witness`](Papers/arxiv_2303_01631/ErrataWitnesses.lean). For $r > 0$, `ellipsoidTube (r⁻¹ • 1) traj t = discTube traj r t ↔ r = 1`; at $r = 2$, $(2, 0)$ belongs to the disc of radius $2$ but not to `ellipsoidTube (2⁻¹ • 1) 0 0`, while at $r = 1/2$, $(1/\sqrt{2}, 0)$ belongs to `ellipsoidTube ((1/2)⁻¹ • 1) 0 0` while lying outside the disc of radius $1/2$.
  - Repair: Setting $Q = (r^2)^{-1} I_2$ ($\phi = r^{-2}$) yields [`discTube_eq_ellipsoidTube`](Papers/arxiv_2303_01631/TubeConstruction.lean) for all $r > 0$.

---

### 3. Unconditional Multi-Cycle Tube Product Identity (Section 3.6, Eq. (21))

- **Source location**: `sec/method/method_6_summary.tex`, Eq. (21), line 24 of `arXiv:2303.01631v2`.
- **Note**: For the $N$-cycle tube containment event $A_N = \bigcap_{k=0}^{N-1} E_k$, where each single-cycle tube satisfies $\mathrm{Prob}(E_k) \geq 1 - \Delta_{\mathrm{tube}}$, the text writes
  $$\mathrm{Prob}(A_N) = \mathrm{Prob}(\mathbf{x}_t \in \mathcal{Q}(\bar{\mathbf{x}}(t)))^N \geq (1 - \Delta_{\mathrm{tube}})^N$$
  without assuming independence across planning cycles or conditioning each cycle's containment probability on prior cycles.
- **Counterexample and formalization**:
  - Counterexample: [`erratum5_multicycle_unconditional_tube_counterexample`](Papers/arxiv_2303_01631/ErrataWitnesses.lean). On a 2-cycle rollout of [`underwaterStep`](Papers/arxiv_2303_01631/MotionPrimitives.lean) driven by Rademacher noise $\omega \in \{-1, 1\}$ with $\Delta_{\mathrm{tube}} = 1/2$, each cycle satisfies $\mathrm{Prob}(E_0) = 1/2 \geq 1 - \Delta_{\mathrm{tube}}$ and $\mathrm{Prob}(E_1) = 1/2 \geq 1 - \Delta_{\mathrm{tube}}$, yet $E_0 \cap E_1 = \emptyset$ so $\mathrm{Prob}(A_2) = 0 < 1/4 = (1 - \Delta_{\mathrm{tube}})^2 = \mathrm{Prob}(E_0)^2$.
  - Repair: Requiring conditional cycle containment $\mathrm{Prob}(E_k \mid \bigcap_{j < k} E_j) \geq 1 - \Delta_{\mathrm{tube}}$ (or mutual independence) restores $\mathrm{Prob}(A_N) \geq (1 - \Delta_{\mathrm{tube}})^N$ in [`multiCycle_tube_containment_ge_of_cond`](Papers/arxiv_2303_01631/RiskBounds.lean) and [`multiCycle_tube_containment_ge_of_indep`](Papers/arxiv_2303_01631/RiskBounds.lean).

---

### 4. Missing Cycle-Count Factor $N$ on $\Delta_o$ in Multi-Cycle Collision Bounds (Eqs. (22)–(24))

- **Source location**: `sec/method/method_6_summary.tex`, Eqs. (22)–(24), lines 27–45 of `arXiv:2303.01631v2`.
- **Note**: Across $N$ planning cycles ($N \leq M$), each cycle $k$ has conditional collision risk $\mathrm{Prob}(C_k \mid E_k) \leq \Delta_o$ when inside the tube $E_k$. A union bound over the $N$ cycles adds $\mathrm{Prob}(C_k \cap E_k) \leq \Delta_o$ once per cycle, giving
  $$\mathrm{Prob}(B_N) \leq N \Delta_o + (1 - (1 - \Delta_{\mathrm{tube}})^N) \leq N \Delta_o + N \Delta_{\mathrm{tube}},$$
  and user-side risk allocation $M \Delta_o + M \Delta_{\mathrm{tube}} \leq \Delta$ (or per-cycle obstacle threshold $\Delta_o / M$), rather than $\Delta_o + (1 - (1 - \Delta_{\mathrm{tube}})^N)$ and $\Delta_o + M \Delta_{\mathrm{tube}} \leq \Delta$ without the factor $N$ (respectively $M$).
- **Counterexample and formalization**:
  - Counterexample: [`erratum_multiCycle_missing_factor_N`](Papers/arxiv_2303_01631/RiskBounds.lean) and [`erratum3_multicycle_factor_N_witness`](Papers/arxiv_2303_01631/ErrataWitnesses.lean). With $N = 2$, $\Delta_{\mathrm{tube}} = 0$, $\Delta_o = 1/2$, $E_k = \mathbb{R}$, $C_0 = \{1\}$, and $C_1 = \{-1\}$ under Rademacher probability, every cycle satisfies $\mathrm{Prob}(C_k \cap E_k) = 1/2 \leq \Delta_o$ and $\mathrm{Prob}(E_0 \cap E_1) = 1$, yet $\mathrm{Prob}(C_0 \cup C_1) = 1 > 1/2 = \Delta_o + (1 - (1 - \Delta_{\mathrm{tube}})^2)$.
  - Repair: [`multiCycle_collision_prob_le`](Papers/arxiv_2303_01631/RiskBounds.lean), [`riskAllocation_bound`](Papers/arxiv_2303_01631/RiskBounds.lean), and [`multiCycle_collision_prob_le_of_riskAllocation`](Papers/arxiv_2303_01631/RiskBounds.lean).

---

### 5. Multi-Obstacle Scaling Factor $M$ and Section 4.2 Heading Indicator

- **Compiled source locations**:
  1. `sec/method/method_1_risk_contour.tex`, line 32 of `arXiv:2303.01631v2`.
  2. `sec/experiments.tex`, Section 4.2, line 125 of `arXiv:2303.01631v2`.
- **Discrepancies**:
  1. In `sec/method/method_1_risk_contour.tex` (line 32; stating that for $M$ obstacles the risk-bounded set is defined by $2M$ polynomials), enforcing individual inner risk-contour constraints $\frac{E[g_i^2] - E[g_i]^2}{E[g_i^2]} \leq \Delta$ and $E[g_i] \leq 0$ for each of $M$ obstacles bounds the joint collision probability $\mathrm{Prob}(\exists i \in \{1, \dots, M\},\, \mathbf{x} \in \mathcal{O}_i(\tilde{\omega}_i, t))$ by $M \Delta$ rather than $\Delta$, requiring per-obstacle threshold $\Delta / M$ to ensure joint collision probability $\leq \Delta$.
  2. In `sec/experiments.tex` (line 125), the terminal lane-change cost is written $(y - 1)^2 + 10\theta^2 + 10^7 \cdot I(|\theta - \pi/6| > 0)$, which applies the $10^7$ penalty at the desired aligned heading $\theta = 0$ and zero penalty at $\theta = \pi/6$, whereas the surrounding prose states that headings close to $0$ are preferred; the intended large-heading threshold indicator is $I(|\theta| > \pi/6)$.
- **Counterexample and formalization**:
  - Counterexamples and repairs: [`erratum4_multiobstacle_missing_factor_M`](Papers/arxiv_2303_01631/ErrataWitnesses.lean) (two 2D uncertain obstacles at threshold $\Delta = 1/2$ giving joint collision probability $1 > 1/2$, repaired via [`jointCollision_measureReal_le`](Papers/arxiv_2303_01631/RiskContour.lean) and [`jointCollision_measureReal_le_of_div`](Papers/arxiv_2303_01631/RiskContour.lean)) and [`laneChangeCost_goal_lt_tilted`](Papers/arxiv_2303_01631/VehicleExperiment.lean) (comparing [`laneChangeCostPaper`](Papers/arxiv_2303_01631/VehicleExperiment.lean) and [`laneChangeCost`](Papers/arxiv_2303_01631/VehicleExperiment.lean) at $\theta = 0$ vs. $\theta = \pi/6$).

---

### 6. Non-Degeneracy Guard $0 < E[g^2]$ / $0 < P_1$ in Risk Contours and SOS Verification (Eqs. (5)–(6), Theorem 2)

- **Source location**: `sec/method/method_1_risk_contour.tex`, Eqs. (5)–(6) (lines 15–28), and `sec/method/method_2_tube_verification.tex`, Theorem 2 (lines 10–22) (`arXiv:2303.01631v2`).
- **Note**: Equations (5) and (6) divide by $E[g^2]$ (respectively $E[z^2]$) without explicitly guarding against $E[g^2] = 0$. At a deterministic boundary point where $g = 0$ almost surely (e.g., $p(\mathbf{x}, \tilde{\omega}, t) = 0$), one has $E[g] = 0 \leq 0$ and $\mathrm{Prob}(g \geq 0) = 1$, while $E[g^2] = 0$ renders the quotient $(E[g^2] - E[g]^2)/E[g^2]$ undefined (and under totalized division $0/0 = 0 \leq \Delta$, would falsely include $\mathbf{x}$ in the inner risk contour).
- **Formalization**:
  - [`innerRiskContour`](Papers/arxiv_2303_01631/RiskContour.lean) and [`cantelli_measureReal_nonneg_le`](Papers/arxiv_2303_01631/RiskContour.lean) explicitly require $0 < E[g^2]$, and [`boundary_degeneracy_not_mem_innerRiskContour`](Papers/arxiv_2303_01631/RiskContour.lean) witnesses why this guard is necessary at deterministic boundary points.
  - Correspondingly, Theorem 2's SOS soundness theorems [`ellipsoidTube_subset_innerRiskContour_of_sos`](Papers/arxiv_2303_01631/TubeVerification.lean) and [`ellipsoidTube_subset_riskContour_of_sos`](Papers/arxiv_2303_01631/TubeVerification.lean) require $0 < P_1(\mathbf{x}, t)$ on the tube (where $P_1 = E[g^2]$), which holds automatically whenever $P_2 = E[g] < 0$ (formalized in [`mem_innerRiskContour_of_neg_mean_of_sq_le`](Papers/arxiv_2303_01631/RiskContour.lean) and [`ellipsoidTube_subset_innerRiskContour_of_sos_strict`](Papers/arxiv_2303_01631/TubeVerification.lean)).

## Source & Attribution

- **Title**: *Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear Systems in Uncertain Environments via Motion Primitives*
- **Author(s)**: Weiqiao Han, Ashkan Jasour, Brian Williams
- **Copyright**: Copyright © 2023 Weiqiao Han, Ashkan Jasour, Brian Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01631 (`arXiv:2303.01631v2`); arXiv cs.RO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2303.01631v2` inside `namespace Papers.arxiv_2303_01631`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin n)`, `MvPolynomial`, `Polynomial ℝ`, `Dynamics.stateRollout`, `ProbabilityTheory.add_sq_mul_measureReal_sub_integral_ge_le_variance`, `Optimization.SumOfSquares.IsBoundedDegreeSOS`, `TauCeti.MonomialOrder.degRevLex`, and `TauCeti.Probability.rademacherMeasure`).

- **Axiom footprint**: Every theorem, lemma, witness, and counterexample is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorem axioms.
- **Formalized mathematical content**: All definitions, constructions, theorems, algorithmic correctness guarantees, and concrete dynamical/probabilistic models across Sections 2 and 3.1–3.6 (including Algorithm 1), together with analytical instantiations and closed-loop multi-cycle witnesses for Section 4.1 (underwater robot) and Section 4.2 (lane-changing ground vehicle).
- **Statement repairs and boundaries**: The mathematical statement discrepancies in the compiled preprint (`arXiv:2303.01631v2`)—the missing negation on $E[g_i]$ in Eqs. (8)–(9), the disc parameterization $\phi = r^{-1}$ vs. $r^{-2} I_2$ in Eq. (12), the missing conditioning/independence assumption in Eq. (21), the missing cycle-count factor $N$ in Eqs. (22)–(24), the missing obstacle-count factor $M$ in multi-obstacle risk contours, the heading indicator $|\theta - \pi/6| > 0$ in Section 4.2, and the $0 < E[g^2]$ / $0 < P_1$ non-degeneracy guard in Eqs. (5)–(6) and Theorem 2—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. Empirical Monte Carlo sample runs, MATLAB/Julia execution-time measurements, and comparative CC-RRT empirical trials from Section 4 are not executed numerically in Lean.

## Section-to-Module Map

| Source Section (`arXiv:2303.01631v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Problem Definition, §3.3 Motion Primitives & Trajectory Fitting, §3.4 Examples 1–2 | [`MotionPrimitives.lean`](Papers/arxiv_2303_01631/MotionPrimitives.lean) | `PolyTrajectory`, `MotionPrimitive`, `stochasticRollout`, `stochasticRollout_eq_stateRollout`, `trajectoryFitLoss`, `exists_minimizer_trajectoryFitLoss`, `planningObjective`, `IsRiskBoundedPlan`, `underwaterStep`, `groundVehicleStep`, `groundVehicleTrackingPrimitive`, `integral_underwaterStep_uniform`, `integral_groundVehicleStep_tracking_example2` |
| §2.1 Notations (grevlex moments), §3.1 Risk Contours (Theorem 1) | [`RiskContour.lean`](Papers/arxiv_2303_01631/RiskContour.lean) | `evalObstaclePoly`, `obstacleSet`, `riskContour`, `innerRiskContour`, `cantelli_measureReal_nonneg_le`, `innerRiskContour_subset_riskContour`, `jointRiskContour`, `jointInnerRiskContour`, `jointCollision_measureReal_le`, `firstMomentPoly`, `secondMomentPoly`, `grevlexMomentOrder`, `momentSequenceOfOrder` |
| §3.6 Single-Cycle & $N$-Cycle Risk Bounds, Risk Allocation | [`RiskBounds.lean`](Papers/arxiv_2303_01631/RiskBounds.lean) | `singleCycle_collision_prob_le`, `singleCycle_product_collision_prob_le`, `multiCycle_tube_containment_ge_of_cond`, `multiCycle_tube_containment_ge_of_indep`, `multiCycle_collision_prob_le`, `riskAllocation_bound`, `multiCycle_collision_prob_le_of_riskAllocation` |
| §3.2 Tube Verification (Theorem 2), §4.2 Quadratic Outer Approximation | [`TubeVerification.lean`](Papers/arxiv_2303_01631/TubeVerification.lean) | `quadForm`, `ellipsoidTube`, `tubeSubstHom`, `eval_tubeSubstHom`, `IsSOSTubeCertificate`, `IsBoundedDegreeSOSTubeCertificate`, `ellipsoidTube_subset_innerRiskContour_of_sos`, `ellipsoidTube_subset_riskContour_of_sos`, `IsJointSOSTubeCertificate`, `ellipsoidTube_subset_jointRiskContour_of_sos`, `ellipsoidTube_subset_innerRiskContour_of_outerQuad` |
| §3.4 Tube Construction (Sampling, Binary Search, Analytical Cantelli) | [`TubeConstruction.lean`](Papers/arxiv_2303_01631/TubeConstruction.lean) | `parametricTube`, `discTube`, `discTube_eq_ellipsoidTube`, `IsTubeContainmentValid`, `IsDiscTubeContainmentValid`, `IsEmpiricalTubeFeasible`, `tubeBinarySearchStep`, `tubeBinarySearchIter`, `discTube_binarySearch_converges`, `tubeDeviationRV`, `isTubeContainmentValid_of_cantelli`, `isDiscTubeContainmentValid_of_moments` |
| §3.5 Online Execution (Pruning, Binary Search, Ranking), §3.6 Algorithm 1 | [`OnlinePlanning.lean`](Papers/arxiv_2303_01631/OnlinePlanning.lean) | `PrimitiveLibrary`, `selectBestFeasiblePrimitive`, `distantObstacle_subset_riskContour`, `distantBallObstacle_safe`, `distantBallObstacle_of_center_dist`, `jointSafety_of_near_and_distant`, `orderedPrimitiveSearch`, `onlineCycle_sos_collision_prob_le`, `algorithm1_closedLoop_soundness`, `algorithm1_onlineSelection_soundness` |
| §3.6 Offline-to-Online Pipeline Composition (Algorithm 1) | [`AlgorithmComposition.lean`](Papers/arxiv_2303_01631/AlgorithmComposition.lean) | `algorithm1_offlineToOnline_soundness_of_valid`, `algorithm1_offlineToOnline_soundness`, `algorithm1_offlineDiscToOnline_soundness`, `algorithm1_offlineDiscToOnline_soundness_of_div` |
| §4.1 Underwater Robot in Clustered Environment | [`UnderwaterExperiment.lean`](Papers/arxiv_2303_01631/UnderwaterExperiment.lean) | `uniform34Measure`, `integral_uniform34_pow`, `underwaterClusterObstacle`, `underwaterGoalRegion`, `piecewiseLinearPoint`, `pathTrackingCost`, `underwaterClusterObstacle_riskContour_of_dist_sq_ge`, `exp1_risk_numbers`, `exp1_underwater_endToEnd_witness` |
| §4.2 Ground Vehicle Changing Lanes | [`VehicleExperiment.lean`](Papers/arxiv_2303_01631/VehicleExperiment.lean) | `laneVehicleObstacle`, `laneVehicleOuterQuad`, `laneVehicleOuterQuad_subset_riskContour`, `laneChangeCost`, `laneChangeCostPaper`, `laneChangeCost_goal_lt_tilted`, `exp2_risk_numbers`, `exp2_groundVehicle_endToEnd_witness` |
| Compiled-Source Counterexamples & Repaired Witnesses | [`ErrataWitnesses.lean`](Papers/arxiv_2303_01631/ErrataWitnesses.lean) | `erratum1_sos_sign_witness`, `erratum2_disc_exponent_witness`, `erratum3_multicycle_factor_N_witness`, `erratum4_multiobstacle_missing_factor_M`, `erratum5_multicycle_unconditional_tube_counterexample` |
