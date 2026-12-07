# Formalization of `arXiv:2309.06718v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yujie Wang and Xiangru Xu, *Immersion and Invariance-based Disturbance Observer and Its Application to Safe Control* (`arXiv:2309.06718v2`). All definitions, theorems, lemmas, propositions, examples, and witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external megatheorems.

## Formalization Notes

These notes document two numerical statement discrepancies found while formalizing Section V of Yujie Wang and Xiangru Xu, *Immersion and Invariance-based Disturbance Observer and Its Application to Safe Control*, `main.tex` (`arXiv:2309.06718v2`). All analytical bounds in the examples are verified on canonical Euclidean spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 1 Disturbance Amplitude Bound (Section V, Example 1, eq. (41), line 610)

- **Source statement (`main.tex`, `arXiv:2309.06718v2`, line 610)**: For the scalar multi-harmonic disturbance
  $$w(t) = 5\sin(t) + 2\cos(2t) + 4\sin(3t) + 3\cos(4t),$$
  the text states that Assumption 1 (`SatisfiesDisturbanceBound`) holds with $\omega_0 = 8$ and $\omega_1 = 26$.
- **Counterexample (`DisturbanceBenchmarks.lean`)**: While the one-sided upper bound $w(t) \le 8$ holds globally (`example1_disturbance_le_8`), at $t_0 = \frac{7\pi}{4} \ge 0$ one has $\sin(7\pi/4) = -\frac{\sqrt{2}}{2}$, giving
  $$w\!\left(\frac{7\pi}{4}\right) = -\frac{9\sqrt{2}}{2} - 3 \approx -9.364 < -9.$$
  Consequently $|w(7\pi/4)| > 9 > 8$, so $\omega_0 = 8$ does not bound $\|w(t)\|_2$ (`exDisturbanceScalar_seven_pi_div_four`, `example1_disturbance_not_bounded_by_8`). Writing $w(t) = P(\sin t)$ with $P(s) = 24s^4 - 16s^3 - 28s^2 + 17s + 5$ yields the proved global enclosure $-\frac{79}{8} \le w(t) \le 8$ (`exDisturbanceScalar_bounds`, via SOS decompositions with strictly positive remainders $\frac{13}{64}$ and $\frac{71}{240}$; the actual global range is approximately $[-9.37, 7.36]$), and any valid constants satisfy $\omega_0 > 9$ and $\omega_1 > 25$ (`example1_disturbance_omega0_gt_9`, `example1_disturbance_omega1_gt_25`).
- **Amended bound (`DisturbanceBenchmarks.lean`, `PlanarExample.lean`)**: The smallest valid integer constants in Assumption 1 for `ex1Disturbance` are $\omega_0 = 10$ and $\omega_1 = 26$ (`satisfiesDisturbanceBound_ex1Disturbance`). This updated $\omega_0$ leaves every stability, parameter, feasibility, and invariance conclusion in Example 1 intact (`ex1_iidob_globallyUUB`, `ex1_tracking_globallyUUB`, `ex1_exists_joint_initial_states`).

### 2. Example 2 Force-Disturbance Amplitude Bound (Section V, Example 2, eq. (42), line 656)

- **Source statement (`main.tex`, `arXiv:2309.06718v2`, line 656)**: For the two-channel manipulator force disturbance $F_d(t) = [w(t), w(t)]^\top \in \mathbb{R}^2$ with the same $w(t)$, the text states that Assumption 1 holds with $\omega_0 = 11$ and $\omega_1 = 37$.
- **Counterexample (`DisturbanceBenchmarks.lean`)**: At $t_0 = \frac{7\pi}{4} \ge 0$, the Euclidean norm satisfies
  $$\bigl\|F_d\!\left(\tfrac{7\pi}{4}\right)\bigr\|_2 = \sqrt{2}\,\left|w\!\left(\tfrac{7\pi}{4}\right)\right| = 9 + 3\sqrt{2} \approx 13.243 > 13 > 11.$$
  Hence `ex2Disturbance` violates `SatisfiesDisturbanceBound ex2Disturbance 11 37` (`example2_disturbance_not_bounded_by_11`), and any valid constants must satisfy $\omega_0 > 13$ and $\omega_1 > 36$ (`example2_disturbance_omega0_gt_13`, `example2_disturbance_omega1_gt_36`).
- **Amended bound (`DisturbanceBenchmarks.lean`, `ManipulatorExample.lean`)**: Since $\|F_d(t)\|_2 \le \frac{79\sqrt{2}}{8} < 14$ and $\|\dot{F}_d(t)\|_2 \le 26\sqrt{2} < 37$ globally for all $t \ge 0$, the smallest valid integer constants in Assumption 1 for `ex2Disturbance` are $\omega_0 = 14$ and $\omega_1 = 37$ (`satisfiesDisturbanceBound_ex2Disturbance`). Using $(\omega_0, \omega_1) = (14, 37)$, all IIDOB stability and initial-state conditions of Example 2 hold (`ex2_iidob_globallyUUB`, `ex2_exists_joint_initial_states` for $\eta \ge 1000$).

## Source & Attribution

- **Title**: *Immersion and Invariance-based Disturbance Observer and Its Application to Safe Control*
- **Author(s)**: Yujie Wang, Xiangru Xu
- **Copyright**: Copyright © 2023 Yujie Wang, Xiangru Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06718 (`arXiv:2309.06718v2`); 10.1109/TAC.2024.3416323
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carrier reuse**: Continuous-time state/input trajectories, Euclidean $2$-norms, Frobenius matrix norms, gradients (`gradient`), Moore–Penrose pseudoinverses (`Matrix.pinv`), Lie derivatives (`Dynamics.lieDeriv`, `Dynamics.iteratedLieDeriv`), Grönwall/Lyapunov exponential comparison (`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg`, `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`), parametric integral differentiation, and Hadamard coordinate decompositions reuse canonical `Mathlib`, `TauCeti`, and `PaperLib` definitions directly.
- **Simulation benchmarks and Section V notes**: Numerical ODE integration plots in Figures 1–3 are simulation figures; analytically, the formalization verifies all model properties, parameter inequalities, universal CBF-QP feasibility, joint initial-state satisfiability, and an explicit global closed-loop trajectory witness on $[0, \infty)$ (`exists_inhabited_iidobCBFQP_closedLoop_trajectory`) (see `## Formalization Notes` for the Section V disturbance-bound notes on `arXiv:2309.06718v2`).

## Source-to-Module Mapping

| Paper Section / Result (`main.tex`, `arXiv:2309.06718v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. I–II.A: Notation, control-affine systems, safe sets, nominal relative-degree-1 CBF (eq. (1)), classical Chen DOB (eqs. (3)–(5)) | `Papers.arxiv_2309_06718.Basic` | `matMulVec`, `jacobianMat`, `gradient`, `safeSet`, `IsNominalCBF`, `mem_safeSet_of_nominalCBF`, `chenDOBEstimate`, `hasDerivWithinAt_chenDOBError` |
| Sec. II.B: Vector IRD/DRD, $r_I, r_D$, uniform lower relative degree, Remark 1, Assumption 1, global UUB | `Papers.arxiv_2309_06718.Basic` | `HasVectorIRDAt`, `HasVectorDRDAt`, `minVecRelDeg`, `HasUniformLowerRelDeg`, `SatisfiesDisturbanceBound`, `IsGloballyUUB`, `IsUltimatelyBounded` |
| Sec. III: Augmented plant (eq. (7)), $\mathcal{M}(t)$, $\psi(x,u)$ (eq. (12)), ideal PDE DOB (eq. (13)), Hadamard factorization (eq. (14)), $\beta$ & Remark 4 Leibniz rule (eqs. (16c), (18), (19)) | `Papers.arxiv_2309_06718.ObserverBasic` | `IsAugmentedPlantTrajectory`, `immersionManifold`, `iidobPsi`, `idealPDEDOB_globallyUUB`, `canonicalHadamardDelta`, `iidobBeta`, `iidobBetaJacX_eq_diagonal`, `iidobBetaJacXHat_apply_eq_integral` |
| Sec. III: Coupled IIDOB (eq. (16)), Theorem 1, Remark 3, Remark 5, eq. (28) | `Papers.arxiv_2309_06718.Observer` | `ValidIIDOBParams`, `IsIIDOBTrajectory`, `one_lt_r_of_isIIDOBTrajectory`, `iidob_disturbanceEstError_globallyUUB`, `iidob_canonical_globallyUUB`, `exists_eta_iidob_ultimateBound_lt` |
| Sec. III: Smooth right inverse, tracking law (eq. (29)), Proposition 1, Remark 6 | `Papers.arxiv_2309_06718.Tracking` | `Matrix.pinv`, `isSmoothRightInverse_pinv`, `IsBoundedReference`, `iidob_trackingError_globallyUUB`, `iidob_tracking_canonical_globallyUUB`, `exists_nondegenerate_iidob_tracking_system`, `IsDynamicSurfaceFilter`, `dynamicSurfaceFiltered` |
| Sec. IV: Modified filter (eq. (30)), Lemma 1, ECBF hierarchy (eq. (36)) | `Papers.arxiv_2309_06718.FilterAndECBF` | `IsIIDOBFilterTrajectory`, `exists_isIIDOBFilterTrajectory`, `norm_filteringError_le_varpiF`, `ecbfHierarchy`, `hasDerivWithinAt_ecbfHierarchy_comp`, `iidobAugmentedBarrier` |
| Sec. IV: Theorem 2, convex IIDOB-CBF-QP closed-form solution (eq. (40)) | `Papers.arxiv_2309_06718.SafeControl` | `iidobCBFPsi0`, `iidobCBFPsi1`, `iidobCBFInputSet`, `safeSet_forward_invariant_of_iidobCBF`, `iidobCBFQPControl`, `convex_iidobCBFInputSet`, `norm_sub_iidobCBFQPControl_sq_le`, `locallyLipschitzOn_iidobCBFQPControl`, `safeSet_forward_invariant_of_iidobCBFQP` |
| Sec. V: Multi-harmonic disturbance $w(t)$, $F_d(t)$, Assumption 1 sharpness & Example 1–2 disturbance bounds (lines 610, 656) | `Papers.arxiv_2309_06718.DisturbanceBenchmarks` | `exDisturbanceScalar`, `ex1Disturbance`, `ex2Disturbance`, `exDisturbanceScalar_bounds`, `deriv_exDisturbanceScalar_sq_le`, `example1_disturbance_not_bounded_by_8`, `example2_disturbance_not_bounded_by_11`, `satisfiesDisturbanceBound_ex1Disturbance`, `satisfiesDisturbanceBound_ex2Disturbance` |
| Sec. V, Example 1: Planar nonlinear benchmark (eq. (41)) | `Papers.arxiv_2309_06718.PlanarExample` | `ex1Drift`, `ex1InputMat`, `ex1DistMat`, `ex1Ref`, `ex1Barrier1`, `ex1Barrier2`, `ex1_validIIDOBParams`, `ex1_iidob_globallyUUB`, `ex1_tracking_globallyUUB`, `ex1_cbfqp_feasible_barrier1`, `ex1_cbfqp_feasible_barrier2`, `ex1_exists_joint_initial_states` |
| Sec. IV–V: End-to-end closed-loop IIDOB-CBF-QP trajectory witness | `Papers.arxiv_2309_06718.ClosedLoopWitness` | `exists_inhabited_iidobCBFQP_closedLoop_trajectory` |
| Sec. V, Example 2: Two-link planar manipulator (eq. (42)) | `Papers.arxiv_2309_06718.ManipulatorExample` | `ex2Inertia`, `ex2InertiaInv`, `ex2Coriolis`, `ex2Gravity`, `ex2Jacobian`, `ex2Inertia_det_pos`, `ex2Jacobian_det`, `ex2Jacobian_transpose_not_injective_of_q2_zero`, `hasVectorIRDAt_ex2Barrier`, `hasVectorDRDAt_ex2Barrier`, `not_hasVectorDRDAt_ex2Barrier_zero`, `ex2_validIIDOBParams`, `ex2_iidob_globallyUUB`, `ex2_cbfqp_feasible`, `ex2_exists_joint_initial_states` |
