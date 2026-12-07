# Intermittent Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit Transfers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 5, Equation (15) (specifically subequation (15b)), Assumption 5, and Theorem 6 (noting `main.tex` shares the `[theorem]` counter across all theorem-like environments), lines 483–525 of `main.tex` (`arXiv:2304.08684v1`)**:
   - **Note**: In Section 5 of `arXiv:2304.08684v1`, the text immediately preceding Equation (15) (`main.tex:487-488`) states that establishing the minimum inter-event time (MIET) of the off-period $[t_i^{\mathrm{off}}, t_{i+1}^{\mathrm{on}})$ requires $\Xi_{\mathrm{on}}(x(t_i^{\mathrm{off}})) \ge c$ ($c > 0$) at the filter-off time $t_i^{\mathrm{off}}$. However, Equation (15) (`main.tex:489-494`) defines
     $$t_i^{\mathrm{off}} = \min \{ t \ge t_i^{\mathrm{on}} \mid \Xi_{\mathrm{off}}(x(t)) \le 0 \}, \qquad \Xi_{\mathrm{off}}(x) = \Xi_{\mathrm{on}}(x) - c.$$
     Under $\Xi_{\mathrm{off}}(x) = \Xi_{\mathrm{on}}(x) - c$, the condition $\Xi_{\mathrm{off}}(x(t)) \le 0$ is equivalent to $\Xi_{\mathrm{on}}(x(t)) \le c$ rather than $\Xi_{\mathrm{on}}(x(t)) \ge c$. Consequently:
     1. In Assumption 5 (`main.tex:502-509`), the inequality $\mathcal{L}_f h(x, k_{\mathrm{nom}}(x)) - \lVert D h(x) \rVert \bar{d} \ge -\alpha(h(x)) + c$ for $h(x) \ge \bar{h}$ yields $\Xi_{\mathrm{on}}(x) \ge c$, which satisfies $c - \Xi_{\mathrm{on}}(x) \le 0$ rather than $\Xi_{\mathrm{on}}(x) - c \le 0$. Starting from a safe state with $\Xi_{\mathrm{on}}(x(t_0^{\mathrm{on}})) > c$, the safety-promoting filter drives $h$ and $\Xi_{\mathrm{on}}$ upward so $\Xi_{\mathrm{off}}(x(t)) > 0$ for all $t \ge t_0^{\mathrm{on}}$, and $t_0^{\mathrm{off}}$ never occurs.
     2. At any filter-on event $t_i^{\mathrm{on}}$ ($i \ge 1$) triggered by Equation (14) ($\Xi_{\mathrm{on}}(x(t_i^{\mathrm{on}})) \le 0 < c$), $\Xi_{\mathrm{off}}(x(t_i^{\mathrm{on}})) \le -c < 0$, so the literal off-trigger fires immediately at $t_i^{\mathrm{off}} = t_i^{\mathrm{on}}$ with $\Xi_{\mathrm{on}}(x(t_i^{\mathrm{off}})) \le 0 < c$, causing Zeno accumulation $t_{i+1}^{\mathrm{on}} = t_i^{\mathrm{off}} = t_1^{\mathrm{on}}$ and zero off-period MIET.
   - **Formal counterexamples**: Verified in [`IntermittentFilterCounterexamples.lean`](Papers/arxiv_2304_08684/IntermittentFilterCounterexamples.lean) under standard Lean axioms on `EuclideanSpace ℝ (Fin 1)` with `erratumFlow` ($f(x, u) = e_0 + u$), `erratumBarrier` ($h(x) = 1 - \langle e_0, x \rangle$), $\bar{d} = 0$, $\alpha(r) = r$, `erratumNomControl` ($k_{\mathrm{nom}}(x) = 0$), $b = 1$, $c = 1$, $\bar{h} = 2$, and the unique safety-promoting QP filter `erratumFilter` ($k(x) = -2e_0$), where every standing and local hypothesis of Theorem 6 holds:
     1. `Papers.arxiv_2304_08684.literalFilterOffTrigger_nonexistence_counterexample`: starting at $x(0) = -2 e_0 \in \mathcal{C}$ ($h(x(0)) = 3$), the closed-loop trajectory $x(t) = (-2 - t)e_0$ satisfies $\Xi_{\mathrm{off}}(x(t)) = 1 + t > 0$ for all $t \ge 0$, so no $t_0^{\mathrm{off}}$ exists.
     2. `Papers.arxiv_2304_08684.literalFilterOffTrigger_counterexample`: starting at $x(0) = -e_0 \in \mathcal{C}$ ($h(x(0)) = 2$), the trajectory $x(t) = (t - 1)e_0$ yields an exact infinite-switch `IsLiteralEventTriggeredIntermittentTrajectory` with $t_i^{\mathrm{on}} = t_i^{\mathrm{off}} = 1$ for all $i \ge 1$, exhibiting zero off-period MIET, Zeno accumulation ($\neg \lim_{i\to\infty} t_i^{\mathrm{off}} = \infty$ and $\neg \lim_{i\to\infty} t_i^{\mathrm{on}} = \infty$), and $\Xi_{\mathrm{on}}(x(t_1^{\mathrm{off}})) = 0 < 1 = c$.
   - **Amended formalization**: Replacing $\Xi_{\mathrm{off}}(x)$ with `filterOffTriggerFn` ($\Xi_{\mathrm{off}}^{\mathrm{rep}}(x) = c - \Xi_{\mathrm{on}}(x)$), Theorem 6 (`main.tex:513-525`) holds in full in [`IntermittentFilter.lean`](Papers/arxiv_2304_08684/IntermittentFilter.lean) (`exists_filterOffTrigger_of_bufferedFilter`, `exists_filterOffTrigger_of_lipschitz`, `intermittentSafetyFilter_miet_and_safety`, and `intermittentSafetyFilter_of_minimizer`), and `Papers.arxiv_2304_08684.repairedFilterOffTrigger_witness` verifies the resulting periodic switching trajectory on the same 1D system with uniform off-period MIET $\tau = 1$, divergent switching times, and global invariance of $\mathcal{C}$.
2. **Section 4, Equation (13), Proposition 2, and Remark 3, lines 414–440 of `main.tex` (`arXiv:2304.08684v1`)**:
   - In `IsSecondImpulseTrigger` ([`SafetyManeuvers.lean`](Papers/arxiv_2304_08684/SafetyManeuvers.lean)), the dwell threshold $t \ge t_{i+1} + \tau_{\mathrm{p}}(h(x(t_{i+1})))$ evaluates $\tau_{\mathrm{p}}$ at the post-jump state $x(t_{i+1})$ matching Equation (13) (`main.tex:426`) rather than the prose index typo $x(t_i)$ at `main.tex:422` (just as `main.tex:416` writes $t_k$ for $t_{i+1}$), and enforces $t \ge t_{i+1}$ so jump times remain monotone. As $\tau_{\mathrm{p}}(h(x))$ models an expected inter-event duration, `IsSecondImpulseTrigger.of_eq_min` and `IsSecondImpulseTrigger.eq_min_of_triggers` include the standing nonnegativity condition $0 \le \tau_{\mathrm{p}}(h(x(t_{i+1})))$, under which $t_{i+2} = \min\{t_{i+2}^{\mathrm{safe}}, t_{i+2}^\tau\} \ge t_{i+1}$, yielding the two-step MIET $\tau \le t_{2k+2} - t_{2k}$ (`impulsiveSafetyManeuver_safety_and_nonZeno`). When a positive lower bound $\tau_{\min} \le \tau_{\mathrm{p}}(r)$ holds on $r \ge 0$, every single inter-event interval satisfies $\min(\tau, \tau_{\min}) \le t_{i+1} - t_i$ (`impulsiveSafetyManeuver_singleStep_miet`).
3. **Section 3.3 Satellite Orbital-Radius Safety Case Study, lines 341–362 of `main.tex` (`arXiv:2304.08684v1`)**:
   - Section 3.3 describes the 3D Newton two-body satellite dynamics (`main.tex:344`), impulsive velocity jumps (`main.tex:352`), and orbital-radius annulus barrier $h(\vec{r}, \vec{v}) = (0.4 R)^2 - (\lVert \vec{r} \rVert - 2R)^2$ (`main.tex:358`), while sketching an orbit-transfer safeguarding controller in prose and omitting its explicit analytical formula (`main.tex:360`) in favor of numerical simulations (`main.tex:362`). Moreover, `satelliteBarrier` constrains only orbital radius $1.6R \le \lVert \vec{r} \rVert \le 2.4R$ and leaves velocity $\vec{v}$ unconstrained, so `satelliteFlow` is unbounded on the unconstrained safe set. Accordingly, [`SatelliteApplication.lean`](Papers/arxiv_2304_08684/SatelliteApplication.lean) supplies the explicit analytic radial velocity-resetting safeguarding controller `satelliteRadialController`, proves `satelliteTriggerFn_lipschitzOn_boundedSafeSet` on `satelliteBoundedSafeSet R Vmax`, and establishes `satellite_orbital_safety_and_miet` under an active-arc velocity cap $\lVert \vec{v} \rVert \le V_{\max}$.
4. **Section 2, Equation (6), lines 253–255 of `main.tex` (`arXiv:2304.08684v1`)**:
   - Equation (6) (`main.tex:254`) omits `\min` in the displayed formula $t_{j+1} = \{t \ge t_j \mid \Xi(x(t)) \le 0\}$; matching Equations (11a), (13), (14a), and (15a), `IsEventTrigger` ([`Preliminaries.lean`](Papers/arxiv_2304_08684/Preliminaries.lean)) formalizes the intended minimum (`IsLeast`).

## Source & Attribution

- **Title**: *Intermittent Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit Transfers*
- **Author(s)**: Pio Ong, Aaron D. Ames
- **Copyright**: Copyright © 2023 Pio Ong, Aaron D. Ames (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08684 (`arXiv:2304.08684v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This formalization covers the mathematical definitions, control designs, theorems, propositions,
and remarks of Ong and Ames (`arXiv:2304.08684v1`) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry` (note that
`main.tex` shares the `[theorem]` counter across all theorem-like environments, yielding
Proposition 1, Proposition 2, Remark 3, Remark 4, Assumption 5, and Theorem 6; Remark 4 at
`main.tex:442-447` and Section 6 at `main.tex:534-537` are prose commentary with no additional
formal claims):

1. **Concrete witnesses & empirical simulations**:
   - The Monte Carlo and eighth-order asteroid gravity harmonic numerical plots (Figures 1–4,
     `main.tex:159-164,364-369,394-399,452-457`) are empirical simulations.
   - [`SatelliteWitness.lean`](Papers/arxiv_2304_08684/SatelliteWitness.lean) provides concrete 3D
     witnesses (`satellite_circularOrbit_witness` and the nonzero-disturbance periodic
     thruster-firing `N = ⊤` witness `satellite_periodicImpulsive_witness`), [`ImpulsiveSafety.lean`](Papers/arxiv_2304_08684/ImpulsiveSafety.lean)
     provides the sharp 2D planar witness `greedyImpulsive_nonvacuity_witness`,
     [`SafetyManeuverWitness.lean`](Papers/arxiv_2304_08684/SafetyManeuverWitness.lean) provides
     the 2D planar maneuver witnesses (`witnessManeuver_safety_and_nonZeno`,
     `witnessPrematureManeuver_safety_and_nonZeno`), and
     [`IntermittentFilterCounterexamples.lean`](Papers/arxiv_2304_08684/IntermittentFilterCounterexamples.lean)
     provides the 1D counterexamples and sign-repaired periodic witness (`repairedFilterOffTrigger_witness`).

2. **Section-to-module mapping**:
   - [`Preliminaries.lean`](Papers/arxiv_2304_08684/Preliminaries.lean) (Section 2): Regular-value safe-set interior
     (`interior_safeSet_eq_of_regular`) and frontier (`frontier_safeSet_eq_of_regular`) equalities
     (Equation (2)); closed-loop disturbed trajectories `IsControlledTrajectory` and forward
     invariance (`mem_safeSet_of_isControlledTrajectory`); minimum-norm Euclidean QP safety filter
     `euclideanSafetyFilter`, feasibility (`euclideanSafetyFilter_cbfCondition`), optimality
     (`euclideanSafetyFilter_minimizer`), and uniqueness (`eq_euclideanSafetyFilter_of_minimizer`)
     for Equation (4); intermittent switched trajectories `IsIntermittentTrajectory` with phase
     covering (`IsIntermittentTrajectory.exists_phase_mem`) for Equation (5);
     event-trigger times `IsEventTrigger` (Equation (6)); impulsive flow/jump arcs
     `IsImpulsiveArc` (Equation (7)); and sample-and-hold impulsive lifting
     (`sampleAndHoldFlow`, `sampleAndHoldJump`, `isImpulsiveArc_sampleAndHold`).
   - [`ImpulsiveSafety.lean`](Papers/arxiv_2304_08684/ImpulsiveSafety.lean) (Sections 3.1–3.2): Safeguarding impulsive
     controllers `IsSafeguardingController` (Equations (8) and (10));
     greedy trigger functional `greedyTriggerFn` and greedy impulsive trajectories
     `IsGreedyImpulsiveTrajectory` (Equation (11)); Proposition 1
     (`eventTriggeredImpulsiveSafety`, `eventTriggeredImpulsiveSafety_of_differentiable`,
     `eventTriggeredImpulsiveSafety_of_preJump`, `eventTriggeredImpulsiveSafety_of_contDiffOn`);
     and sharp nonzero-disturbance non-vacuity witness (`greedyImpulsive_nonvacuity_witness`).
   - [`SatelliteApplication.lean`](Papers/arxiv_2304_08684/SatelliteApplication.lean) (Section 3.3): 3D Newton two-body
     satellite system (`satelliteBarrier`, `satelliteFlow`, `satelliteJump`,
     `satelliteRadialController`, `satelliteRadialController_isSafeguarding`,
     `satelliteBoundedSafeSet`, `satelliteFlow_norm_le_on_boundedSafeSet`,
     `satelliteTriggerFn_lipschitzOn_boundedSafeSet`, `satellite_orbital_safety_and_miet`).
   - [`SatelliteWitness.lean`](Papers/arxiv_2304_08684/SatelliteWitness.lean) (Section 3.3 witnesses): 3D circular Kepler
     orbit witness (`satellite_circularOrbit_witness`) and nontrivial `N = ⊤`, nonzero-disturbance
     periodic thruster-firing witness (`satellite_periodicImpulsive_witness`).
   - [`SafetyManeuvers.lean`](Papers/arxiv_2304_08684/SafetyManeuvers.lean) (Section 4): Predicted inter-event rate
     `predictedInterEventRate`, maneuver trigger `maneuverTriggerFn`, two-step average derivative
     (`hasDerivAt_predictedAvgInterEventTime`, `strictMonoOn_predictedAvgInterEventTime`), second
     impulse trigger `IsSecondImpulseTrigger` (Equation (13)), alternating safety
     maneuver trajectories `IsSafetyManeuverTrajectory`, Proposition 2
     (`impulsiveSafetyManeuver_safety_and_nonZeno`, `impulsiveSafetyManeuver_safety_and_nonZeno_of_preJump`,
     `impulsiveSafetyManeuver_singleStep_miet`), and Remark 3 (`twoStepAvgInterEvent_ge`,
     `twoStepAvgInterEvent_strict_lt`, `predictedAvgInterEventTime_strict_gt_of_pos_maneuverTriggerFn`).
   - [`SafetyManeuverWitness.lean`](Papers/arxiv_2304_08684/SafetyManeuverWitness.lean) (Section 4 witnesses): Concrete 2D
     planar safety maneuver witnesses (`witnessManeuverFlow`, `witnessManeuverBarrier`,
     `witnessManeuverTauP`, `witnessManeuver_safety_and_nonZeno`,
     `witnessPrematureManeuver_safety_and_nonZeno`).
   - [`IntermittentFilter.lean`](Papers/arxiv_2304_08684/IntermittentFilter.lean) (Section 5): Filter triggers
     `filterOnTriggerFn` (Equation (14)), `literalFilterOffTriggerFn`, and
     `filterOffTriggerFn` (Equation (15)); safety-promoting QP filter
     (`IsSafetyPromotingControl`, `IsSafetyPromotingMinimizer`, `safetyPromotingFilter`,
     `safetyPromotingFilter_buffered`, `safetyPromotingFilter_minimizer`,
     `eq_safetyPromotingFilter_of_minimizer`) for Equation (16); `NominalSafetyAssumption`
     (Assumption 5); and Theorem 6 (`exists_filterOffTrigger_of_bufferedFilter`,
     `exists_filterOffTrigger_of_lipschitz`, `intermittentSafetyFilter_miet_and_safety`,
     `intermittentSafetyFilter_of_minimizer`).
   - [`IntermittentFilterCounterexamples.lean`](Papers/arxiv_2304_08684/IntermittentFilterCounterexamples.lean) (Section 5
     formalization notes & witness): Shared 1D system (`erratumUnitVec`, `erratumBarrier`, `erratumFlow`,
     `erratumNomControl`, `erratumFilter`), literal filter-off trigger counterexamples
     (`literalFilterOffTrigger_nonexistence_counterexample`, `literalFilterOffTrigger_counterexample`),
     and sign-repaired periodic witness (`repairedFilterOffTrigger_witness`).
