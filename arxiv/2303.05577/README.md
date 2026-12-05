# Target Defense against Periodically Arriving Intruders (`arXiv:2303.05577`)

Lean 4 formalization of Arman Pourghorban and Dipankar Maity, *"Target Defense against Periodically Arriving Intruders"* (`arXiv:2303.05577v1`, submitted 2023-03-09).

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2303_05577` and are exported by [`Papers/arxiv_2303_05577.lean`](Papers/arxiv_2303_05577/):

- [`Papers/arxiv_2303_05577/Defs.lean`](Papers/arxiv_2303_05577/Defs.lean): Game parameters (`GameParams`), standing parametric assumptions (`GameParams.StandingAssumptions`, `eq:Asm`), planar geometric regions (`targetRegion`, `targetBoundary`, `targetSensingRegion`, `tsrBoundary`, `captureCircle`, `intruderSensingRegion`), Apollonius circle (`apolloniusCenter`, `apolloniusRadius`, `apolloniusDisk`, `apolloniusCircle`, `NonAnticipative`, `ApolloniusCaptureProperty`, `eq:AC`), engagement surface (`OnEngagementSurface`, `engagementSurface`, `eq:engagementSurface`), maximum angular separation (`engRadius`, `engPhi`, `thetaMax`, `Maxanglesep`), capturable set (`capturableSet`), capture location (`apolloniusCenterAngle`, `captureLocation`, `eq:thetaC`, `eq:captureLocation`), and full-information capture duration (`captureDurationExact`).
- [`Papers/arxiv_2303_05577/Geometry.lean`](Papers/arxiv_2303_05577/Geometry.lean): Apollonius disk/circle travel-time characterization (`mem_apolloniusDisk_iff`, `mem_apolloniusCircle_iff`, `mem_openBall_apollonius_iff`), engagement surface feasibility and invariants (`onEngagementSurface_range_iff`, `norm_apolloniusCenter_eq_of_onEngagementSurface`, `captureLocation_mem_captureCircle`, `openBall_apollonius_subset_targetSensingRegion`, `capture_on_engagementSurface_guarantees_nonEscape`), law-of-cosines reachability (`dist_polarPoint_engagementPoint_le_iff`, `angularDist_le_thetaMax_of_dist_le`), rotational and reflection symmetry of $\Omega_{\rm cap}$ (`rem:OmegaD`), center and near-center capturability (`firstIntruder_engagement_and_capture`, `exists_onEngagementSurface_reachable_of_norm_le`), exact capture duration identity (`dist_captureLocation_engagementPoint_eq`), and concrete discrepancy witnesses.
- [`Papers/arxiv_2303_05577/Strategies.lean`](Papers/arxiv_2303_05577/Strategies.lean): Initial arrival non-detection (`rhoA_le_dist_of_norm_le_captureRadius`), engagement optimization (`engagementFeasible`, `engagementTimes`, `earliestEngagementTime`, `eq:optimization`), weighted distance priority strategies (*Earliest Breach*, *Nearest Agent*, *Weighted Distance*, Algorithms 1–2), Section IV Remark 1 fallback-mode coincidence (`weightedTarget_eq_none_of_not_capturable`), and strategy selection witnesses.
- [`Papers/arxiv_2303_05577/OrbitModel.lean`](Papers/arxiv_2303_05577/OrbitModel.lean): Discrete radial orbit decomposition (`numOrbits`, `orbitRadius`), uniform arrival angle measure on $(-\pi, \pi]$ (`uniformAngleMeasure`, `uniformAngleMeasure_real_angularDist_le`, `uniformAngleMeasure_real_capturableSet`), orbit and inward step capture probabilities (`pOmega`, `ellSteps`, `stepCaptureProbExact`), survival identity (`tauAvg_eq_tauStar_add_sum_survival`), and Lemma `lem:tauAvg` (`integral_tauEng_le_tauAvg_of_tail_le`, `integral_tauEng_le_tauAvg_of_markov`).
- [`Papers/arxiv_2303_05577/LowerBounds.lean`](Papers/arxiv_2303_05577/LowerBounds.lean): Lemma `lem:lowerBound` establishing both the finite-$n$ expectation lower bound `eq:cn` via Jensen's inequality (`captureFraction_eq_cn_lower`) and the asymptotic $\liminf$ lower bound `centerlowbound` (`asymptoticLowerBound_le_liminf`, `asymptoticLowerBound_le_liminf_of_captureDuration`), together with joint non-vacuity witnesses on `stdSimParams` ($r_{\rm T} = 4, \rho_{\rm A} = 1, \rho_{\rm T} = 5, \nu = 3/4, T = 2$).

## Scope

- Every theorem in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- The closed-loop full-information Apollonius capture guarantee cited from Dorothy–Maity–Shishika–Von Moll (`arXiv:2111.09205`, Lemma `lem:arXiv` in `arXiv:2303.05577v1`) is formalized as an explicit `Prop` hypothesis `ApolloniusCaptureProperty` (`Defs.lean`), requiring a `NonAnticipative` (causal) unit-speed feedback strategy, and is applied in `GameParams.capture_on_engagementSurface_guarantees_nonEscape` (`Geometry.lean`).
- Numerical Monte-Carlo plots and Robotic Operating System (ROS) experiments in Section VI (`main.tex`, lines 959–1019) are empirical simulations outside the scope of formal mathematical theorems; the Section VI simulation parameters `stdSimParams` are formalized and used for concrete non-vacuity and counterexample witnesses.
- See `## Formalization Notes` for mathematical discrepancies identified in the source preprint alongside verified counterexamples, adjusted formulations, and modeling abstractions.

## Formalization Notes

Formalization notes, modeling choices, and mathematical discrepancies identified in Arman Pourghorban and Dipankar Maity, *"Target Defense against Periodically Arriving Intruders"* (`arXiv:2303.05577v1`, source file `main.tex`).

### 1. Sign in Full-Information Capture Duration (Section IV, Remark 1)

- **Source location**: `arXiv:2303.05577v1`, Section IV, Remark 1 (`main.tex`, line 523).
- **Statement in source**: The source writes the full-information capture duration to $\mathbf{x}_p = \mathbf{x}_{\rm C} + \gamma \rho_{\rm A}\hat{\mathbf{u}}(\theta_{\rm C})$ from $\mathbf{x}_{\rm D} = \mathbf{x}_{\rm A} + \rho_{\rm A}\hat{\mathbf{u}}(\theta_{\rm eng})$ as
  $$t_{\rm cap} \triangleq \alpha\rho_{\rm A}\sqrt{1 + \nu^2 + 2\nu\cos(\theta_{\rm eng} - \theta_{\rm C})}.$$
- **Mathematical correction**: Using $\mathbf{x}_{\rm C} = \mathbf{x}_{\rm A} - \beta\rho_{\rm A}\hat{\mathbf{u}}(\theta_{\rm eng})$, $\alpha - \beta = 1$, and $\gamma = \nu\alpha$, the displacement vector is
  $$\mathbf{x}_p - \mathbf{x}_{\rm D} = \alpha\rho_{\rm A}\big(\nu\hat{\mathbf{u}}(\theta_{\rm C}) - \hat{\mathbf{u}}(\theta_{\rm eng})\big),$$
  so the Euclidean travel distance $\|\mathbf{x}_p - \mathbf{x}_{\rm D}\|$ has a minus sign before $2\nu\cos(\theta_{\rm eng} - \theta_{\rm C})$:
  $$\|\mathbf{x}_p - \mathbf{x}_{\rm D}\| = \alpha\rho_{\rm A}\sqrt{1 + \nu^2 - 2\nu\cos(\theta_{\rm eng} - \theta_{\rm C})}.$$
- **Lean formalization & counterexample**:
  - Adjusted formulation: `GameParams.captureDurationExact` (`Papers/arxiv_2303_05577/Defs.lean`) and `GameParams.dist_captureLocation_engagementPoint_eq` (`Papers/arxiv_2303_05577/Geometry.lean`).
  - Counterexample witness: `captureDurationExact_ne_paperFormula_witness` (`Papers/arxiv_2303_05577/Geometry.lean`) evaluates both expressions on the Section VI simulation parameters `stdSimParams` ($r_{\rm T} = 4, \rho_{\rm A} = 1, \rho_{\rm T} = 5, \nu = 3/4, T = 2$) at the genuine engagement-surface configuration $(r_{\rm A} = 9, \theta_{\rm A} = 0, \tau_{\rm eng} = 8/3, \theta_{\rm eng} = 0)$, showing $\theta_{\rm C} = 0$ and $\|\mathbf{x}_p - \mathbf{x}_{\rm D}\| = 4/7 \ne 4$.

### 2. Reversed Weight Labels $w = 0$ and $w = 1$ Between Algorithm 2 and Section VI

- **Source location**: `arXiv:2303.05577v1`, Section IV, Algorithm 2 line 6 (`main.tex`, line 601) vs. Section VI (`main.tex`, lines 964, 971, 1001).
- **Statement in source**: Line 6 of Algorithm 2 defines the priority score
  $$\mathrm{dist}_n \gets w \|\mathbf{x}_{{\rm A},\, n}(t_0)\| + (1 - w)\|\mathbf{x}_{{\rm A},\, n}(t_0) - \mathbf{x}_{\rm D}(t_0)\|,$$
  under which $w = 1$ minimizes $\|\mathbf{x}_{{\rm A},\, n}(t_0)\|$ (*Earliest Breach*) and $w = 0$ minimizes $\|\mathbf{x}_{{\rm A},\, n}(t_0) - \mathbf{x}_{\rm D}(t_0)\|$ (*Nearest Agent*). Section VI (`main.tex`, lines 964, 971, 1001) swaps the labels, identifying $w = 0$ with *Earliest Breach* and $w = 1$ with *Nearest Agent*.
- **Lean formalization & counterexamples**:
  - Formalized definitions: `weightedScore`, `weightedScore_one`, `weightedScore_zero`, `earliestBreachTarget` ($w = 1$), and `nearestAgentTarget` ($w = 0$) in `Papers/arxiv_2303_05577/Strategies.lean`.
  - Counterexample witnesses: `weightedScore_zero_not_earliestBreach` and `weightedScore_one_not_nearestAgent` (`Papers/arxiv_2303_05577/Strategies.lean`) construct explicit planar configurations where $w = 0$ selects the agent farther from the target center and $w = 1$ selects the agent farther from the defender.

### 3. Denominator $2\pi$ vs. $\pi$ in Angular Capture Probabilities (Section V)

- **Source location**: `arXiv:2303.05577v1`, Section V (`main.tex`, lines 693 and 705).
- **Statement in source**: For intruders arriving uniformly on $(-\pi, \pi)$ and capturable when $|\theta_{\rm A} - \theta_{\rm D}| \le \theta_{\max}$, the source writes the orbit capture probability as $\varphi_i / (2\pi)$ (`main.tex`, line 693) and the inward step capture probability as $\theta_{\max}(\tau_{\rm eng}^*, \theta_{\rm eng}^*, r_{\rm T} + 2\gamma\rho_{\rm A} - iT)/(2\pi)$ (`main.tex`, line 705).
- **Mathematical correction**: Because the two-sided angular sector $|\theta_{\rm A} - \theta_{\rm D}| \le \theta_{\max}$ has total arc length $2\theta_{\max}$ for $0 \le \theta_{\max} \le \pi$, its uniform probability on $(-\pi, \pi]$ is $\theta_{\max} / \pi$ (in general, $\min(\theta_{\max}/\pi, 1)$), twice the printed formula.
- **Lean formalization & counterexamples**:
  - Exact measure identity: `uniformAngleMeasure_real_angularDist_le` and `uniformAngleMeasure_real_capturableSet` (`Papers/arxiv_2303_05577/OrbitModel.lean`).
  - Counterexample witnesses: `orbitCapturableProb_lt_uniformAngleMeasure` and `stepCaptureProb_at_pi_ne_one` (`Papers/arxiv_2303_05577/OrbitModel.lean`), showing in particular that at $\theta_{\max}^* = \pi$ the printed expression evaluates to $1/2 \ne 1$.

### 4. First-Intruder Engagement Start Time vs. Capture Completion Time $T_1$

- **Source location**: `arXiv:2303.05577v1`, Section V, proof of Lemma `lem:lowerBound` (`main.tex`, line 822) vs. Section IV (`main.tex`, line 489).
- **Statement in source**: In the proof of Lemma `lem:lowerBound`, `main.tex` line 822 sets $T_1 = \rho_{\rm T}/\nu - \rho_{\rm A}/(1 + \nu)$, which is the time at which the defender reaches the engagement surface to start the full-information phase, rather than the total time $\rho_{\rm T}/\nu + 2\gamma\rho_{\rm A}$ at which the first capture completes (`main.tex`, line 489). The two quantities differ by the full-information capture duration $\rho_{\rm A}/(1 - \nu)$.
- **Lean formalization & witness**:
  - Formalized identities: `GameParams.firstIntruder_engagement_and_capture` (`Papers/arxiv_2303_05577/Geometry.lean`) and `firstEngagementTime_add_maxCaptureDuration` (`Papers/arxiv_2303_05577/LowerBounds.lean`). Both `captureFraction_eq_cn_lower` and `asymptoticLowerBound_le_liminf` are proved for arbitrary $T_1 \in \mathbb{R}$, covering both values.
  - Witness: `firstCaptureTime_ne_printed_T1_witness` (`Papers/arxiv_2303_05577/Geometry.lean`) verifies $128/21 \ne 212/21$ on `stdSimParams`.

### 5. Right-Half-Plane Domain Condition in `Maxanglesep` and $\ell = 0$ Boundary Case

- **Source location**: `arXiv:2303.05577v1`, Section III, Eq. `Maxanglesep` (`main.tex`, lines 370–377) and Section V, Lemma `lem:tauAvg` (`main.tex`, line 877).
- **Details**:
  - In Eq. `Maxanglesep`, $\phi_{\rm eng} = \arcsin(\rho_{\rm A}\sin\theta_{\rm eng} / r_{\rm eng}) \in [-\pi/2, \pi/2]$ gives the polar angle of $\mathbf{x}_{\rm eng}$ relative to $\theta_{\rm A}$ only when the relative horizontal coordinate $r_{\rm A} - \tau_{\rm eng}\nu + \rho_{\rm A}\cos\theta_{\rm eng} \ge 0$. On the engagement surface this holds automatically whenever $\rho_{\rm A}/(1 + \nu) \le r_{\rm T}$ (`GameParams.nonneg_engX_of_onEngagementSurface`), whereas when $r_{\rm T} < \rho_{\rm A}/(1 + \nu)$ the polar angle can leave $[-\pi/2, \pi/2]$ and Eq. `Maxanglesep` can underestimate the maximum reachable angle (`maxanglesep_leftHalfPlane_witness` in `Papers/arxiv_2303_05577/Geometry.lean`).
  - In Lemma `lem:tauAvg`, $\ell = \lceil (2r_{\rm T} + 2\gamma\rho_{\rm A} - \rho_{\rm T}/\nu)/T \rceil$ equals $0$ whenever $2r_{\rm T} + 2\gamma\rho_{\rm A} \le \rho_{\rm T}/\nu$, i.e., when the capture circle already lies inside the guaranteed-capture disk of radius $\rho_{\rm T}/\nu - r_{\rm T}$ (`ellSteps_eq_zero_iff` in `Papers/arxiv_2303_05577/OrbitModel.lean` and `largeRhoTParams_standing_and_ellSteps_zero` in `Papers/arxiv_2303_05577/LowerBounds.lean`). In this boundary case, `tauAvg_eq_tauStar_add_sum_survival` and `integral_tauEng_le_tauAvg_of_markov` explicitly include the guard `ellSteps p = 0 → pOmegaVal = 1`.

### 6. Modeling Abstractions for Lemmas 1–3 (`ApolloniusCaptureProperty`, `OrbitModel`, `LowerBounds`)

- **Lemma 1 (`lem:arXiv`)**: Because Lemma 1 is cited from Dorothy–Maity–Shishika–Von Moll (`arXiv:2111.09205`) without proof in `arXiv:2303.05577v1`, it is formalized as an explicit `Prop` hypothesis `ApolloniusCaptureProperty` (`Papers/arxiv_2303_05577/Defs.lean`) requiring a causal (`NonAnticipative`) unit-speed feedback strategy, rather than as a custom axiom, and is propagated to the conclusion of `GameParams.capture_on_engagementSurface_guarantees_nonEscape` (`Papers/arxiv_2303_05577/Geometry.lean`).
- **Lemmas 2 and 3 (`lem:lowerBound`, `lem:tauAvg`)**: Following the paper's analytical abstraction in Section V (`main.tex`, lines 684–885), `integral_tauEng_le_tauAvg_of_markov` (`Papers/arxiv_2303_05577/OrbitModel.lean`) and `captureFraction_eq_cn_lower` / `asymptoticLowerBound_le_liminf_of_captureDuration` (`Papers/arxiv_2303_05577/LowerBounds.lean`) are proved over abstract probability-space and Markov/process quantities (`q`, `pStep`, `h0 : ellSteps p = 0 → pOmega p q = 1`, `h1 : 1 ≤ ellSteps p → pStep (ellSteps p) = 1`, `K`, `tauEng`, `tauCap`, `Tseq`, together with the finite-$n$ guard `p.T ≤ Tseq n ω` ensuring `arrivalCount p (Tseq n ω) ≥ 1`), rather than constructing the coupled continuous-time multi-intruder stochastic process driven by `earliestBreachTarget` (Algorithm 2) or deriving `q`, `pStep`, and `h1` directly from suprema of `thetaMax`. The underlying geometric and measure-theoretic ingredients are formalized separately (`uniformAngleMeasure_real_capturableSet`, `captureRadius_sub_ellSteps_le`, `exists_onEngagementSurface_reachable_of_norm_le`, `captureDurationExact_ge`, `captureDurationExact_le`), and `stdSimParams_joint_markov_and_lowerBound_witness` (`Papers/arxiv_2303_05577/LowerBounds.lean`) constructs an explicit product Bernoulli probability space `(Fin 7 → Bool, simTrialMeasure)` satisfying all hypotheses of Lemmas 2 and 3 simultaneously.

## Source & Attribution

- **Title**: *Target Defense against Periodically Arriving Intruders*
- **Author(s)**: Arman Pourghorban, Dipankar Maity
- **Copyright**: Copyright © 2023 Arman Pourghorban and Dipankar Maity (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05577v1 (`arXiv:2303.05577v1`, submitted 2023-03-09); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
