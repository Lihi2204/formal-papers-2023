# Formalization of `arXiv:2311.06039v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Stationary Phase Branch Shift in Continuum Mean-Field Integrals (Sections 3–4, `aipsamp8.tex` lines 118 and 177–178)**
   - **Compiled source claim**: Section 3 writes the two stationary phase solutions of $\cos(4\theta_i - \beta) = \Gamma$ in the rotating frame $\Psi_2 = 0$ as
     $$\theta_i^{1*} = \frac{\beta + \arccos \Gamma}{4}, \qquad \theta_i^{2*} = \frac{\beta - \arccos \Gamma}{4},$$
     and Section 4 states that integrating Eq. `(11)` on the stable stationary state yields the closed-form formulas `triadicR1Formula` and `triadicR2Formula`.
   - **Note**: Because $\cos(4\theta - \beta) = \Gamma$ is $\pi/2$-periodic in $\theta$, the $k = 0$ branch $\theta_i^{1*}$ sits near $\pm \pi/2$ when $\beta \approx 3\pi/2$, giving second-harmonic phase $\Psi_2 = \pi$ rather than $\Psi_2 = 0$. Evaluating Eq. `(11)` directly at $\theta^* = \theta_i^{1*}$ under the paper's standing benchmark $(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$ gives $R_1 = 0$ (by odd symmetry of $\cos \theta_i^{1*}(\omega)$) and $R_2 = -\mathrm{triadicR2Formula}(4, 1, 3\pi/2, 1) < 0$, contradicting both closed-form formulas and $R_2 \ge 0$.
   - **Formalization repair & counterexamples**: `Papers/arxiv_2311_06039/Model.lean` defines both $\theta_i^{1*}$ (`stableStationaryPhase`) and the $\pi/2$-periodic cluster-aligned stable branch $\theta_{\mathrm{sync}}^* = \theta_i^{1*} - \pi/2$ (`shiftedStablePhase`, which satisfies $\Psi_2 = 0$ near $\{0, \pi\}$). `Papers/arxiv_2311_06039/MeanField.lean` proves the closed-form integrals on `shiftedStablePhase` (`continuumR1_shiftedStablePhase_eq_triadicR1Formula` and `continuumR2_shiftedStablePhase_eq_triadicR2Formula`) and proves the benchmark counterexamples on unshifted `stableStationaryPhase` in `continuumR1_stableStationaryPhase_benchmark_eq_zero`, `triadicR1Formula_benchmark_pos`, `continuumR2_stableStationaryPhase_benchmark_eq_neg`, and `continuumR2_stableStationaryPhase_benchmark_neg`.

2. **Extra Factor of $2$ in the Denominator of $R_{\mathrm{link}}$ (Section 5, `aipsamp8.tex` lines 229–231)**
   - **Compiled source claim**: Section 5 (`aipsamp8.tex` line 229) defines the proportion of synchronized linked pairs by
     $$R_{\mathrm{link}} = \frac{\sum_{i,j=1}^N A_{ij} \tilde{R}_{ij}}{2 \sum_{i,j=1}^N A_{ij}}$$
     and states in line 231 and Figure 1a that $R_{\mathrm{link}} = 1$ in the synchronous plateau.
   - **Note**: Since $0 \le \tilde{R}_{ij} \le 1$ and $A_{ij} \ge 0$, the extra factor of $2$ in the denominator bounds the literal ratio above by $1/2$ for every network and phase trajectory; in complete synchronization ($\tilde{R}_{ij} = 1$ for all $i \ne j$) on the paper's $N = 100$ complete graph, the literal formula evaluates to $1/2 \ne 1$. (In the cited literature, $2 N_L = \sum_{i,j=1}^N A_{ij}$ is the total directed-edge sum, so the denominator is $\sum_{i,j=1}^N A_{ij}$ without an additional factor of $2$.)
   - **Formalization repair & counterexample**: `Papers/arxiv_2311_06039/SynchronizationMetrics.lean` defines the normalized link synchronization fraction `linkSyncFraction` (proving `linkSyncFraction_coRotating` $= 1$ on any graph with an edge) alongside the literal printed expression `literalPaperRLink`, proving `literalPaperRLink_eq_half_linkSyncFraction`, `literalPaperRLink_le_half`, and `literalPaperRLink_completeGraph_hundred_ne_one`.

3. **Periodic Double-Root Identification at $\beta_{\mathrm{left}}$ (Section 6, `aipsamp8.tex` lines 274–277)**
   - **Compiled source claim**: Section 6 (`aipsamp8.tex` line 274) states that both stability borders $\beta_{\mathrm{left}}$ and $\beta_{\mathrm{right}}$ arise from the double-root condition $\theta_i^{1*} = \theta_i^{2*}$.
   - **Note**: On the fixed real lifts $\theta_i^{1*} = (\beta + \arccos \Gamma)/4$ and $\theta_i^{2*} = (\beta - \arccos \Gamma)/4$ of Eq. `(6)`, literal equality $\theta_i^{1*} = \theta_i^{2*}$ holds only at $\Gamma = 1$ ($\beta = \beta_{\mathrm{right}}$). At $\beta = \beta_{\mathrm{left}}$, one has $\Gamma = -1$ and $\arccos \Gamma = \pi$, so $\theta_i^{1*} = \theta_i^{2*} + \pi/2 \ne \theta_i^{2*}$ in $\mathbb{R}$ (coalescence of $\theta_i^{1*}$ with the adjacent $\pi/2$-periodic copy $\theta_i^{2*} + \pi/2$ of the unstable root).
   - **Formalization repair & counterexample**: `Papers/arxiv_2311_06039/Model.lean` and `Papers/arxiv_2311_06039/StabilityLoss.lean` prove both saddle-node characterizations (`stableStationaryPhase_eq_unstableStationaryPhase_iff`, `stableStationaryPhase_eq_unstableStationaryPhase_add_pi_div_two_iff`, `triadicExcitationParam_eq_neg_one_iff_leftStabilityBorder`, and `triadicExcitationParam_eq_one_iff_rightStabilityBorder`), and verify $\theta^{1*} \ne \theta^{2*}$ at $\beta = \beta_{\mathrm{left}}(4, 1, 1)$ in `stableStationaryPhase_sub_unstable_leftBorder_benchmark` and `stableStationaryPhase_ne_unstable_leftBorder_benchmark`.

## Source & Attribution

- **Title**: *Adaptation rules inducing synchronization of heterogeneous Kuramoto oscillator network with triadic couplings*
- **Author(s)**: Anastasiia A. Emelianova, Vladimir Nekorkin
- **Copyright**: Copyright © 2023 Anastasiia A. Emelianova, Vladimir Nekorkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.06039 (`arXiv:2311.06039v1`); arXiv nlin.CD (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, reductions, integral evaluations, synchronization metrics, and stability-loss results of `arXiv:2311.06039v1` (`aipsamp8.tex`), verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Adaptive Triadic & Pairwise Models and Stationary Branches (`Papers/arxiv_2311_06039/Model.lean`)**:
   - Defines the all-to-all triadic adaptive Kuramoto system (`triadicPhaseRHS`, `triadicWeightRHS`, `IsTriadicSolution`), the comparison pairwise adaptive Kuramoto system (`pairwisePhaseRHS`, `pairwiseWeightRHS`, `IsPairwiseSolution`, bridged to `Dynamics.kuramotoNetworkRHS` on the complete graph `⊤ : SimpleGraph (Fin N)`), binary rest/spike initial conditions (`IsBinarySpikeRestInit`), and $\pi$-shifted binary initial conditions (`IsPhaseShiftedBinaryInit`).
   - Defines the $m$-th harmonic complex mean field (`harmonicMeanField`) and scalar order parameter (`harmonicOrderParam`) via `Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam`, proves $\pi$-cluster invariance of the second harmonic and the quasi-stationary reduced phase field (`reducedTriadicPhaseRHS`), and establishes exact equivalences between co-rotating/stationary trajectories of the full coupled ODE and equilibria of the reduced phase field (`isTriadicSolution_coRotating_iff`, `isTriadicSolution_stationary_iff`).
   - Formalizes the excitation parameter $\Gamma$ (`triadicExcitationParam`), the stationary branches $\theta_i^{1*}$ (`stableStationaryPhase`), $\theta_i^{2*}$ (`unstableStationaryPhase`), and the $\Psi_2 = 0$ cluster-aligned branch $\theta_i^{1*} - \pi/2$ (`shiftedStablePhase`), their linearized derivatives (`hasDerivAt_reducedPhase`), characteristic exponents (`lyapunovExponentStable`, `lyapunovExponentUnstable`), and saddle-node coalescence at $|\Gamma| = 1$.

2. **Continuum Mean-Field Integrals & Self-Consistent Plateau (`Papers/arxiv_2311_06039/MeanField.lean`)**:
   - Models the two-cluster phase distributions $f(\theta) = \eta\delta(\theta - \theta^*) + (1 - \eta)\delta(\theta - \theta^* - \pi)$ as probability measures (`twoClusterPhaseMeasure`, `initialBinaryPhaseMeasure`) and evaluates their first- and second-harmonic continuum order integrals (`continuumHarmonicOrderIntegral`) against `Dynamics.uniformFreqDensity`.
   - Proves the closed-form antiderivative formulas `triadicR1Formula` and `triadicR2Formula` along `shiftedStablePhase` via the Fundamental Theorem of Calculus (`continuumR1_shiftedStablePhase_eq_triadicR1Formula`, `continuumR2_shiftedStablePhase_eq_triadicR2Formula`), establishes linear scaling in $2\eta - 1$ for $R_1$ and $\eta$-independence for $R_2$, and proves existence of a self-consistent synchronous plateau root $R_2 \in (9/10, 1)$ at $(\Lambda, \Delta, \beta) = (4, 1, 3\pi/2)$ via the Intermediate Value Theorem (`exists_hebbian_selfConsistent_R2`).

3. **Synchronization Metrics, Two-Cluster Order Parameters & Chimera Bounds (`Papers/arxiv_2311_06039/SynchronizationMetrics.lean`)**:
   - Formalizes finite-window and asymptotic pairwise phase coherence $R_{ij}$ (`windowPairwiseCoherence`, `HasAsymptoticPairwiseSync`, `asymptoticPairwiseSync`), the binary synchronization matrix $\tilde{R}_{ij}$ (`binaryPairwiseSync`), the normalized graph link synchronization fraction $R_{\mathrm{link}}$ (`linkSyncFraction`), and the synchronized-element fraction $P_c$ (`syncElementFraction`).
   - Proves $R_{ij} = R_{\mathrm{link}} = P_c = 1$ in co-rotating synchronous states, evaluates discrete two-cluster order parameters ($R_2 = 1$ and $R_1 = |2 N_0 / N - 1|$), proves strict intermediate bounds $0 < P_c, R_{\mathrm{link}} < 1$ for partially synchronized chimera configurations versus $P_c = R_{\mathrm{link}} = 0$ when all effective frequencies are distinct, and proves the common-frequency drift sign transition of $-(\Lambda/2)\cos\beta$ across $\beta = 3\pi/2$ (`adaptationFrequencyShift`).

4. **Stability-Loss Borders & Desynchronization Cascade (`Papers/arxiv_2311_06039/StabilityLoss.lean`)**:
   - Formalizes the left and right stability-loss threshold functions (`leftStabilityBorder`, `rightStabilityBorder`) and their $\arccos$ domain predicates (`InLeftBorderDomain`, `InRightBorderDomain`), proving exact saddle-node equivalences with $\Gamma = \mp 1$ on $\beta \in [\pi, 2\pi]$.
   - Characterizes the uniform-ensemble synchronization interval $(\beta_{\mathrm{left}}(\Delta), \beta_{\mathrm{right}}(-\Delta))$ (`forall_mem_Icc_abs_excitation_lt_one_iff`), proves its reflection symmetry around $\beta = 3\pi/2$, derives the critical coupling threshold $\Lambda > 2\Delta / R_2^2$ and interval widening in $\Lambda$, proves strict monotonicity of both borders in $\omega$ (showing extreme-frequency oscillators lie closest to the boundary), and proves the $R_2$-cascade border shift (`exists_cascade_crossing_of_lt_freq`).

### Scope Boundaries

- Section 5 of `arXiv:2311.06039v1` also reports fourth-order Runge–Kutta numerical trajectory simulations and spike rasters (Figures 1–7); the analytical definitions, exact order-parameter formulas, chimera/synchronization inequalities, and stability-loss threshold mechanics underlying those figures are formalized above, while raw floating-point ODE trajectories are outside scope.
- Several minor statement discrepancies in `arXiv:2311.06039v1` are documented with compiling counterexamples in `## Formalization Notes`.
