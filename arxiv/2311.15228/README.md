# Calibrating Coupling for Collaboration with Kuramoto

Lean 4 formalization of *Calibrating Coupling for Collaboration with Kuramoto* (`arXiv:2311.15228v1`) by Alexander C. Kalloniatis and Timothy McLennan-Smith.

## Formalization Notes

The notes below record three algebraic and typographical statement discrepancies identified while formalizing Alexander C. Kalloniatis and Timothy McLennan-Smith, *Calibrating Coupling for Collaboration with Kuramoto* (`arXiv:2311.15228v1`), together with compiling Lean counterexamples on genuine Kuramoto networks and amended formulations in [`Papers/arxiv_2311_15228/ClusterAnalysis.lean`](Papers/arxiv_2311_15228/ClusterAnalysis.lean). None of these intermediate discrepancies alter the paper's continuum limit, coupling calibration bounds, or star-graph span-of-control validation.

---

### 1. Two-Cluster Phase-Difference Equation and Critical Condition

- **Source location**: `main.tex` (`arXiv:2311.15228v1`), Section IV (*Analytical treatment three ways*), Approach 1, Eqs. (7)–(8), lines 430–453.
- **Note**: For two clusters $C_1, C_2$ of sizes $N_1, N_2$ ($N_1 + N_2 = N$) on the complete graph $K_N$ with quadratic coupling $\sigma_{ij} = \sigma / (N - 1)^2$, cluster phases $B_1, B_2$, phase difference $\alpha = B_1 - B_2$, and cluster mean frequencies $\bar{\omega}_1, \bar{\omega}_2$, Eq. (7) writes
  $$
    \dot{\alpha} = \bar{\omega}_1 - \bar{\omega}_2 - \frac{\sigma (N_2 - N_1)}{(N - 1)^2} \sin\alpha,
  $$
  and Eq. (8) accordingly sets $|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma |N_2 - N_1|$.
  Averaging the complete-graph Kuramoto equations directly gives $\dot{B}_1 = \bar{\omega}_1 - \frac{\sigma N_2}{(N - 1)^2} \sin(B_1 - B_2)$ and $\dot{B}_2 = \bar{\omega}_2 - \frac{\sigma N_1}{(N - 1)^2} \sin(B_2 - B_1) = \bar{\omega}_2 + \frac{\sigma N_1}{(N - 1)^2} \sin\alpha$. Subtracting $\dot{B}_1 - \dot{B}_2$ adds the two coupling terms (since $-\sin(B_2 - B_1) = +\sin\alpha$), yielding $N_1 + N_2 = N$ rather than $N_2 - N_1$:
  $$
    \dot{\alpha} = \bar{\omega}_1 - \bar{\omega}_2 - \frac{\sigma N}{(N - 1)^2} \sin\alpha, \qquad
    |\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma N.
  $$
  In particular, for equal-sized clusters ($N_1 = N_2$), the printed coefficient $N_2 - N_1$ vanishes identically, whereas the true Kuramoto reduction couples the two clusters with strength $\sigma N / (N - 1)^2$.
- **Lean counterexample**: `Papers.arxiv_2311_15228.erratum_twoCluster_eq7_counterexample` in `ClusterAnalysis.lean` instantiates $K_4$ (`N = 4`) with `balancedTwoClusterPartition` ($N_1 = N_2 = 2$), $\sigma = 9$, $\omega = (-1, -1, 1, 1)$, and $(B_1, B_2) = (\pi / 2, 0)$ ($\alpha = \pi / 2$), verifying that the exact cluster-averaged phase-difference velocity from `teamRHS` equals $-6$ (and admits a phase-locked steady state), whereas `twoClusterPaperDiffRHS (-1) 1 9 4 2 2 (Real.pi / 2)` evaluates to $-2$ and `twoClusterPaperCriticalCond (-1) 1 9 4 2 2` is false ($18 \neq 0$).
- **Amended declarations**: `Papers.arxiv_2311_15228.twoCluster_phaseDiff_rate_exact`, `Papers.arxiv_2311_15228.twoCluster_locking_iff`, and `Papers.arxiv_2311_15228.twoClusterExactCriticalCond` in `ClusterAnalysis.lean`.

---

### 2. Critical Team Size Formula in the Single-Node Breakoff Limit

- **Source location**: `main.tex` (`arXiv:2311.15228v1`), Section IV (*Analytical treatment three ways*), Approach 1, Eq. (9), lines 487–495.
- **Note**: Setting $N_1 = N - 1$, $N_2 = 1$, $\bar{\omega}_1 = 0$, and $\bar{\omega}_2 = w_{\max}$, the text states that Eq. (8) yields $N_c = \frac{\sigma}{w_{\max}} + 1$. However, substituting $N_1 = N - 1$ and $N_2 = 1$ ($N \ge 2$) into Eq. (8) gives $|N_2 - N_1| = N - 2$, i.e., $w_{\max} (N - 1)^2 = \sigma (N - 2)$ (the same quadratic equation solved in Eq. (13)), whereas substituting into the repaired two-cluster threshold $|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma N$ gives $w_{\max} (N - 1)^2 = \sigma N$ (whose physical root is $1 + \frac{\sigma}{2 w_{\max}} + \sqrt{(1 + \frac{\sigma}{2 w_{\max}})^2 - 1} = \frac{\sigma}{w_{\max}} + 2 + O(\sigma^{-1})$). The expression $\frac{\sigma}{w_{\max}} + 1$ instead solves $w_{\max} (N - 1)^2 = \sigma (N - 1)$.
- **Lean counterexample**: `Papers.arxiv_2311_15228.erratum_twoCluster_eq9_counterexample` in `ClusterAnalysis.lean` verifies that for $w_{\max} = 1$ and $\sigma = 4$, `N = 5` (`twoClusterPaperCriticalSize 4 1`) fails both Eq. (8) ($16 \neq 12$) and the repaired two-cluster critical condition ($16 \neq 20$), and establishes the exact equivalence `twoClusterPaperCriticalCond 0 wMax σ N (N - 1) 1 ↔ wMax * (N - 1) ^ 2 = σ * (N - 2)` for all $N \ge 2$.
- **Amended declarations**: `Papers.arxiv_2311_15228.twoCluster_singleBreakoff_critical_iff` and `Papers.arxiv_2311_15228.eq12_iff_eq_threeClusterCriticalSize` in `ClusterAnalysis.lean`.

---

### 3. Three-Cluster Second Phase-Difference Equation

- **Source location**: `main.tex` (`arXiv:2311.15228v1`), Section IV (*Analytical treatment three ways*), Approach 2, Eq. (11), lines 525–531.
- **Note**: In the three-cluster reduction on $K_N$ ($N \ge 3$) with central cluster $C_0$ of size $N - 2$ at phase $B_0$ and extreme singleton oscillators at phases $B_1, B_2$ ($\alpha_{B_0 B_1} = B_0 - B_1$, $\alpha_{B_1 B_2} = B_1 - B_2$), Eq. (11) prints the left-hand side as $\dot{\alpha}_{B_0 B_1}$ (instead of $\dot{\alpha}_{B_1 B_2}$) and writes the first coupling term as $+\frac{\sigma (N - 2)}{(N - 1)} \sin\alpha_{B_0 B_1}$ without squaring $(N - 1)$ in the denominator. Direct subtraction $\dot{B}_1 - \dot{B}_2$ from the complete-graph Kuramoto equations gives
  $$
    \dot{\alpha}_{B_1 B_2} = \bar{\omega}_1 - \bar{\omega}_2
    + \frac{\sigma (N - 2)}{(N - 1)^2} \sin\alpha_{B_0 B_1}
    - \frac{2\sigma}{(N - 1)^2} \sin\alpha_{B_1 B_2}
    - \frac{\sigma (N - 2)}{(N - 1)^2} \sin(\alpha_{B_0 B_1} + \alpha_{B_1 B_2}).
  $$
  With $(N - 1)^2$ in the denominator, setting $\alpha_{B_0 B_1} = \pi / 2$, $\alpha_{B_1 B_2} = \pi$, $\bar{\omega}_1 = -w_{\max}$, and $\bar{\omega}_2 = +w_{\max}$ yields $-2\bigl(w_{\max} - \frac{\sigma (N - 2)}{(N - 1)^2}\bigr) = 0$, matching Eq. (12) as used immediately below Eq. (11).
- **Lean counterexample**: `Papers.arxiv_2311_15228.erratum_threeCluster_eq11_counterexample` in `ClusterAnalysis.lean` instantiates $K_4$ (`N = 4`) with `standardThreeClusterPartition 4`, $\sigma = 9 / 2$, $w_{\max} = 1$ (so Eq. (12) holds: $1 - \frac{(9/2) \cdot 2}{9} = 0$), $\omega = (-1, 0, 0, 1)$, and $(B_0, B_1, B_2) = (\pi / 2, 0, -\pi)$, showing that the exact three-cluster velocity $\dot{B}_1 - \dot{B}_2$ from `teamRHS` equals $0$ whereas `threeClusterPaperAlpha12RHS (-1) 1 (9 / 2) 4 (Real.pi / 2) Real.pi` evaluates to $2 \neq 0$.
- **Amended declarations**: `Papers.arxiv_2311_15228.threeClusterAlpha12RHS`, `Papers.arxiv_2311_15228.threeCluster_alpha12_rate_exact`, and `Papers.arxiv_2311_15228.threeCluster_antiphase_eq12` in `ClusterAnalysis.lean`.

## Source & Attribution

- **Title**: *Calibrating Coupling for Collaboration with Kuramoto*
- **Author(s)**: Alexander C. Kalloniatis, Timothy McLennan-Smith
- **Copyright**: Copyright © 2023 Alexander C. Kalloniatis, Timothy McLennan-Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.15228 (`arXiv:2311.15228v1`); arXiv physics.soc-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero external axioms. All analytical models, degree-normalized coupling laws, cluster reductions, continuum self-consistency integrals, bifurcation limits, team coupling calibration bounds, and star-graph span-of-control phase-locking theorems from Sections I–VI of `arXiv:2311.15228v1` are formalized on finite simple graphs, Lebesgue/interval integrals, and real/complex analysis. Numerical ODE time-integration trajectories plotted in Figures 1–3 are captured through their exact governing vector fields, analytical critical-size curves, distribution comparisons, and benchmark parameter values.

Three minor algebraic and typographical discrepancies in the intermediate cluster-reduction derivations of Section IV of `arXiv:2311.15228v1` are documented in `## Formalization Notes`, together with compiling counterexamples on concrete Kuramoto networks and amended statements.

## Module Structure

- [`Papers/arxiv_2311_15228.lean`](Papers/arxiv_2311_15228/): Root module re-exporting all paper modules under `Papers.arxiv_2311_15228`.
- [`Papers/arxiv_2311_15228/Models.lean`](Papers/arxiv_2311_15228/Models.lean):
  - Network Kuramoto vector field on simple graphs (`kuramotoModelRHS`), total frequency conservation (`sum_kuramotoModelRHS_eq`), and uniform phase-translation invariance.
  - Linear degree normalization (`linearCoupling`) and proof that per-node coupling weight sums to $\sigma$ independently of $N$ on $K_N$ (`sum_linearCoupling_completeGraph_indep`).
  - Quadratic degree normalization (`quadraticCoupling`) specialized to complete "Team" graphs (`teamGraph`, `teamCoupling`, `teamRHS`) and star "Lead" graphs (`leadGraph`, `leadCoupling`, `leadRHS`).
  - Complex Kuramoto order parameter $r e^{i\psi}$ (`teamOrderParamComplex`, `teamOrderParam`, `teamOrderPhase`) and exact mean-field rewrite of the Team vector field (`teamRHS_eq_orderParam`).
  - The three natural frequency distributions studied in Section III and Figures 1–3: evenly spaced grid (`gridFrequencies`), centered uniform (`uniformFrequencyPDF`), and centered truncated Gaussian (`truncatedGaussianPDF`), with normalization and center-density comparison (`uniformFrequencyPDF_zero_lt_truncatedGaussianPDF_zero`).
- [`Papers/arxiv_2311_15228/ClusterAnalysis.lean`](Papers/arxiv_2311_15228/ClusterAnalysis.lean):
  - Two-cluster partition (`TwoClusterPartition`), exact cluster-averaged velocities (`twoCluster_meanVel₁_eq`, `twoCluster_meanVel₂_eq`), exact phase-difference rate (`twoCluster_phaseDiff_rate_exact`), Adler locking characterization (`twoCluster_locking_iff`), and counterexamples for the printed two-cluster formulas (`erratum_twoCluster_eq7_counterexample`, `erratum_twoCluster_eq9_counterexample`).
  - Three-cluster partition (`ThreeClusterPartition`), exact coupled phase-difference equations (`threeCluster_alpha01_rate_exact`, `threeCluster_alpha12_rate_exact`), counterexample for the printed second equation (`erratum_threeCluster_eq11_counterexample`), antiphase critical-size reduction (`threeCluster_antiphase_eq12`), exact quadratic roots (`threeClusterCriticalSizePlus`, `threeClusterCriticalSizeMinus`, `eq12_iff_eq_threeClusterCriticalSize`), and large-$\sigma$ asymptotic cancellation (`threeClusterCriticalSizePlus_asymptotic_bound`, `threeClusterCriticalSizePlus_isBigO`).
- [`Papers/arxiv_2311_15228/ContinuumCalibration.lean`](Papers/arxiv_2311_15228/ContinuumCalibration.lean):
  - Continuum Kuramoto self-consistency operator (`continuumSelfConsistencyEq`), complex locked-population integral identity (`continuumOrderIntegral_eq_selfConsistency`), and $r \to 0$ critical coupling recovery $K_c = 2 / (\pi g(0))$ (`continuumCriticalCoupling_of_branch`).
  - Continuum critical team size $N_c = \frac{\pi g(0)}{2}\sigma$ (`continuumCriticalTeamSize`), closed-form uniform evaluation $N_c = \frac{\pi}{4}\frac{\sigma}{w_{\max}}$ (`continuumCriticalTeamSize_uniform`), and strict comparisons against the two-cluster slope and truncated Gaussian (`continuumCriticalTeamSize_uniform_lt_twoCluster`, `continuumCriticalTeamSize_uniform_lt_truncatedGaussian`).
  - General critical team size scaling $N_c^{\mathrm{Team}} = \xi \frac{\sigma}{w_{\max}}$ (`criticalTeamSize`), coupling sensitivity $\partial N_c^{\mathrm{Team}} / \partial \sigma = \xi / w_{\max}$ (`hasDerivAt_criticalTeamSize_sigma`), and calibrated coupling bounds $\frac{5}{\xi} \le \frac{\sigma}{w_{\max}} \le \frac{8}{\xi}$ (`calibratedCouplingRatio_mem_Icc_iff`).
  - Exact star-graph co-rotating equilibrium threshold (`leadNetwork_isCoRotatingEquilibrium_iff`, `leadNetwork_calibrated_criticalSize_iff`), analytical enclosure $9 < N_c^{\mathrm{Lead}} < 14$ at $N_c^{\mathrm{Team}} = 8, \xi = \pi / 4$ (`criticalLeadSize_uniform_at_eight_mem_Ioo`, `criticalLeadSize_uniform_Ioo_of_team_Icc`), concrete 11-node synchronization vs 12-node breakdown (`calibratedLead_eleven_synchronizes`, `calibratedLead_twelve_breaks`), and joint intended-domain witness (`headline_teamToLead_calibration_witness`).
