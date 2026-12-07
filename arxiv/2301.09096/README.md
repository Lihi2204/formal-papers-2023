# Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, channel
and beamforming models, matrix-lifting optimization reformulations, semidefinite relaxation
properties, alternating-optimization convergence results, and multi-timeslot termination bounds
from `arXiv:2301.09096v1`, together with a concrete counterexample and adjusted formulation for a missing
active-beam constraint in literal Problem (P2) (see `## Formalization Notes`).

## Formalization Notes

### 1. Missing active-beam constraint in Problem (P2) (`main.tex:156-166`, `arXiv:2301.09096v1`)

#### Statement in source
In Section III-A (`main.tex:156-166`, Problem (P2)), the paper reformulates the fixed-$\bm{\theta}$
sub-problem of Problem (P1) as the lifted rank-one SDP Problem (P2) by clearing the denominator
$\sigma^2 \sum_{n=1}^N y_n$ of the received SNR in Eq. (1) (`main.tex:109`) and imposing
$\mathrm{Tr}((\bm{A}_q - \bm{C}_q)\bm{V}) \ge 0$, $\mathrm{Tr}(\bm{H}_p \bm{V}) = 0$,
$[\bm{V}]_{S+1, S+1} = 1$, $\bm{V} \succeq \bm{0}$, and $\mathrm{rank}(\bm{V}) = 1$, without
adding a constraint ensuring that at least one base-station beam is active ($\sum_{n=1}^N y_n \ge 1$).

#### Counterexample
When $\bm{y} = \bm{0}_N$, both sides of the cleared-denominator SNR inequality
$\sum_{n=1}^N |\bm{h}_q^H \bm{b}_n|^2 y_n \ge \tau \sigma^2 r_q \sum_{n=1}^N y_n$ vanish
identically, so $\mathrm{Tr}((\bm{A}_q - \bm{C}_q)\bm{V}) = 0 \ge 0$ holds for every zone $q$ and
every $\bm{r} \in \{0, 1\}^Q$. Consequently, for any channel realization, any noise variance
$\sigma^2$, and any SNR threshold $\tau$, the zero-beam, all-zones-covered stacked vector
$\bm{v}_0 = [\bm{0}_N^T, \bm{1}_Q^T, 1]^T$ and matrix $\bm{V}_0 = \bm{v}_0 \bm{v}_0^T$ satisfy all
literal constraints of Problem (P2) and globally maximize literal (P2) with objective
$\sum_{q=1}^Q w_q$ whenever $w_q \ge 0$ (`Papers.arxiv_2301_09096.isP2Feasible_zero_beams_all_zones`,
`Papers.arxiv_2301_09096.isP2Optimal_zero_beams_all_zones`).

A concrete multi-antenna ($N_a = 2$), multi-element RIS ($M = 2$), multi-beam ($N = 2$),
multi-zone ($Q = 2$) line-of-sight counterexample is formally proved under standard Lean axioms in
`Papers.arxiv_2301_09096.p2_literal_not_equiv_p1_counterexample` (`Benchmarks.lean`): with
$\sigma = 1$, $\tau = 20$ (strictly exceeding the achievable received SNR of $18$), $w = \bm{1}$,
and $\bm{\theta} = \bm{0}$, every binary pair $(\bm{y}, \bm{r}) \in \{0, 1\}^2 \times \{0, 1\}^2$
satisfying the activation inequalities of Eq. (1) has $\bm{r} = \bm{0}$ and objective $0$, whereas
$\bm{V}_0$ is feasible and globally optimal for literal Problem (P2) with objective $2 > 0$.

#### Adjusted formulation
Introduce the diagonal active-beam indicator matrix
$\bm{D} = \mathrm{diag}([\bm{1}_{1 \times N}, \bm{0}_{1 \times Q}, 0]^T)$
(`Papers.arxiv_2301_09096.p2MatrixD`) and add the single linear trace constraint
$$\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$$
to Problem (P2) and its semidefinite relaxation (`Papers.arxiv_2301_09096.IsP2RepairedSDRFeasible`,
`Papers.arxiv_2301_09096.IsP2RepairedFeasible`,
`Papers.arxiv_2301_09096.IsP2RepairedOptimal`). For binary rank-one matrices
$\bm{V} = \bm{v}\bm{v}^T$, $\mathrm{Tr}(\bm{D}\bm{V}) = \sum_{n=1}^N y_n^2 = \sum_{n=1}^N y_n$,
so $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$ holds if and only if $\sum_{n=1}^N y_n > 0$. This excludes
$\bm{V}_0$ and restores exact full matrix-level feasibility and optimality equivalence with the
fixed-$\bm{\theta}$ sub-problem of (P1)
(`Papers.arxiv_2301_09096.isP2RepairedFeasible_iff_exists_isP1Feasible`,
`Papers.arxiv_2301_09096.isP2RepairedOptimal_iff_exists_isP1FixedThetaOptimal`), as well as
Algorithm 3's monotone convergence (`Papers.arxiv_2301_09096.p1Objective_le_of_isP2RepairedOptimal_step`,
`Papers.arxiv_2301_09096.isAlternatingOptStep_of_subproblems`).

## Source & Attribution

- **Title**: *Initial Access Optimization for RIS-assisted Millimeter Wave Wireless Networks*
- **Author(s)**: Charbel Bou Chaaya, Mohamad Assaad, Tijani Chahed
- **Copyright**: Copyright © 2023 Charbel Bou Chaaya, Mohamad Assaad, Tijani Chahed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09096 (`arXiv:2301.09096v1`); arXiv cs.NI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, problem formulations, reformulation equivalences, theorems, counterexamples, and
concrete line-of-sight instantiations in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero
open-conjecture hypotheses:

1. **Downlink RIS-Assisted mmWave System Model & Problem (P1) (`SystemModel.lean`)**:
   - Models the $N_a$-antenna base station, $M$-element reconfigurable intelligent surface (RIS)
     with diagonal phase-shift reflection matrix
     $\bm{\Theta} = \mathrm{diag}([e^{j\theta_1}, \dots, e^{j\theta_M}])$, $N$ transmit beams
     $\{\bm{b}_1, \dots, \bm{b}_N\}$, and $Q$ cell zones with expected user weights $w_q$.
   - Formalizes the composite downlink channel
     $\bm{h}_q^H = \bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H$, the received
     signal-to-noise ratio $\mathrm{SNR}_q$ (Eq. (1)), the threshold activation condition
     $\mathrm{SNR}_q \ge \tau r_q$, and its cleared-denominator equivalence for $\sigma \ne 0$ and
     $\sum_{n=1}^N y_n > 0$.
   - Formalizes the uniform linear array steering vector $\bm{a}(\phi, N)$ (Eq. (2)), proves its
     $2$-periodicity $\bm{a}(\phi + 2, N) = \bm{a}(\phi, N)$, the modulo-$2$ phase reduction
     $\phi - 2\lfloor\phi/2\rfloor \in [0, 2)$, and unit Euclidean norm
     $\bm{a}(\phi, N)^H \bm{a}(\phi, N) = 1$.
   - Formalizes the distance-dependent path loss $L(d) = C_0 (d / D_0)^{-\alpha}$ (Eq. (3)), the
     line-of-sight (LoS) beam and channel equations (Eqs. (4)–(7)), and the single-timeslot mixed
     integer nonlinear initial access optimization problem (P1) (with the well-defined denominator
     condition $\sum_{n=1}^N y_n > 0$ so Eq. (1) does not divide by zero), including both joint
     optimality (`IsP1Optimal`) and fixed-$\bm{\theta}$ optimality (`IsP1FixedThetaOptimal`).
2. **First Sub-problem: Beam and Zone Selection for Fixed RIS Phases (`FirstSubproblem.lean`)**:
   - Formalizes the stacked decision vector
     $\bm{v} = [y_1, \dots, y_N, r_1, \dots, r_Q, 1]^T \in \mathbb{R}^{S+1}$ ($S = N + Q$), its
     rank-one matrix lifting $\bm{V} = \bm{v}\bm{v}^T$, exact rank-one symmetric/Hermitian matrix
     factorization (`exists_p2StackedVec_of_posSemidef_rank_eq_one`), and the coefficient matrices
     $\bm{A}_q, \bm{b}_q, \bm{C}_q, \bm{H}_p, \bm{F}$ (Eqs. (8)–(13)).
   - Proves the exact trace identities
     $\mathrm{tr}(\bm{F}\bm{V}) = \sum_{q=1}^Q r_q w_q$,
     $\mathrm{tr}((\bm{A}_q - \bm{C}_q)\bm{V}) = \sum_{n=1}^N |\bm{h}_q^H \bm{b}_n|^2 y_n - \tau \sigma^2 r_q \sum_{n=1}^N y_n$,
     and $\mathrm{tr}(\bm{H}_p \bm{V}) = 0 \leftrightarrow v_p \in \{0, 1\}$.
   - Proves that literal Problem (P2) (`main.tex:156-166`) omits the active-beam constraint
     $\sum_{n=1}^N y_n \ge 1$, making $\bm{v}_0 = [\bm{0}_N^T, \bm{1}_Q^T, 1]^T$ globally optimal
     whenever $w_q \ge 0$ (`isP2Optimal_zero_beams_all_zones`), and formalizes the adjusted formulation
     adding $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$ (`IsP2RepairedSDRFeasible`, `IsP2RepairedFeasible`,
     `IsP2RepairedOptimal`), proving full matrix-level feasibility and optimality equivalence with
     fixed-$\bm{\theta}$ (P1) (`isP2RepairedFeasible_iff_exists_isP1Feasible`,
     `isP2RepairedOptimal_iff_exists_isP1FixedThetaOptimal`).
   - Formalizes the semidefinite relaxation (SDR), proves rank-one optimality exactness, shows
     positive semidefiniteness of the extracted $S \times S$ upper-left covariance submatrix
     $\bm{V}'$, and formalizes the binary thresholding operation of Algorithm 1.
3. **Second Sub-problem: RIS Phase-Shift Optimization (`SecondSubproblem.lean`)**:
   - Formalizes the cascaded channel matrix $\bm{\Omega}_q = \mathrm{diag}(\bm{h}_{r,q}^H)\bm{G}$
     and proves the identity $\bm{h}_{r,q}^H \bm{\Theta} \bm{G} = \bm{t}^H \bm{\Omega}_q$.
   - Formalizes the augmented phase vector $\overline{\bm{t}} = [\bm{t}; 1]$, the positive
     semidefinite Hermitian matrix $\bm{Z}_{q,n}$ (Eq. (15)), and proves the four-step quadratic
     and trace expansion (Eq. (14)):
     $$\left|\left(\bm{h}_{r,q}^H \bm{\Theta} \bm{G} + \bm{h}_{d,q}^H\right)\bm{b}_n\right|^2
       = \left|\left(\bm{t}^H \bm{\Omega}_q + \bm{h}_{d,q}^H\right)\bm{b}_n\right|^2
       = \overline{\bm{t}}^H \bm{Z}_{q,n} \overline{\bm{t}}
       = \mathrm{tr}(\bm{Z}_{q,n} \bm{T}).$$
   - Formalizes Problem (P3) together with exact rank-one Hermitian recovery and full matrix-level
     equivalence with Problem (P1) (`exists_validPhaseShift_of_posSemidef_rank_eq_one_diag_one`,
     `isP3Feasible_iff_exists_isP1Feasible`), Algorithm 2's eigenvalue decomposition and
     square-root covariance factorization
     $\bm{T} = \bm{U}\bm{\Sigma}\bm{U}^H = (\bm{U}\bm{\Sigma}^{1/2})(\bm{U}\bm{\Sigma}^{1/2})^H$
     (`exists_evd_and_sqrt_of_posSemidef`) and phase-extraction formula
     $\bm{t}_j = \exp(j\arg(\tilde{\bm{t}}_j / \tilde{\bm{t}}_{M+1}))$, Problem (P4) maximizing
     the weighted residual SNR $\sum_{q=1}^Q (1 - r_q) w_q \gamma_q$ over inactive regions, and
     equivalence of the feasible sets of $\bm{T}$ for Problems (P3) and (P4).
4. **Alternating Optimization & Multi-Timeslot Initial Access (`AlternatingOptimization.lean`)**:
   - Formalizes Algorithm 3 wired directly to repaired (P2) and (P3)/(P4)
     (`p1Objective_le_of_isP2RepairedOptimal_step`, `isAlternatingOptStep_of_subproblems`), proves
     Eq. (16) and Proposition 1 (monotone non-decreasing objective values across alternating
     iterations, finite-step stabilization, and convergence in $\mathbb{R}$), and proves existence
     of alternating optimization trajectories for any valid initial phase shifts when $N > 0$.
   - Formalizes Algorithm 4, proving that zeroing the diagonal weights $[\bm{F}]_{N+q, N+q}$
     (written shorthand $[\bm{F}]_{q,q} \gets 0$ in Algorithm 4) of newly activated zones strictly
     decreases $\mathrm{tr}(\bm{F})$ and terminates in at most $Q$ timeslots whenever at least one
     remaining positive-weight zone is covered per slot.
5. **Benchmarks, Non-Vacuity, Counterexample & Strict-Improvement Trajectory (`Benchmarks.lean`)**:
   - Formalizes the Section IV simulation benchmark parameters and provides a concrete
     $2$-antenna, $2$-element RIS, $2$-beam, $2$-zone LoS wireless system instance on which all
     hypotheses of (P1), repaired (P2), (P3), (P4), and Proposition 1 hold simultaneously with
     strictly positive SNR threshold and full zone activation (`losBenchmark_joint_nonvacuity`).
   - Proves the concrete LoS counterexample to literal (P2) equivalence and verifies the sharp
     repair (`p2_literal_not_equiv_p1_counterexample`).
   - Constructs a non-constant, strictly improving alternating optimization trajectory
     (`losBenchmark_strict_improvement_trajectory`) in which updating the RIS phases via Problem
     (P4) raises weighted residual SNR from $8$ to $72$ and strictly improves the covered-zone
     objective from $0$ to $2$.
   - Note on Section IV empirical plots: Section IV (`Figure2.pdf`) reports numerical CVX/MATLAB
     simulation curves comparing average initial-access timeslots across SNR thresholds (10–20 dB);
     these empirical plots contain no formal mathematical claims beyond the benchmark constants
     and theoretical bounds formalized above.

## Section-to-Module Mapping

| Paper Section | Compiled TeX Items | Lean Module |
|:--- |:--- |:--- |
| Section II-A | Eqs. (1)–(7), RIS matrix $\bm{\Theta}$, steering vector $\bm{a}(\phi, N)$, $2$-periodicity, path loss $L(d)$, LoS channels | `Papers.arxiv_2301_09096.SystemModel` |
| Section II-B (Problem (P1)) | Problem (P1) objective, feasibility (with $\sum_n y_n > 0$), joint & fixed-$\bm{\theta}$ optimality | `Papers.arxiv_2301_09096.SystemModel` |
| Section III-A (Problem (P2), Algorithm 1) | Problem (P2), Eqs. (8)–(13), trace identities, rank-1 Hermitian recovery, literal (P2) collapse & adjusted formulation $\mathrm{Tr}(\bm{D}\bm{V}) \ge 1$, SDR relaxation, Algorithm 1 | `Papers.arxiv_2301_09096.FirstSubproblem` |
| Section III-B (Problems (P3)–(P4), Algorithm 2) | Cascaded matrix $\bm{\Omega}_q$, Eqs. (14)–(15), Problem (P3) & matrix-level rank-1 recovery, Algorithm 2 EVD & phase extraction, Problem (P4), feasible-set equivalence | `Papers.arxiv_2301_09096.SecondSubproblem` |
| Section III-C (Algorithms 3–4) | Algorithm 3 wired to repaired (P2) and (P3)/(P4), Eq. (16), Proposition 1 (monotonicity and convergence), Algorithm 4 multi-timeslot termination | `Papers.arxiv_2301_09096.AlternatingOptimization` |
| Section III-A formalization note & Section IV | Benchmark simulation parameters, joint LoS non-vacuity, concrete literal-(P2) counterexample, and strictly improving alternating trajectory | `Papers.arxiv_2301_09096.Benchmarks` |
