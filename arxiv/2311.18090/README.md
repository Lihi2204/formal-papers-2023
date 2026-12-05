# Formalization of `arXiv:2311.18090` (v3)

Lean 4 formalization of *Parallel variational quantum algorithms with gradient-informed restart to speed up optimisation in the presence of barren plateaus* by Daniel Mastropietro, Georgios Korpas, Vyacheslav Kungurtsev, and Jakub Marecek (`arXiv:2311.18090` v3; *IEEE Transactions on Quantum Engineering*, 2026).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2311_18090`.

## Scope

This formalization covers every mathematical definition, assumption, algorithmic specification, theorem, corollary, and proof in `IEEETQE.tex` (`arXiv:2311.18090` v3):

- **Section 1.1 & Section 3 (Definition 1, Equation (1), Assumption 1)**: smooth gradient descent under `TauCeti.HasLipschitzGrad`, relative cost variation and its `O(α²)` suppression on `α`-barren plateaus, open and closed `α`-barren plateaus with differentiability guards and mean-value flatness bounds, Euclidean ball volume scaling `R^d * ω_d = B * D / b`, noisy simulated annealing iteration, and coordinatewise box clipping (`BoxProjection.extendedEuclideanBoxProj`).
- **Section 2, Section 3 (Figure 2), & Appendix A (Algorithm 1)**: discrete-time `N`-particle Fleming-Viot Markov kernel on `Λ ∪ {0}` with uniform surviving-particle reactivation (exploitation) and exploration restart at rate `ε`, Markov-kernel and active-support invariance, burn-in reference gradient threshold, `W`-step sliding-window absorption, Robbins–Monro `1 / (n + 1)` learning-rate schedule (`ProbabilityTheory.IsRobbinsMonroStepSize`), and particle ensemble update rules (`OptimizeAndRecordGradient`, `ReinitializeParticle`, `ReactivateParticle`).
- **Section 3 (Assumptions 1–2, Theorem 1, Corollary 1)**: stationary-region classification and PMF (`1/s`, `a/s`, `(l-1)/s`, `b/s`), infinite-product regenerative renewal process, geometric tail law and almost-sure termination, Wald/renewal hitting-time identities, finite-state absorbing Markov chain mean hitting time bridge (`ProbabilityTheory.Kernel.meanSetHittingTime`), amended Theorem 1 and Corollary 1 expected hitting-time and speedup theorems, disjoint barren-plateau ball geometry bridge, a 2D smooth multi-critical landscape joint non-vacuity witness (`d = 2, a = 1, l = 2, b = 2, 0 < B < 1`), and an explicit counterexample to the raw formulas in Section 3 (see `## Formalization Notes`).
- **Section 4 & Appendix B**: relative optimization error and FV advantage metric (Section 4.3, Footnote 2), 2D synthetic barren-plateau grid discretization with border-margin exclusion and overlap-preserving plateau merging (Appendix B), and QAOA for weighted Max-Cut on canonical `QuantumInformation.QubitSpace n` and `SimpleGraph.cutEdgeCount` (Section 4.2), including unconditional `π`-periodicity in `β`, `2π`-periodicity in `γ` for integer weights, the exact `K_2` single-layer closed form, and counterexamples to `2π`-periodicity in `γ` for `(0, 1)` weights on `K_2` and `K_8` (see `## Formalization Notes`).

Empirical benchmark plots, Monte Carlo simulation runs, and cubic smoothing-spline numerical evaluations reported in Section 4.3 and Appendices B–C (Figures 3–8) are experimental data outside the deductive theorem inventory and are not reproduced numerically in Lean.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2311.18090.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv-2311.18090/BarrenPlateau.lean` | Gradient descent, relative cost variation, Definition 1 (`IsBarrenPlateau`), Euclidean ball volume scaling, Equation (1) (`saStep`), domain box clipping, and planar witnesses |
| `Papers/arxiv-2311.18090/FlemingViot.lean` | Discrete-time `N`-particle Fleming-Viot Markov kernel (`fvStepKernel`), Algorithm 1 burn-in/window absorption, Robbins–Monro schedule, and `ParticleEnsemble` updates |
| `Papers/arxiv-2311.18090/RegenerativeModel.lean` | `StationaryRegion`, `regionPMF`, infinite-product regenerative process (`regenMeasure`), renewal hitting-time identities, and `stationaryStepKernel` Markov bridge |
| `Papers/arxiv-2311.18090/HittingTime.lean` | Amended Theorem 1 and Corollary 1 (`saFV_hittingTime_theorem`, `sa_hittingTime_theorem`, `saFV_speedup_eq`), disjoint-ball geometry bridge (`sa_hittingTime_of_disjoint_barrenPlateaus`), 2D multi-critical landscape witness (`joint_hittingTime_landscape_witness`), and `theorem1_corollary1_counterexample` |
| `Papers/arxiv-2311.18090/ExperimentsAndQAOA.lean` | Benchmark metrics (`relativeOptError`, `fvAdvantage`), Appendix B grid synthesis, and canonical QAOA Max-Cut periodicity theorems and `K_2`/`K_8` counterexamples |

## Formalization Notes

The notes below record mathematical discrepancies identified in the LaTeX source `IEEETQE.tex` (`arXiv:2311.18090` v3) during formalization in Lean 4 under standard Lean axioms, together with formal counterexamples and amended statements.

### 1. Conditioning Denominator, Unit-Ball Volume Factor, and `b`-Dependence in Theorem 1 and Corollary 1

- **Compiled location**: `IEEETQE.tex` (`arXiv:2311.18090` v3), Section 3 (Theoretical Analysis), Theorem 1 (Hitting-time analysis), Proof of Theorem 1, and Corollary 1.
- **Issue**: Under Assumption 1, Assumption 2, and the regenerative argument in the proof of Theorem 1, each epoch independently reaches the unique global minimizer with probability $1/s$ ($s = l + b + a$), a saddle point with probability $a/s$, a suboptimal local minimizer with probability $(l - 1)/s$, and one of $b$ equal-volume $\alpha$-barren plateau balls with probability $b/s$. The number $K$ of non-global epochs before hitting the global minimizer is geometric with $\mathbb{E}[K] = s - 1$, and conditional on an epoch being non-global, the conditional probabilities of saddle, suboptimal local minimum, and barren plateau are $a/(s - 1)$, $(l - 1)/(s - 1)$, and $b/(s - 1)$ (not $a/s$, $(l - 1)/s$, $b/s$). Moreover, in $\mathbb{R}^d$, $b$ disjoint balls $\mathbb{B}(\hat{x}, R)$ of total Lebesgue measure $BD$ satisfy $b R^d \omega_d = BD$, where $\omega_d = \mathrm{vol}(\mathbb{B}(0, 1)) = \pi^{d/2}/\Gamma(d/2 + 1)$ (`unitBallVol d`), so the per-plateau sojourn time $C_f R^d$ equals $C_f BD / (b \omega_d)$ rather than $C_f BD / b$. Combining these two factors:
  1. The denominator inside $(s - 1)[\cdots]$ in Theorem 1 is $s - 1$ rather than $s$, yielding total expected hitting times
     $$s C_s D \alpha^{-4} + a C_a \alpha^{-1} + (l - 1) C_l \alpha^{-1}$$
     for SA+FV and
     $$s C_s D \alpha^{-4} + a C_a \alpha^{-1} + (l - 1) C_l \alpha^{-1} + \frac{C_f}{\omega_d} B D$$
     for SA.
  2. The resulting additive speedup of SA+FV over SA in Corollary 1 is $(C_f / \omega_d) B D$ rather than $C_f B D (s - 1) / (b s)$. Under equal-volume partitioning of fixed total barren measure $BD$ across $b$ balls, the speedup is linear in $B$ and $D$ and independent of $b$ (whereas when the ball radius $R$ is held fixed rather than total barren volume $BD$, the speedup equals $b C_f R^d$ and is linear in $b$). Furthermore, the printed expression $C_f B D (s - 1) / (b s)$ strictly decreases in $b$ rather than growing linearly in $b$.
- **Formal counterexample**: `Papers.«arxiv-2311.18090».theorem1_corollary1_counterexample` in `Papers/arxiv-2311.18090/HittingTime.lean` instantiates the canonical regenerative process in $\mathbb{R}^2$ ($d = 2$, $a = 1$, $l = 2$, $b = 1$, $s = 4$, $\alpha = 1$, $D = 2\pi$, $B = 1/2 \in (0, 1)$, $R = 1$, $C_s = C_a = C_l = C_f = 1$), showing that:
  - the true SA+FV expected hitting time is $8\pi + 2$, whereas the printed formula gives $8\pi + 3/2 \neq 8\pi + 2$;
  - the true SA expected hitting time is $8\pi + 3$, whereas the printed formula gives $35\pi/4 + 3/2 \neq 8\pi + 3$;
  - the true additive speedup is $1$, whereas the printed Corollary 1 formula gives $3\pi/4 \neq 1$ and strictly decreases to $2\pi/5 < 3\pi/4$ at $b_2 = 2$ ($s = 5$).
- **Formal repair**: `saFV_hittingTime_theorem`, `sa_hittingTime_theorem`, `sa_hittingTime_of_disjoint_barrenPlateaus`, `saFVExpectedHittingTime_eq_conditional`, `saExpectedHittingTime_eq_conditional`, `saFV_speedup_eq`, `saFV_speedup_pos`, `saFV_speedup_linear_B`, `saFV_speedup_linear_D`, `saFV_speedup_indep_b`, and `saFV_speedup_fixed_radius` in `Papers/arxiv-2311.18090/HittingTime.lean`.

### 2. QAOA `2π`-Periodicity in `γ` for Non-Integer Edge Weights in Section 4.2

- **Compiled location**: `IEEETQE.tex` (`arXiv:2311.18090` v3), Section 4.2 (`QAOA Experiments on the Max-Cut problem`) and Table III.
- **Issue**: Section 4.2 restricts the QAOA parameter domains to $\beta_l \in [0, \pi]$ for the mixer unitary $U_M(\beta_l) = e^{-i \beta_l X}$ and $\gamma_l \in [0, 2\pi]$ for the problem unitary $U_P(\gamma_l) = e^{-i \gamma_l f}$, while applying QAOA to an 8-node weighted Max-Cut graph with real edge weights chosen uniformly at random in $(0, 1)$. While $\pi$-periodicity of the QAOA expectation in each $\beta_l$ holds unconditionally for arbitrary real edge weights and $2\pi$-periodicity in each $\gamma_l$ holds whenever all edge weights are integers, $2\pi$-periodicity in $\gamma_l$ fails in general for fractional real edge weights in $(0, 1)$.
- **Formal counterexamples**: `Papers.«arxiv-2311.18090».qaoaEnergy_K2_half_weight_not_two_pi_periodic` (on $K_2$ with $w(0, 1) = 1/2$) and `Papers.«arxiv-2311.18090».qaoaEnergy_K8_half_weight_not_two_pi_periodic` (on the 8-node complete graph $K_8$ of Section 4.2 with uniform edge weights $w(u, v) = 1/2 \in (0, 1)$) in `Papers/arxiv-2311.18090/ExperimentsAndQAOA.lean`.
- **Formal repair**: `qaoaEnergy_periodic_beta` and `qaoaEnergy_maxCut_periodic_beta` (unconditional $\pi$-periodicity in $\beta_j$ for arbitrary real weights) and `qaoaEnergy_maxCut_periodic_gamma_of_int` ($2\pi$-periodicity in $\gamma_j$ under integer edge weights) in `Papers/arxiv-2311.18090/ExperimentsAndQAOA.lean`.

## Source & Attribution

- **Title**: *Parallel variational quantum algorithms with gradient-informed restart to speed up optimisation in the presence of barren plateaus*
- **Author(s)**: Daniel Mastropietro, Georgios Korpas, Vyacheslav Kungurtsev, Jakub Marecek
- **Copyright**: Copyright © 2024 Daniel Mastropietro, Georgios Korpas, Vyacheslav Kungurtsev, Jakub Marecek (retained under CC BY 4.0); Copyright HSBC Group 2023 (per the source disclaimer).
- **Source**: https://arxiv.org/abs/2311.18090 (`arXiv:2311.18090` v3); DOI: https://doi.org/10.1109/TQE.2026.3663507; IEEE Transactions on Quantum Engineering (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors, HSBC Group, or copyright holders is implied.
