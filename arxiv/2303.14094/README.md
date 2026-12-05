# `Papers/arxiv-2303.14094`: Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear systems

Lean 4 formalization of the mathematical definitions, Foster–Lyapunov drift theory, dual stochastic model predictive control formulations, adaptive particle filtering algorithm, receding-horizon output-feedback control policy, and terrain-based navigation (TBN) model from `arXiv:2303.14094v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Emilien Flayac, Karim Dahia, Bruno Hérissé, and Frédéric Jean, *Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear systems*, `arXiv:2303.14094v1` (2023).

### 1. Extra `1 / N` Prefactor in the Particle Empirical Mean (`sample.tex`, Section IV, line 228)

- **Source location**: `sample.tex`, Section IV, line 228.
- **Note**: In Section IV (lines 220–223), the particle filter weights $(\omega_k^l)_{l=1,\dots,N}$ are explicitly assumed nonnegative and normalized ($\sum_{l=1}^N \omega_k^l = 1$ — enforced at initialization $\omega_0^l = 1/N$ in Algorithm 1 line 253, after resampling $\omega_{i+1}^l = 1/N$ in line 267, and via $\omega_{i+1}^l = \tilde{\omega}_i^l / \sum_{j=1}^N \tilde{\omega}_i^j$ in line 269), and the empirical particle distribution is defined in equation `(\ref{particle_filter_dirac})` as
  $$\mu_k^N = \sum_{l=1}^N \omega_k^l \delta_{x_k^l}.$$
  On line 228, however, the empirical mean $\hat{x}_k^N$ of the filter (approximating $\hat{x}_k = E[X_k \mid I_k]$) is written with an additional $1 / N$ prefactor:
  $$\hat{x}_k^N = \frac{1}{N} \sum_{l=1}^N \omega_k^l x_k^l.$$
  Because $\sum_{l=1}^N \omega_k^l = 1$, the expectation of $\mu_k^N$ is $\int x\,\mathrm{d}\mu_k^N(x) = \sum_{l=1}^N \omega_k^l x_k^l$; multiplying by $1/N$ scales the conditional mean estimate by $1/N$ whenever $\int x\,\mathrm{d}\mu_k^N(x) \neq 0$ and $N \ge 2$ (for example, under uniform normalized weights $\omega_k^l = 1/N$, the displayed formula yields $\frac{1}{N^2}\sum_{l=1}^N x_k^l$ rather than the sample average $\frac{1}{N}\sum_{l=1}^N x_k^l$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2303_14094.errata_empirical_mean_prefactor_counterexample` (`Papers/arxiv_2303_14094/TerrainNavigation.lean`) proves on `DroneState = EuclideanSpace ℝ (Fin 6)` with $N = 2$, normalized uniform weights $\omega^l = 1/2$, and particles $x^1 = x^2 = e_0 = (1, 0, 0, 0, 0, 0)^T$ that $\int x\,\mathrm{d}\mu_k^2(x) = e_0$ whereas $\frac{1}{2}\sum_{l=1}^2 \omega^l x^l = \frac{1}{2} e_0 \neq \int x\,\mathrm{d}\mu_k^2(x)$.
  - `Papers.arxiv_2303_14094.particleEmpiricalMean` (`Papers/arxiv_2303_14094/ParticleFilter.lean`) defines $\hat{x}_k^N = \sum_{l=1}^N \omega_k^l x_k^l$, and `Papers.arxiv_2303_14094.integral_id_particleApproxMeasure` proves $\int x\,\mathrm{d}\mu_k^N(x) = \sum_{l=1}^N \omega_k^l x_k^l$.

## Source & Attribution

- **Title**: *Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear syst* (compiled paper title: *Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear systems*)
- **Author(s)**: Emilien Flayac, Karim Dahia, Bruno Hérissé, Frédéric Jean
- **Copyright**: Copyright © 2023 Emilien Flayac, Karim Dahia, Bruno Hérissé, Frédéric Jean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14094 (`arXiv:2303.14094v1`); DOI: https://doi.org/10.1109/CDC.2018.8619640; arXiv `math.OC` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2303_14094/` (and the companion general Markov-chain drift module `PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture hypotheses.

Section VI-B of `sample.tex` (`Numerical results`, Figures 1 and 2) reports empirical MATLAB/AMPL/Ipopt Monte Carlo simulation plots on an interpolated terrain map rather than mathematical theorems; the mathematical model of Section VI-A (6D bounded-control drone dynamics, exponential-norm Lyapunov potential, compact target ball, nonlinear terrain-height observation map, horizontal flat-terrain unobservability, and a concrete intended-domain verification of the geometric Foster–Lyapunov drift condition) is formalized in `TerrainNavigation.lean`.

See `## Formalization Notes` for a formalization note and compiling counterexample regarding the extra $1/N$ factor in the displayed particle empirical mean formula on line 228 of `sample.tex`.

## Module Map

- [`PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean): Paper-independent discrete-time geometric Foster–Lyapunov drift condition `ProbabilityTheory.Kernel.HasGeometricDrift` on general measurable spaces, rate monotonicity, multi-step expectation bounds along kernel powers and `TauCeti.Probability.markovChainLaw`, and Markov tail bounds.
- [`System.lean`](Papers/arxiv_2303_14094/System.lean): Sections II and III-A — Euclidean state/control/disturbance/observation spaces `StateVec`, controlled transition Markov kernel `controlledTransitionKernel`, observation Markov kernel `observationKernel`, Lebesgue likelihood density `HasObservationLikelihood`, information history `InformationVector`, nonlinear filtering prediction `filterPredict` ($G$) and Bayes update `filterUpdate` ($F$), multi-step open-loop prediction `openLoopPredict` ($\mu_{k+i\mid k}$), and recursive belief filter `filteredBelief` ($\mu_k$).
- [`ParticleFilter.lean`](Papers/arxiv_2303_14094/ParticleFilter.lean): Section IV and Algorithm 1 — normalized particle weights `IsNormalizedWeights`, empirical Dirac mixture `particleApproxMeasure` ($\mu_k^N$), empirical mean `particleEmpiricalMean` ($\hat{x}_k^N$) and its identity with $\int x\,\mathrm{d}\mu_k^N(x)$, and adaptive-resampling particle filter execution `particleFilterStep` / `particleFilterRun` with weight-normalization preservation.
- [`DualMPC.lean`](Papers/arxiv_2303_14094/DualMPC.lean): Section III-B — SMPC stage-cost decompositions (stabilizing/economic, LQG quadratic, experiment-design, Fisher information matrix cost via `InformationTheory.fisherMatrix`), belief-space problem $(P^k_C)$, and explicit dual problem $(P^k_{\mathrm{ex}})$.
- [`LyapunovDrift.lean`](Papers/arxiv_2303_14094/LyapunovDrift.lean): Section V-A — admissible state-feedback policies, closed-loop state-feedback Markov kernel, **Proposition 1** (`prop_drift`), and Markov/norm tail concentration bounds.
- [`RecedingHorizonControl.lean`](Papers/arxiv_2303_14094/RecedingHorizonControl.lean): Sections V-B and V-C — exact and scenario-sampled receding-horizon problem $(P^{k,N}_{\mathrm{ex}})$ with drift-constraint feasibility, and **Algorithm 2** (`\label{algo_fisher}`, Fisher/Lyapunov Output Feedback Control) with closed-loop control admissibility and weight normalization invariants.
- [`TerrainNavigation.lean`](Papers/arxiv_2303_14094/TerrainNavigation.lean): Section VI-A — 6D linear bounded-control TBN drone dynamics, $V(X) = e^{\|X\|}$, compact target ball, 4D terrain-altitude observation map, flat-terrain observation invariance, concrete 6D non-vacuity instantiation of geometric Foster–Lyapunov drift, and the compiling counterexample for `## Formalization Notes`.
- [`../arxiv-2303.14094.lean`](Papers/arxiv_2303_14094/): Top-level umbrella module re-exporting all paper modules.
