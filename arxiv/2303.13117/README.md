# Formalization of `arXiv:2303.13117v1`

**Title**: *RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research*
**Authors**: Ching Pui Wan, Tung Li, and Jason Min Wang (2023)
**Source**: [https://arxiv.org/abs/2303.13117](https://arxiv.org/abs/2303.13117) (`arXiv:2303.13117v1`)
**Umbrella module**: `Papers.arxiv_2303_13117` (`Papers/arxiv_2303_13117.lean`)

## Formalization Notes

**Source**: Ching Pui Wan, Tung Li, and Jason Min Wang, *"RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research"*, `arXiv:2303.13117v1` (2023-03-23), compiled from `main.tex`.

---

### 1. Horizon-Averaging Factor $1 / (T + 1)$ in Section 4.2, Equation (3)

- **Source location**: `main.tex`, lines 158–160 (`arXiv:2303.13117v1`, Section 4.2, Equation (3), ), referencing $J(\theta \mid s)$ from Section 4.1, Equation (1) (, lines 145–147).
- **Note**: Equation (1) defines the expected rollout return
  $$J(\theta \mid s) = \mathbb{E}_{\pi \sim p_\theta(\cdot \mid s)}[L(\pi \mid s)]$$
  where $\pi = (\pi_0, \pi_1, \dots, \pi_T)$ is a complete trajectory of $T + 1$ steps and $L(\pi \mid s) = \sum_{t=0}^T r(\pi_t \mid s_t)$ is the sum of step rewards. Equation (3) writes the step-wise policy gradient as
  $$\nabla_\theta J(\theta \mid s) = \mathbb{E}_{t \sim \{0\dots T\},\, \pi_t \sim p_\theta(\cdot \mid s_t)}\big[(L(\pi_t \mid s_t) - b(s_t))\,\nabla_\theta \log(p_\theta(\pi_t \mid s_t))\big],$$
  where $L(\pi_t \mid s_t) = \sum_{k=t}^T r(\pi_k \mid s_k)$ is the sum of future rewards from step $t$ and $b(s_t)$ is a causal state baseline. Because $\log p_\theta(\pi \mid s) = \sum_{t=0}^T \log p_\theta(\pi_t \mid s_t)$ is a sum over all $T + 1$ steps, the exact gradient $\nabla_\theta J(\theta \mid s)$ is the **sum** over $t \in \{0, \dots, T\}$ rather than the uniform expectation $\mathbb{E}_{t \sim \mathrm{Unif}\{0\dots T\}} = \frac{1}{T + 1} \sum_{t=0}^T$. Under the uniform distribution on $\{0, \dots, T\}$ (which corresponds to empirical minibatch averaging over collected environment steps in RL libraries), the right-hand side of Equation (3) equals $\frac{1}{T + 1} \nabla_\theta J(\theta \mid s)$, which differs from $\nabla_\theta J(\theta \mid s)$ whenever $T \ge 1$ and $\nabla_\theta J(\theta \mid s) \ne 0$ (in gradient-based training, the positive factor $\frac{1}{T + 1}$ simply rescales the effective step size $\eta$).
- **Lean counterexamples on genuine carriers**:
  - `Papers.arxiv_2303_13117.erratum_eq3_uniformStep_ne_exactGrad` (`Papers/arxiv_2303_13117/PolicyGradient.lean`): exhibits a normalized 2-step ($T = 1$, $T + 1 = 2$) differentiable softmax autoregressive rollout (`Papers.arxiv_2303_13117.twoStepSoftmaxProb`) with step rewards (`Papers.arxiv_2303_13117.twoStepReward`) such that at $\theta = 0$, for every causal state baseline $b$, $\nabla_\theta J(0) \ne 0$ and the uniform-step expectation `Papers.arxiv_2303_13117.stepwiseUniformExpectation` differs strictly from the exact gradient `Papers.arxiv_2303_13117.stepwiseScoreSum`.
  - `Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity` (`Papers/arxiv_2303_13117/EfficiencyPipeline.lean`, fourth conjunct): exhibits a concrete 3-city planar Euclidean TSP instance `Papers.arxiv_2303_13117.rlorWitnessTSP3 : Fin 3 → EuclideanSpace ℝ (Fin 2)` ($T = 2$, $T + 1 = 3$ steps) with masked softmax step policy `Papers.arxiv_2303_13117.rlorTSP3StepProb` and exact Euclidean TSP step rewards `Papers.arxiv_2303_13117.rlorTSP3StepReward` where $\nabla_\theta J(0 \mid s) \ne 0$ and $\mathbb{E}_{t \sim \mathrm{Unif}\{0,1,2\}}[\cdots] = \frac{1}{3} \nabla_\theta J(0 \mid s) \ne \nabla_\theta J(0 \mid s)$ for every causal baseline $b$.
- **Amended statements**:
  - `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_stepwiseSum` (`Papers/arxiv_2303_13117/PolicyGradient.lean`): proves in full Fréchet generality that $\nabla_\theta J(\theta \mid s)$ equals the sum `Papers.arxiv_2303_13117.stepwiseScoreSum` over $t \in \{0, \dots, T\}$.
  - `Papers.arxiv_2303_13117.smul_stepwiseUniformExpectation_eq_stepwiseScoreSum` (`Papers/arxiv_2303_13117/PolicyGradient.lean`): proves the exact scaling identity $(T + 1) \cdot \mathbb{E}_{t \sim \mathrm{Unif}\{0\dots T\}}[\cdots] = \nabla_\theta J(\theta \mid s)$ for all $T \in \mathbb{N}$ (reducing to equality at $T = 0$ via `Papers.arxiv_2303_13117.stepwiseUniformExpectation_zero`).

## Source & Attribution

- **Title**: *RLOR: A Flexible Framework of Deep Reinforcement Learning for Operation Research*
- **Author(s)**: Ching Pui Wan, Tung Li, and Jason Min Wang
- **Source**: [https://arxiv.org/abs/2303.13117](https://arxiv.org/abs/2303.13117) (formalized version: [`arXiv:2303.13117v1`](https://arxiv.org/abs/2303.13117v1), 2023-03-23)
- **Copyright**: Copyright © 2023 Ching Pui Wan, Tung Li, and Jason Min Wang (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2303_13117.lean` and `Papers/arxiv_2303_13117/*.lean`) and accompanying `README.md` is an AI-generated formalization adapted from the source preprint: mathematical models, algorithms, architectures, and structural claims were translated into Lean 4 declarations with machine-checked proofs (with formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Mathematical Overview

This directory formalizes the mathematical content of `arXiv:2303.13117v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported
`megatheorem`s, and zero open-conjecture assumptions:

- **Formalized mathematical scope (Sections 1, 3–8 & Appendices A–C)**: constructive Euclidean
  Traveling Salesman Problem (TSP) and Capacitated Vehicle Routing Problem (CVRP) environments on
  `EuclideanSpace ℝ (Fin 2)`, CleanRL-to-Attention-Model observation/mask adapters, `M × N`
  bi-level environment vectorization, masked softmax probability mass functions, `C * tanh` logit
  clipping and anti-collapse ratio bounds, $S_n$-equivariant multi-head self-attention encoders and
  $S_n$-invariant graph pooling, the refactored Backbone–Actor–Critic Attention Model vs. recurrent
  LSTM Pointer Network, cached-encoder forward and Fréchet-derivative backpropagation equivalence
  (plus the detached-encoder zero-gradient obstruction), parallel multi-trajectory decoding,
  Equations (1)–(3) REINFORCE and causal step-wise policy gradients, variance-minimizing scalar
  baselines, Critic / Greedy-Rollout / POMO `(N - 1) / N` multi-start baselines, A2C telescoping
  advantages, PPO clipped surrogate bounds, Greedy / POMO Multi-Greedy / Sampling / Beam Search /
  Active Search / exact Depth-First Branch-and-Bound search algorithms, minibatch partitioning,
  Adam (`η = 10⁻³`) hyperparameter admissibility, and optimality-gap / speedup calculus.
- **Empirical hardware measurements outside formal theorem scope**: Section 2 (narrative survey of
  related literature) and the empirical single-GPU Titan RTX wall-clock timings and stochastic
  10,000-instance training benchmark curves in Section 8 (Tables 2–5) are experimental hardware
  measurements rather than deductive theorems; the algebraic batch decompositions, optimality-gap
  orderings, and speedup ratios reported in Section 8 are formalized in `EfficiencyPipeline.lean`
  and `SearchDecoding.lean`.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2303_13117/RoutingEnv.lean` | CleanRL `0/1` to `Bool` action-mask involution (`actionMaskEquiv`), Euclidean TSP environment (`TSPState`, `tspStep`, `tspTourLength`, `tspOptLength`, cyclic rotation and $S_n$-relabeling invariance, multi-start optimality), Euclidean CVRP environment (`CVRPInstance`, `CVRPState`, `cvrpWrapperRemainingCapacity_eq`, feasibility preservation, `≤ 2n`-step Lyapunov termination), `GymEnv`-to-`RequiredEnv` rollout adapter, `M × N` bi-level vectorization (`biLevelEquiv`, `biLevelStaticSavingFraction`), and planar benchmarks (`benchmarkTSP4`, `benchmarkCVRP3`). |
| `Papers/arxiv_2303_13117/AttentionArch.lean` | Masked softmax `PMF` (`maskedSoftmax`, `maskedSoftmaxPMF`, reduction to `ProbabilityTheory.gibbsWeight`), scaled and `C * tanh`-clipped dot-product compatibility with `exp(±2C)` probability-ratio bounds, multi-head attention convex-hull containment, residual MHA encoder $S_n$-equivariance (`mhaEncoderEval_comp_perm`) and $S_n$-invariant graph mean pooling (`graphMeanEmbed_comp_perm`), refactored Backbone–Actor–Critic glimpse model (`RefactoredAttentionWeights`), parallel multi-query decoding (`parallelDecodeProbs_eq_single`), Pointer Network LSTM recurrence, cached-encoder Fréchet chain-rule exactness (`fderiv_cachedEncoderRolloutLoss_eq_sum_recomputed`), and detached-encoder zero-gradient witness (`exists_cached_vs_detached_fderiv_ne`). |
| `Papers/arxiv_2303_13117/PolicyGradient.lean` | Autoregressive trajectory factorization and normalization (`rolloutProb`, `sum_rolloutProb_eq_one`), Equations (1)–(2) REINFORCE Fréchet gradient theorem (`hasFDerivAt_expectedReturn_eq_reinforceGrad`), return-maximization vs cost-minimization duality, variance-minimizing scalar baseline (`optimalScalarBaseline`), Critic / Greedy-Rollout paired-test / POMO `(N - 1) / N` baselines (`sum_prod_smul_pomoBatchGrad`), causal step-wise reward-to-go policy gradient (`hasFDerivAt_expectedReturn_eq_stepwiseSum`), Equation (3) `1 / (T + 1)` normalization relation and witness (`erratum_eq3_uniformStep_ne_exactGrad`), A2C telescoping TD residuals, and PPO clipped surrogate pessimistic bounds (`ppoClippedTerm_le_mul`). |
| `Papers/arxiv_2303_13117/SearchDecoding.lean` | Deterministic tie-broken greedy decoding and logit-argmax invariance (`greedyFeasibleAction_maskedSoftmax_clippedDotScore`), POMO Multi-Greedy TSP decoding, tour-length and `Optimization.optimalityGap` dominance (`optimalityGap_multiGreedyTSPLength_le`), planar 4-city strict separation (`multiGreedyWitness_strict_separation`), best-of-`N` sampling monotonicity and `(1 - p_{\mathrm{opt}})^N` miss-probability decay, Beam Search log-probability exactness and wide-beam optimality, Active Search incumbent monotonicity and strict small-step expected-cost descent, and Depth-First Branch-and-Bound exactness (`dfBnB_exact_of_monotone_partialCost`, `dfBnB_tsp_exact`, `dfBnB_cvrp_exact`) with negative-edge sharpness counterexample (`exists_dfBnB_suboptimal_of_nonmonotone`). |
| `Papers/arxiv_2303_13117/EfficiencyPipeline.lean` | Minibatch partition identity (`mean_minibatchMean_eq_batchMean`) and TSP50 batch arithmetic (`1024 × 51 = 8 × 6528`), Adam `η = 10⁻³` admissibility (`rlorAdamParams_isAdmissible`), combined cached-encoder + parallel-decoding + `M × N` vectorization equivalence and `2549 / 2550` encoder-call saving (`rlorCombinedForward_eq_refactoredStepForward`, `rlorCombinedSavingFraction_rlor50`), end-to-end Refactored Attention TSP Hamiltonian support and $S_n$-invariance of expected tour length (`attentionTSPRolloutProb_pos_iff_bijective`, `attentionTSPExpectedLength_comp_perm`), dynamic Attention CVRP termination (`attentionCVRP_support_rollout_terminates`), Section 8 speedup/gap relations, and joint intended-domain non-vacuity (`rlor_intended_domain_joint_nonvacuity`). |
| `Papers/arxiv_2303_13117.lean` | Top-level umbrella module re-exporting all five submodules. |
| `## Formalization Notes` | Normalization note and Euclidean TSP counterexample for the $1 / (T + 1)$ uniform-step expectation factor in Section 4.2, Equation (3). |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2303.13117v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1 (set-input permutation invariance & `8×` speedup) | `Papers.arxiv_2303_13117.tspOptLength_comp`, `Papers.arxiv_2303_13117.mhaEncoderEval_comp_perm`, `Papers.arxiv_2303_13117.attentionTSPExpectedLength_comp_perm`, `Papers.arxiv_2303_13117.rlorSpeedupRatio_headlines` | Proves end-to-end $S_n$-invariance of optimal and expected Attention-TSP tour lengths on `EuclideanSpace ℝ (Fin 2)` and `25 / 3 > 8`. |
| Section 3 & Appendix B | `Papers.arxiv_2303_13117.maskedSoftmaxPMF`, `Papers.arxiv_2303_13117.clippedDotScore`, `Papers.arxiv_2303_13117.RefactoredAttentionWeights`, `Papers.arxiv_2303_13117.refactoredStepForward`, `Papers.arxiv_2303_13117.LSTMCellWeights`, `Papers.arxiv_2303_13117.exists_cached_vs_detached_fderiv_ne` | Models Backbone, Actor `PMF`, glimpse Critic MLP, `C * tanh` logit clipping with `exp(±2C)` anti-collapse bounds, Pointer Network LSTM recurrence, and zero encoder gradient under detached observation passing. |
| Section 4.1 & Appendix A.1–A.3 | `Papers.arxiv_2303_13117.expectedReturn`, `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_reinforceGrad`, `Papers.arxiv_2303_13117.ascent_expectedReturn_neg_eq_descent_expectedCost`, `Papers.arxiv_2303_13117.reinforceEstimatorVar_eq_optimalScalarBaseline_add_sq`, `Papers.arxiv_2303_13117.sum_prod_smul_pomoBatchGrad` | Full Fréchet REINFORCE gradient with baseline, return/cost gradient duality, variance-minimizing scalar baseline, Critic/Greedy paired-test baselines, and exact `(N - 1) / N` expectation for POMO's shared baseline. |
| Section 4.2 (, Advantage & PPO) | `Papers.arxiv_2303_13117.hasFDerivAt_expectedReturn_eq_stepwiseSum`, `Papers.arxiv_2303_13117.smul_stepwiseUniformExpectation_eq_stepwiseScoreSum`, `Papers.arxiv_2303_13117.erratum_eq3_uniformStep_ne_exactGrad`, `Papers.arxiv_2303_13117.sum_tdAdvantage_one`, `Papers.arxiv_2303_13117.ppoClippedTerm_le_mul` | Proves exact causal step-wise reward-to-go policy gradient, documents the `1 / (T + 1)` uniform-step normalization factor (see `## Formalization Notes`), telescoping TD residuals, and PPO pessimistic lower bound. |
| Section 5 ( — TSP, CVRP, `GymEnv` / `stateWrapper`) | `Papers.arxiv_2303_13117.actionMaskEquiv`, `Papers.arxiv_2303_13117.sum_tspStepCost_eq_tspTourLength`, `Papers.arxiv_2303_13117.cvrpWrapperRemainingCapacity_eq`, `Papers.arxiv_2303_13117.cvrpAllFinished_cvrpRolloutState`, `Papers.arxiv_2303_13117.cachedEnvRollout_eq` | Proves step-reward sum = negative cyclic Euclidean tour length, `0 - (-load) = load`, CVRP `≤ 2n`-step termination, and stateful `GymEnv`-to-`RequiredEnv` rollout equivalence. |
| Section 6 & Appendix A.4 ( — Decoding & Exact Search) | `Papers.arxiv_2303_13117.greedyFeasibleAction_maskedSoftmax_clippedDotScore`, `Papers.arxiv_2303_13117.optimalityGap_multiGreedyTSPLength_le`, `Papers.arxiv_2303_13117.multiGreedyWitness_strict_separation`, `Papers.arxiv_2303_13117.tendsto_sum_prod_miss_zero`, `Papers.arxiv_2303_13117.beamSearch_exact_of_wide`, `Papers.arxiv_2303_13117.dfBnB_exact_of_monotone_partialCost`, `Papers.arxiv_2303_13117.dfBnB_tsp_exact`, `Papers.arxiv_2303_13117.dfBnB_cvrp_exact` | Proves Greedy logit-argmax equivalence, Multi-Greedy dominance + planar 4-city strict improvement, best-of-`N` sampling convergence, Beam/Active Search guarantees, and exactness of policy-guided Depth-First Branch-and-Bound on Euclidean TSP and CVRP. |
| Section 7 & Appendix C | `Papers.arxiv_2303_13117.fderiv_cachedEncoderRolloutLoss_eq_sum_recomputed`, `Papers.arxiv_2303_13117.mean_minibatchMean_eq_batchMean`, `Papers.arxiv_2303_13117.parallelDecodeProbs_eq_single`, `Papers.arxiv_2303_13117.biLevelEquiv`, `Papers.arxiv_2303_13117.rlorCombinedForward_eq_refactoredStepForward`, `Papers.arxiv_2303_13117.rlorCombinedSavingFraction_rlor50` | Proves cached-encoder chain-rule exactness (`50 / 51` step saving), `1024 × 51 = 8 × 6528` minibatch unbiasedness, parallel multi-query decoding, `M × N` bi-level rollout isomorphism, and `2549 / 2550` combined encoder-call reduction. |
| Section 8 ( — Adam, Gaps & Intended-Domain Instantiation) | `Papers.arxiv_2303_13117.rlorAdamParams_isAdmissible`, `Papers.arxiv_2303_13117.rlorSection8_optimalityGaps`, `Papers.arxiv_2303_13117.rlor_intended_domain_joint_nonvacuity` | Verifies Adam (`η = 10⁻³`) admissibility, Section 8 `Optimization.optimalityGap` orderings, and joint non-vacuity of the complete Attention–Actor–Critic–PPO–Adam pipeline on planar Euclidean TSP and CVRP instances. |
