# Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning (`arXiv:2304.07278v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`namespace Papers.arxiv_2304_07278`) of the full paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning*
- **Author(s)**: Gen Li, Yuling Yan, Yuxin Chen, Jianqing Fan
- **Copyright**: Copyright © 2023–2024 Gen Li, Yuling Yan, Yuxin Chen, Jianqing Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07278v2 (`arXiv:2304.07278v2`, updated 2024-05-23); DOI: https://doi.org/10.1287/moor.2024.0538; *Mathematics of Operations Research*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notation Notes

All compiled definitions, algorithms, lemmas, and theorems in `arXiv:2304.07278v2` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following implicit conventions and minor typographical slips in the source preprint are clarified in the formalization without altering any theorem statement:

- **Active-cell guard (`1 ≤ Nhat`) in Lemmas 3 and 5**: In the empirical variance and uniform `‖V‖_∞ ≤ H` concentration bounds (`measureReal_singleReward_pessimism_and_variance_le`, `measureReal_rewardFree_uniform_tape_concentration_le`), the formalization makes explicit the active-cell domain guard `1 ≤ Nhat h s a`, avoiding division by zero when a state-action pair has zero trimmed samples (where the VI-LCB penalty saturates at `H`).
- **Order-preserving Stage 2 subsampling**: In Algorithm 1 Stage 1.2 and Stage 2 (`StageOneSampling.lean`, `MainResults.lean`), the formalization retains the first `Nhat h s a` visits in episode order rather than subsampling uniformly at random. Because Stage 1.2 episodes are i.i.d., order-preserving subsampling is distributionally identical to random subsampling (`stageOneTwoJointPMF_map_runEpisodes`).
- **Telescoping base term in Lemma 4 (`analysis.tex`, Step 2.1, l. 559)**: The intermediate telescoping display for `d̂_{h+1}^π(s, a) - d_{h+1}^π(s, a)` omits the initial-step discrepancy term; the formalization tracks this term explicitly as `initPropErr` in `stageOneOneEmpOcc_sub_detOcc_eq` and absorbs it within the `(1 / 2) * d + ξ / (8 * N)` budget.
- **Step-index subscript in Lemma 4 (`analysis.tex`, Step 2.2, ll. 703–704, 714, 720)**: The intermediate display bounding `∑_{s, a} e_{h+1}^π(s, a)` and the accompanying step-`j` Frank–Wolfe optimality and stopping-rule inequalities print `d̂_h^{π'}` where the step index is `j`.
- **Index and constant in Theorem 3 (`analysis.tex`, Step 2, l. 237)**: The intermediate regret-decomposition display prints `e_{h+1}^{π^⋆}(s, a) + ξ / N` where the occupancy error bound of Lemma 4 gives `e_h^{π^⋆}(s, a)` and `ξ / (4 N)`.
- **Horizon exponent in Theorem 3 (`analysis.tex`, Step 4, l. 429)**: The inline lower bound for `N` prints `H^7` instead of `H^9` (Theorem 3 and Lemma 4 state `H^9` correctly).
- **Logarithmic factor in the Bernstein penalty (`offline-algorithm.tex`, ll. 51–54 and 58–61)**: The displayed bonus `b_h(s, a)` prints `log(HSA / δ)`, whereas `analysis.tex` and `analysis_free.tex` use `L = log(KH / δ)`; the formalization uses `L = log(KH / δ)` consistently across the algorithm and concentration proofs.

## Source-to-Lean Correspondence

| Compiled source item | Source location | Lean declaration(s) |
|:--- |:--- |:--- |
| Algorithm 1 (Two-stage exploration and planning) | `algorithm.tex:227-274` | `algMainStageOnePMF`, `algMainPolicy`, `algMainTotalEpisodes` |
| Algorithm 2 (Step-`h` Frank–Wolfe subroutine) | `algorithm.tex:279-314` | `algSubroutineStepDP`, `algSubroutineStep`, `algSubroutineStepTmax`, `optPolicyStep` |
| Algorithm 3 (Behavior-policy Frank–Wolfe subroutine) | `algorithm.tex:318-363` | `algSubroutineBehaviorDP`, `algSubroutineBehavior`, `algSubroutineBehaviorTmax`, `optPolicyFull` |
| Algorithm 4 (Pessimistic model-based offline VI-LCB) | `offline-algorithm.tex:69-98` | `offlinePolicy`, `offlineValue`, `offlineQValue`, `offlinePenalty` |
| Lemma 1 (Frank–Wolfe iteration complexity) | `algorithm.tex:548-552`, `proof-iteration-complexity.tex:2-58` | `algSubroutineStep_terminates`, `algSubroutineBehavior_terminates`, `exists_le_isFrankWolfeStopped_frankWolfeState`, `isFrankWolfeStopped_frankWolfeRun` |
| Stopping-rule near-optimality | `analysis.tex:79-84` | `algSubroutineStepDP_empOcc_ratio_le`, `algSubroutineBehaviorDP_empOcc_ratio_le`, `stageOneTwoBehaviorPolicy_near_optimal` |
| Lemma 2 (Kiefer–Wolfowitz log-design optimality) | `algorithm.tex:703-710` | `kieferWolfowitz_mdp_ratio_le`, `kieferWolfowitz_mdp_firstVar_le`, `logDesignRatio_le_card_of_isMaxOn`, `logDesignRatioPMF_le_card_of_isMaxOn` |
| Theorem 1 (Reward-agnostic RL) | `main-results.tex:7-28` | `thm_main`, `sampleComplexity_rewardAgnostic_le` |
| Theorem 2 (Reward-free RL) | `main-results.tex:56-76` | `thm_main_RFE`, `sampleComplexity_rewardFree_le` |
| Theorem 3 (Single-reward RL) | `analysis.tex:9-27` | `thm_main_single` |
| Lemma 3 (Model-based offline RL guarantees) | `analysis.tex:98-121` | `policyVInitial_optDetPolicy_sub_detPolicyV_le_sum_penalty`, `offlineQValue_le_bellman`, `bellman_sub_offlineQValue_le_two_mul_offlinePenalty`, `measureReal_singleReward_pessimism_and_variance_le` |
| Lemma 4 (Empirical occupancy estimation accuracy) | `analysis.tex:142-169` | `lemma_occupancy_explicit`, `lemma_occupancy` |
| Lemma 5 (Reward-free uniform concentration) | `analysis_free.tex:10-24` | `iIndepFun.measureReal_uniform_linf_concentration_le`, `measureReal_rewardFree_uniform_tape_concentration_le`, `measureReal_rewardFree_all_rewards_pessimism_le` |

## Module Map

- `Papers/arxiv_2304_07278/LogDesign.lean` — Regularized log-design objective and Kiefer–Wolfowitz duality (Lemma 2).
- `Papers/arxiv_2304_07278/FrankWolfe.lean` — Frank–Wolfe exploration subroutines (Algorithms 2 and 3), iteration-complexity bounds (Lemma 1), and `lowerSampleBoundNat`.
- `Papers/arxiv_2304_07278/CategoricalWeights.lean` — Categorical empirical mean/variance and single-function empirical Bernstein bounds.
- `Papers/arxiv_2304_07278/CategoricalConcentration.lean` — Uniform `‖V‖_∞ ≤ H` Bernstein concentration and Bernoulli visit-count lower tails.
- `Papers/arxiv_2304_07278/OfflineRL.lean` — Pessimistic model-based offline VI-LCB (Algorithm 4), transition-tape empirical kernel, and schedule bounds.
- `Papers/arxiv_2304_07278/OfflineConcentration.lean` — Single-reward and reward-free offline pessimism and variance concentration (Lemmas 3 and 5).
- `Papers/arxiv_2304_07278/FiniteHorizonMDP.lean` — Inhomogeneous finite-horizon MDPs, trajectory PMFs, occupancies, VI-LCB regret decomposition, and Bellman total variance.
- `Papers/arxiv_2304_07278/EmpiricalOccupancy.lean` — Stage 1.1 thresholded empirical transition kernel, recursive empirical occupancies, active set `I_h`, and quadratic bootstrap tools.
- `Papers/arxiv_2304_07278/AugmentedMDP.lean` — Augmented absorbing MDPs `M_b` and `M_b^h`, policy extension/restriction, DP-wired Frank–Wolfe subroutines (`algSubroutineStepDP`, `algSubroutineBehaviorDP`), and exploration ratio bounds.
- `Papers/arxiv_2304_07278/OccupancyLemma.lean` — Sequential Stage 1.1 sampling PMF `stageOneOnePMF` (`N` initial states plus `H - 1` exploration rounds, `N * H` episodes), empirical mixture occupancies, and round equivalence.
- `Papers/arxiv_2304_07278/OccupancyDecomposition.lean` — Exact telescoping identity (`initPropErr`, `betaStepTerm`, `stageOneOneLowVisitErr`), prefix congruences, and summand bounds.
- `Papers/arxiv_2304_07278/OccupancyConcentration.lean` — Inductive Stage 1.1 concentration proving Lemma 4 (`lemma_occupancy_explicit`, `lemma_occupancy`).
- `Papers/arxiv_2304_07278/MasterRegret.lean` — Deterministic regret bound and quadratic bootstrap unifying single-reward (`κ = 1`) and reward-free (`κ = |S|`) regimes.
- `Papers/arxiv_2304_07278/StageOneSampling.lean` — Stage 1.2 behavior policy, visit-count lower-tail concentration, and exact joint slot-machine coupling to `transitionTapeMeasure`.
- `Papers/arxiv_2304_07278/StageTwoOffline.lean` — Conditional Stage 2 regret transfer joining `MasterRegret` and offline concentration.
- `Papers/arxiv_2304_07278/MainResults.lean` — Full two-stage Algorithm 1, Theorems 1–3 (`thm_main`, `thm_main_RFE`, `thm_main_single`), sample-complexity bounds, and non-vacuity witness.
