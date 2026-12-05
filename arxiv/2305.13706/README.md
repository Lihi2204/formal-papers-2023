# Semantic-Aware Transmission Scheduling: A Monotonicity-Driven Deep Reinforcement Learning Approach (`arXiv:2305.13706v1`)

Complete Lean 4 formalization of the mathematical definitions, structural lemmas, Bellman optimality equations, partial Q-function monotonicity theorems, partially monotonic critic neural network architectures, and intended-domain witnesses from Jiazheng Chen, Wanchun Liu, Daniel E. Quevedo, Yonghui Li, and Branka Vucetic, *"Semantic-aware Transmission Scheduling: a Monotonicity-driven Deep Reinforcement Learning Approach"* (`arXiv:2305.13706v1`).

All declarations live in `namespace Papers.«arxiv-2305.13706»` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Semantic-aware Transmission Scheduling: a Monotonicity-driven Deep Reinforcement Learning Approach*
- **Author(s)**: Jiazheng Chen, Wanchun Liu, Daniel Quevedo, Yonghui Li, Branka Vucetic
- **Copyright**: Copyright © 2023 Jiazheng Chen, Wanchun Liu, Daniel Quevedo, Yonghui Li, Branka Vucetic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13706 (`arXiv:2305.13706v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2305.13706v1`), the following minor source-text discrepancies were identified and resolved:

1. **Section V-A MA-DDPG output-sign projection claim (`main.tex:407`, `arXiv:2305.13706v1`)**:
   - Line 407 writes the hidden-to-output weight projection with an extra input subscript $\beta^{(2,3)}_{\bar{i},\bar{j}} \leftarrow \min(0, \beta^{(2,3)}_{\bar{i},\bar{j}})$ (for the single-indexed weight $\beta^{(2,3)}_{\bar{j}}$ defined at line 404) and states that restricting $\beta^{(1,2)}_{\bar{i},\bar{j}} \ge 0$ and $\beta^{(2,3)}_{\bar{j}} \le 0$ under sigmoid activation guarantees negative $Q$-value outputs.
   - Clamping the state branch guarantees that the state hidden-to-output contribution is non-positive (`Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.stateBranch_nonpos`), but leaves the action branch and output bias unconstrained. `Papers.«arxiv-2305.13706».exists_projected_maCritic_pos` exhibits a concrete projected critic, state, and action with strictly positive sigmoid output, while `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_neg_of_sigmoid` and `Papers.«arxiv-2305.13706».MonotoneArchitectureCritic.maCritic_nonpos_of_sigmoid` formalize the sharp sufficient conditions incorporating the action branch and output bias.

2. **LTI measurement equation (`main.tex:184`, Eq. (5), `arXiv:2305.13706v1`)**:
   - In the remote state estimation model of Section II-B, the measurement equation writes $\mathbf{z}_{n,t} = \mathbf{C}_n \mathbf{z}_{n,t} + \mathbf{v}_{n,t}$, repeating the measurement vector $\mathbf{z}_{n,t} \in \mathbb{R}^{c_n}$ in place of the process state $\mathbf{e}_{n,t} \in \mathbb{R}^{l_n}$ (which is dimensionally undefined whenever $c_n \neq l_n$, such as $l_n = 2, c_n = 1$ in Section VI). `Papers.«arxiv-2305.13706».ltiMeasurement` and `Papers.«arxiv-2305.13706».ltiMeasurementSeq` formalize the linear observation model $\mathbf{z}_{n,t} = \mathbf{C}_n \mathbf{e}_{n,t} + \mathbf{v}_{n,t}$.

3. **Trace operator in MSE cost (`main.tex:201`, Eq. (7), `arXiv:2305.13706v1`)**:
   - In the remote state estimation model of Section II-B, the MSE cost equation writes $g_n(\tau_{n,t}) \triangleq \operatorname{Tr}(\mathbf{P}_{n,t}) = f_n^{\tau_{n,t}}(\bar{\mathbf{P}}_n)$, omitting $\operatorname{Tr}(\cdot)$ on the right-hand side matrix. `Papers.«arxiv-2305.13706».LinearGaussianSensor.estMse` formalizes $g_n(\tau) = \operatorname{Tr}(f_n^\tau(\bar{\mathbf{P}}_n))$.

4. **Section VI quantized packet drop probability ordering (`main.tex:587` vs. `main.tex:158`, `arXiv:2305.13706v1`)**:
   - Section II-A (`main.tex:158`) specifies that a higher channel state index corresponds to a higher packet drop probability, whereas Section VI (`main.tex:587`) lists the five quantized drop probabilities in descending order ($0.2, 0.15, 0.1, 0.05, 0.01$). `Papers.«arxiv-2305.13706».benchmarkEnv` indexes `benchmarkDropProb` via `Fin.rev` so `dropProb_mono` holds.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`ChannelScheduling.lean`](Papers/arxiv_2305_13706/ChannelScheduling.lean) | Section II (Eqs. 1–4, 9–10) | Scheduling actions `SchedulingAction N M`, equivalence with `Fin M ↪ Fin N`, block-fading channel environments `ChannelEnvironment` and `independentChannelPMF` (Eq. 3), AoI evolution `nextAoI`, product transition kernel `stateTransitionPMF`, one-device expectation splitting `stateExpectation_split`, and semantic costs `SemanticCost N`. |
| [`RemoteEstimation.lean`](Papers/arxiv_2305_13706/RemoteEstimation.lean) | Section II-B, Example 1 (Eqs. 5–7) | LTI remote state estimation dynamics (`ltiStateTrajectory`, `ltiMeasurementSeq`, `localKalmanFilteredState`, `remoteMMSEEstimate`), Lyapunov prediction operator `lyapunovStep`, DARE update `dareUpdate` and steady-state invariance on `PaperLib.Probability.Filtering.KalmanRecursion`, Loewner monotonicity and trace MSE `estMse_mono`, heterogeneous `toSemanticCost`, and $L^2$ MMSE optimality `remoteMMSEEstimate_mmse_optimality`. |
| [`MDP.lean`](Papers/arxiv_2305_13706/MDP.lean) | Section III (Problem 1, Eqs. 8–14) & Section IV (Lemma 1, Eq. 15) | Extended-real discounted cost-to-go `infOptCostENN` and `problem1OptENN`, sub-geometric growth `SubgeometricCost`, finite- and infinite-horizon policy and optimal value functions (`policyV`, `policyQ`, `optV`, `optQ`), stationary optimal policy `optPolicy`, Problem 1 equivalence `optPolicy_minimizes_problem1CostENN`, Bellman equations and uniqueness (`optQ_eq_bellman`, `optQ_bellman_optimality`, `bellman_fixedPoint_unique`), AoI monotonicity of $V$ (`optV_updateAoI_le`), and DDPG TD error `tdErrorSq`. |
| [`Monotonicity.lean`](Papers/arxiv_2305_13706/Monotonicity.lean) | Section IV (Theorem 1, Theorem 2, Eqs. 16–37) & Section V-B2 (Eqs. 40, 42) | General Bellman-coupled and optimal-policy Q-function antitonicity w.r.t. AoI (`bellmanQ_antitone_aoi`, `optQ_antitone_aoi`), channel states (`bellmanQ_antitone_channel`, `bellmanQ_antitone_channel_vec`, `optQ_antitone_channel`, `optQ_antitone_channel_vec`), and joint states (`bellmanQ_antitone_state`, `optQ_antitone_state`), invariance on unscheduled links (`optQ_eq_of_ne_channel`, `optQ_eq_of_not_mem_effectiveIndexSet`), and the discrete-state Type II penalty bridge (`decodeState`, `optQEncoded`, `optQEncoded_typeIIPenalty_eq_zero`, `optQEncoded_stateIncrement_eq_zero_of_not_mem`). |
| [`CriticNetwork.lean`](Papers/arxiv_2305_13706/CriticNetwork.lean) | Section V (Eqs. 38–43, Fig. 2(a)–(b)) | Shallow monotone-architecture critic `MonotoneArchitectureCritic` (MA-DDPG) on `NeuralNetwork.AffineLayer`, architectural and strict state antitonicity (`maCritic_antitone_state`, `maCritic_strictAnti_state`), sigmoid sign conditions (`maCritic_neg_of_sigmoid`, `maCritic_nonpos_of_sigmoid`), deep critic `DeepCriticNetwork` on `NeuralNetwork.ANN`, Type I derivative penalty and backpropagation identity (`typeIPenalty`, `partialDerivCoord_eq_adjointAt`), Type II increment penalty (`typeIIPenalty`), effective coordinate set `effectiveIndexSet` (`card_effectiveIndexSet`), and regularized losses `typeILoss`, `typeIILoss`, and `batchLoss`. |
| [`Witnesses.lean`](Papers/arxiv_2305_13706/Witnesses.lean) | Section VI & Section V-A | Benchmark environment `benchmarkEnv` for $(N = 6, M = 3, \hat{h} = 5)$, stationary sensor `benchmarkSensor`, unstable 2D LTI sensor `unstableSensor` (`6 / 5 ∈ (1, 1.3)`, verified DARE fixed point, `SubgeometricCost unstableSensorCost (1 / 2)`), nontrivial weight-constrained critic `nontrivialCritic` and joint instantiation `exists_nontrivial_intendedDomain_system`, Section V-A output-sign counterexample `exists_projected_maCritic_pos`, and divergent-cost sharpness witness `exists_divergent_discounted_cost`. |
| [`../arxiv-2305.13706.lean`](Papers/arxiv_2305_13706/) | Umbrella | Top-level re-export of all modules above. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.«arxiv-2305.13706»'
```
