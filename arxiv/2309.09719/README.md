# FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data (`arXiv:2309.09719v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`).

## Source & Attribution

- **Title**: *FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data*
- **Author(s)**: Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao
- **Copyright**: Copyright © 2023 Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.09719 (`arXiv:2309.09719v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, algorithm, assumption, technical lemma, theorem, corollary, and communication-complexity remark in the compiled manuscript (`0-main.tex` through `6-Appendix-3.tex`; `4.5-proof_sketch.tex` is uncompiled and `5-Experiments.tex` reports empirical benchmarks) is formalized `sorry`-free in `namespace Papers.arxiv_2309_09719` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems.

All results operate on shared canonical carriers: parameter vectors in `EuclideanSpace ℝ (Fin d)`, `L`-smoothness via `TauCeti.HasLipschitzGrad`, product probability spaces via `Measure.infinitePi` and `ProbabilityTheory.iIndepFun`, convergence rates via `Asymptotics.IsBigO`, and adaptive round counts via `Real.lambertW`.

Four mathematical discrepancies in the literal printed preprint text (explicitly required `ε ≤ G_inf`, `ε^3` vs. `ε^4` denominators and factored `d` in the residual `Φ`, the restart-momentum `Z_r` extrapolation jump, and `max_{t < T} K_t` vs. `K_{T-1}` on non-monotone schedules) are verified by compiling counterexamples in `Counterexamples.lean` and repaired in the convergence modules; see [Formalization Notes](#formalization-notes) for exact details.

## Module Map

| Module | Source Correspondence | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2309_09719/Defs.lean) | `3-Localamsgrad.tex`, `4-Analysis.tex` Assumptions & Remark 2, `6-Appendix.tex:677-753` | `globalObj`, `localStep`, `serverUpdate`, `roundState`, `realizedGrad`, `cumSteps`, `flatX`, `flatZ`, `data_heterogeneity_bound`, `sum_Icc_cumSteps_eq` |
| [MomentumBounds.lean](Papers/arxiv_2309_09719/MomentumBounds.lean) | `6-Appendix.tex:642-672, 869-876, 933-950` | `norm_ofLp_localM_le`, `localVHat_bounds`, `localEta_bounds`, `localVHat_mono_k`, `flatVHatBar_mono` |
| [VariationBounds.lean](Papers/arxiv_2309_09719/VariationBounds.lean) | `6-Appendix.tex:756-1184`, `6-Appendix-2.tex:119-184`, `6-Appendix-3.tex:164-310` | `sum_Icc_norm_l1_flatVHat_diff_le`, `sum_Icc_pred_norm_l1_flatVHat_sub_bar_le`, `sum_sum_norm_sq_flatVHat_diff_le`, `sum_Icc_pred_norm_sq_flatVHat_sub_bar_le` |
| [ClientDrift.lean](Papers/arxiv_2309_09719/ClientDrift.lean) | `6-Appendix.tex:1188-1286`, `6-Appendix-3.tex:314-411` | `norm_sq_flatZ_sub_flatXBar_le`, `avg_norm_sq_flatXBar_sub_flatX_le`, `norm_sq_localX_sub_roundState_x_le`, `norm_sq_barLocalX_sub_roundState_x_le` |
| [ScheduleComplexity.lean](Papers/arxiv_2309_09719/ScheduleComplexity.lean) | `4-Analysis.tex:63-66, 117-133`, `6-Appendix-3.tex:414-423` | `maxStepsBefore`, `adaptive_bound_eventually_le_inv_sqrt`, `const_bound_eventually_le_inv_sqrt`, `fixedIntervalRounds`, `fixed_interval_comm_complexity_le_of_le`, `lambertW_rate_eq_iff`, `adaptiveDiscreteRounds`, `adaptive_discrete_comm_complexity_eventually_le` |
| [StepDecoupling.lean](Papers/arxiv_2309_09719/StepDecoupling.lean) | `6-Appendix.tex:154-248, 408-617` measurability | `pastSampleSet`, `factorsThroughSamples_flatX_of_pos`, `factorsThroughSamples_flatVHat_pred`, `measurable_flatZ_all` |
| [StochasticStep.lean](Papers/arxiv_2309_09719/StochasticStep.lean) | `6-Appendix.tex:157-186, 528-586` (`Lemma 1`, `Lemma 2`) | `flatZ_add_one_sub`, `integral_step_decouple`, `expected_norm_sq_avg_hadamard_flatG_flatTheta_le`, `expected_avg_norm_sq_flatXBar_sub_flatX_le` |
| [OneStepTerms.lean](Papers/arxiv_2309_09719/OneStepTerms.lean) | `6-Appendix.tex:205-248, 408-617`, `6-Appendix-3.tex:24-40` | `expected_A1_le`, `expected_A2_le`, `expected_A3_sharp_le`, `expected_A4_le`, `expected_momentumDiff_inner_le` |
| [OneStepDescent.lean](Papers/arxiv_2309_09719/OneStepDescent.lean) | `6-Appendix.tex:249-387`, `6-Appendix-3.tex:41-137` | `expected_one_step_flatZ_descent`, `expected_grad_norm_sq_step_sharp_le`, `expected_avg_grad_norm_sq_syncAverage_le` |
| [Counterexamples.lean](Papers/arxiv_2309_09719/Counterexamples.lean) | Non-vacuity witness and discrepancy disproofs E1–E4 | `witnessObj`, `witnessMeasure`, `witnessLogSchedule`, `witness_joint_assumptions_satisfied`, `counterexample_eps_gt_G_inf_bounds_and_phi`, `counterexample_theorem1_printed_eps4_exponent`, `counterexample_restart_momentum_lemma1_and_eq55`, `counterexample_adaptive_nonmonotone_KT_pred` |
| [RestartMomentum.lean](Papers/arxiv_2309_09719/RestartMomentum.lean) | `4-Analysis.tex:93-105`, `6-Appendix-2.tex:3-72` (Corollary 2) | `roundState_succ_x_sub_restartZero`, `restart_momentum_convergence_bound`, `restart_momentum_linear_speedup_uniform`, `restart_momentum_linear_speedup`, `witness_restart_momentum_linear_speedup` |
| [Convergence.lean](Papers/arxiv_2309_09719/Convergence.lean) | `4-Analysis.tex:37-66, 107-113`, `6-Appendix.tex:188-400`, `6-Appendix-2.tex:74-190` | `fixedIntervalPhi`, `sync_convergence_bound`, `full_client_convergence_bound`, `maximize_second_moment_convergence_bound`, `full_client_rate_bound`, `full_client_linear_speedup_uniform`, `full_client_linear_speedup`, `maximize_second_moment_linear_speedup`, `full_client_accuracy_rounds`, `witness_full_client_linear_speedup` |
| [AdaptiveInterval.lean](Papers/arxiv_2309_09719/AdaptiveInterval.lean) | `4-Analysis.tex:117-133`, `6-Appendix-3.tex:15-159, 414-423` (Theorem 2 & Remark 4) | `adaptive_interval_convergence_bound`, `adaptive_interval_convergence_bound_of_mono`, `adaptive_interval_rate_bound`, `adaptive_interval_linear_speedup_uniform`, `adaptive_interval_linear_speedup`, `adaptive_interval_log_schedule_rate`, `adaptive_interval_comm_complexity_uniform`, `adaptive_interval_comm_complexity`, `witness_adaptive_interval_linear_speedup`, `witness_adaptive_interval_log_schedule_rate` |

## Intended-Domain Non-Vacuity

`Papers.arxiv_2309_09719.witness_joint_assumptions_satisfied` (in [Counterexamples.lean](Papers/arxiv_2309_09719/Counterexamples.lean)) constructs a concrete two-client (`N = 2`), two-dimensional (`d = 2`) smooth non-convex heterogeneous federated problem (`witnessObj`, Lipschitz constant `L = 1/4`, `witnessObj 0 ≠ witnessObj 1`, non-convexity proved in `not_convexOn_globalObj_witnessObj`) equipped with an infinite product probability measure `witnessMeasure := Measure.infinitePi ...`, i.i.d. stochastic gradient samples `witnessGradSample` of positive variance `1/32 ≤ (1/4)^2`, uniform `L^∞` bound `1/2`, and monotone logarithmic local-step schedule `witnessLogSchedule t := max 1 ⌈Real.log t⌉₊`. Every linear-speedup corollary (`witness_full_client_linear_speedup`, `witness_restart_momentum_linear_speedup`, `witness_adaptive_interval_linear_speedup`, `witness_adaptive_interval_log_schedule_rate`) is instantiated directly on this non-degenerate object.

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source (`0-main.tex` through `6-Appendix-3.tex`) of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`). Every item below is demonstrated by a compiling counterexample on genuine smooth non-convex `EuclideanSpace ℝ (Fin d)` carriers in [Counterexamples.lean](Papers/arxiv_2309_09719/Counterexamples.lean) and is resolved in the convergence proofs.

### 1. Implicit Side Condition `ε ≤ G_inf`

- **Compiled locations**: Assumption 3, Theorem 1, and Theorem 2 (`4-Analysis.tex:5-16, 37-54, 117-125`); Lemmas 4, 5, 19, and 20 (`6-Appendix.tex:657-669, 972, 1017`); and Lemmas 32–35 (`6-Appendix-3.tex:183, 229, 260, 283`).
- **Discrepancy**: Standing Assumption 3 requires `|(g_{i,t})_j| ≤ G_inf` and `‖∇ f_i(x)‖_∞ ≤ G_inf`, without explicitly requiring `ε ≤ G_inf`. Because the initial second-order accumulator is `vHat_{-1} = ε²` (`3-Localamsgrad.tex:30`), choosing `ε > G_inf` forces `vHat_{r,i} = ε² > G_inf²`, which violates `vHat_{r,i} ≤ G_inf²`, `1 / G_inf ≤ η_{r,i}`, both `(G_inf² - ε²)` variation bounds, and the stated residual `Φ` in Theorem 1 (several terms in `printedFixedIntervalPhi` become negative).
- **Counterexample**: `counterexample_eps_gt_G_inf_bounds_and_phi` constructs a smooth non-convex two-client instance (`N = 2`, `d = 1`, `K = 1`, `T = 1`, `L = 1/10`, `G_inf = 1/10`, `ε = 1`, `σ = 0`, `β₁ = 1/2`, `β₂ = 1/2`, `α = 1/10`) satisfying all standing hypotheses while violating all four intermediate bounds and the printed Theorem 1 inequality (`printedFixedIntervalPhi`).
- **Repair**: Formalizations of the momentum/variation bounds and main convergence theorems carry the explicit hypothesis `hεG : ε ≤ G_inf`.

### 2. Printed `ε^4` Exponent and Unfactored `d` in Theorem 1 / Appendix 1 / Appendix 3

- **Compiled locations**: Theorem 1 (`4-Analysis.tex:47-48`), Appendix 1 (`6-Appendix.tex:197-198, 225, 273, 378, 381, 396`), and Appendix 3 (`6-Appendix-3.tex:130, 133, 147-149`).
- **Discrepancy**: In the printed formula for `Φ` (and its Appendix 1/3 counterpart), the two `α²` error terms carry `ε^4` in the denominator rather than `ε^3`, and the client-drift coefficient writes `(1 + 4 K² (1 - β₁)² d)` rather than factoring `d` outside `1 + 4 K² (1 - β₁)²`. Even under `0 < ε ≤ G_inf` and `α ≤ 3 ε / (20 L)`, the `ε^4` denominator strictly underestimates the `1 / ε³` drift/extrapolation error when `ε > 1`. (Additionally, `4-Analysis.tex:49-52` and `6-Appendix.tex:199-202` omit a factor of `1 / K` on the last two terms that is present in `6-Appendix.tex:382-383`; since `K ≥ 1`, the sharper `1 / (K T)` bound implies the `1 / T` expression.)
- **Counterexample**: `counterexample_theorem1_printed_eps4_exponent` exhibits `scaledCosObj (10^9)` (`N = 2`, `d = 1`, `K = 1`, `T = 15`, `L = 1`, `ε = G_inf = 10^9`, `σ = 0`, `β₁ = 999/1000`, `β₂ = 1/2`, `α = 3 ε / 20`), satisfying every standing hypothesis including `ε ≤ G_inf` and `α ≤ 3 ε / (20 L)` while strictly violating the literal printed bound with `printedFixedIntervalPhi`.
- **Repair**: `fixedIntervalPhi`, `full_client_convergence_bound` (in [Convergence.lean](Papers/arxiv_2309_09719/Convergence.lean)), and `adaptive_interval_convergence_bound` (in [AdaptiveInterval.lean](Papers/arxiv_2309_09719/AdaptiveInterval.lean)) use the exact `ε^3` denominators, factored dimension `d`, and sharp `1 / (K T)` / `1 / cumSteps K T` normalization derived in `expected_avg_grad_norm_sq_syncAverage_le` (in [OneStepDescent.lean](Papers/arxiv_2309_09719/OneStepDescent.lean)).

### 3. Momentum Restart (`Corollary 2`) Round-Boundary Extrapolation Jump

- **Compiled locations**: Corollary 2 (`4-Analysis.tex:93-105`), Lemma 1 (`6-Appendix.tex:164-165, 185`), and Appendix 2, Eq. (55) (`6-Appendix-2.tex:38-72`).
- **Discrepancy**: `6-Appendix-2.tex:40-59` argues that restarting `m_{t,0,i} = 0` (`mom = .restartZero`) preserves Lemma 1 (`Z_{r+1} - Z_r`) and the extrapolated telescoping bound Eq. (55), changing only the client-drift bound (Lemma 28). In fact, at round transitions `t > 0` (`r = t K + 1` in 1-based indexing), resetting `m_{t,0,i} = 0` while `M_{r-1,i} ≠ 0` breaks `∑_i (m_{t,0,i} - M_{r-1,i}) = 0` assumed in `6-Appendix.tex:185`, introducing an uncancelled `O(1)` boundary jump in `Z_{r+1} - Z_r` and invalidating both Lemma 1 and the literal Eq. (55) bound (`printedRestartEq55RHS`).
- **Counterexample**: `counterexample_restart_momentum_lemma1_and_eq55` verifies on `scaledCosObj 1` (`N = 2`, `d = 1`, `K = 1`, `T = 6000`, `L = G_inf = ε = 1`, `σ = 0`, `β₁ = 19/20`, `β₂ = 1/2`, `α = 1/1000`) that for every `mPrev`, `flatZ 3 - flatZ 2` disagrees with the three-term `syncAverage` decomposition and that the literal Eq. (55) RHS (`printedRestartEq55RHS`) is strictly smaller than the average squared gradient norm.
- **Repair**: Corollary 2 (`restart_momentum_convergence_bound`, `restart_momentum_linear_speedup` in [RestartMomentum.lean](Papers/arxiv_2309_09719/RestartMomentum.lean)) is proved unconditionally under standard Lean axioms by telescoping `globalObj f` directly at communication round boundaries (`roundState_succ_x_sub_restartZero`), decoupling the local martingale sum across each round of length `K₀`.

### 4. Non-Monotone Adaptive Schedules and `K_{T-1}` Substitution in Appendix 3

- **Compiled locations**: Appendix 3, Lemmas 32, 34, and 37 (`6-Appendix-3.tex:96, 103, 123, 130-154, 183, 199, 260, 272-273, 334, 380-396`).
- **Discrepancy**: Appendix 3 replaces the round-dependent interval lengths `K_t` (`0 ≤ t < T`) by the final interval length `K_{T-1}` without assuming monotonicity of `K`. Whenever `K_t > K_{T-1}` for an earlier round `t < T - 1`, all three `K_{T-1}` bounds can fail simultaneously, even when `0 < K_t` and `K_t = O(log t)`.
- **Counterexample**: `counterexample_adaptive_nonmonotone_KT_pred` exhibits the positive schedule `K 0 = 60`, `K (t + 1) = 1` (`K t = O(log t)`) on a heterogeneous two-client smooth non-convex problem (`N = 2`, `d = 1`, `T = 2`, `L = G_inf = 2`, `ε = 1`, `σ = 0`, `β₁ = 1/2`, `β₂ = 1/4`, `α = 1/1000`), satisfying all standing assumptions while strictly violating all three `K (T - 1)` dispersion and client-drift inequalities.
- **Repair**: `adaptive_interval_convergence_bound` and `adaptive_interval_linear_speedup` (in [AdaptiveInterval.lean](Papers/arxiv_2309_09719/AdaptiveInterval.lean)) replace `K (T - 1)` with `maxStepsBefore K T = max_{t < T} K t` for general positive schedules `K t = O(log t)`, while `adaptive_interval_convergence_bound_of_mono` and `adaptive_interval_rate_bound_of_mono` recover `K (T - 1)` under the explicit monotonicity hypothesis `Monotone K`.
