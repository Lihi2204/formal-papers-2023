# Online Stochastic Allocation of Reusable Resources (`arXiv:2308.00281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xilin Zhang and Wang Chi Cheung, *Online Stochastic Allocation of Reusable Resources* (`arXiv:2308.00281`), compiled from `ieee_revision.tex`.

## Source & Attribution

- **Title**: *Online Stochastic Allocation of Reusable Resources*
- **Author(s)**: Xilin Zhang, Wang Chi Cheung
- **Copyright**: Copyright © 2023 Xilin Zhang, Wang Chi Cheung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00281 (`arXiv:2308.00281v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas in `Papers/arxiv_2308_00281/` compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical shared carriers from `Mathlib`, `TauCeti.Probability.Independence.DisjointBlocks`, `PaperLib.Optimization.LinearProgramming.StrongDuality`, `PaperLib.Probability.Concentration.Bennett`, and `PaperLib.Probability.ProbabilityMassFunction.Basic`.

Formalized scope covers every compiled mathematical definition, linear/integer program, algorithm, lemma, theorem, domain model specialization, and appendix proof in `ieee_revision.tex`:
- Section 2 (`sec:model`): `(IP-C)`, `(LP-E)`, Lemma 2.1 (`olem:2.1`), `(LP-SS)`, `\gamma`, Assumption 1 (`asp:dur`), Lemma 3.2 (`olem:3.2`), bounded-support remark, Admission Control models, and MNL Assortment Planning model.
- Section 3 (`sec:alg`) & Appendix (`Chernoff`, `Concentration`, `Static*`, `Adaptive*`): Appendix multiplicative Chernoff lemma, geometric stage schedule, `(LP-RSS)^{(r)}`, Lemma 3.3 (`olem:3.3`), Algorithm 1 (`alg:one`), offline static benchmark `S`, Lemma A.2 (`olem:A.2`), Lemma 3.4 (`olem:3.4`), hybrid potential monotonicity, Lemma 3.5 (`olem:3.5`), Theorem 1 (`othm:main`), and the bounded-support specialization.
- Section 5 (`sec:num`): Multinomial Logit (MNL) choice probabilities and Equation (4) (`mnl_actionScore_eq`), together with a non-degenerate joint non-vacuity witness (`theorem1_joint_nonvacuity_witness`).
- Outside formalization scope: the empirical numerical simulation tables (Section 5, Tables 1–2) and the unproved computational LP reformulation remark attributed to a cited work in progress (Davis, Gallego, and Topaloglu 2013, `ieee_revision.tex` lines 843–850).

Seven statement and proof discrepancies in `arXiv:2308.00281` are repaired in the main proofs and accompanied by explicit Lean counterexamples in [Formalization Notes](#formalization-notes) and [ErrataCounterexamples.lean](Papers/arxiv_2308_00281/ErrataCounterexamples.lean).

## Module Map

| Module | Contents & Key Declarations |
| :--- | :--- |
| [Model.lean](Papers/arxiv_2308_00281/Model.lean) | `ReusableResourceModel`, `StochasticInstance`, `instSigma`, `causalObsSigma`, `NonAnticipatoryPolicy`, `IsIPCFeasible`, `ipcObj`, `IsLPEFeasible`, `lpeOptVal`, Lemma 2.1 (`expected_ipcObj_le_lpeOptVal`) |
| [SteadyStateLP.lean](Papers/arxiv_2308_00281/SteadyStateLP.lean) | `IsLPSSFeasible`, `lpssOptVal`, `gammaParam`, `HasTailBound`, `IsLPTEFeasible`, `IsLPTSSFeasible`, Lemma 3.2 (`lpssOptVal_bounds`) |
| [Chernoff.lean](Papers/arxiv_2308_00281/Chernoff.lean) | `[0, B]`-scaled multiplicative Chernoff inequalities (`chernoff_lower_tail_of_mem_Icc`, `chernoff_upper_tail_div_four_of_mem_Icc`, `chernoff_upper_tail_bennett_of_mem_Icc`, `chernoff_upper_tail_pow_two_of_mem_Icc`, quantile forms) |
| [StageSchedule.lean](Papers/arxiv_2308_00281/StageSchedule.lean) | `StageSchedule`, `stageEmpiricalProb`, `IsLPRSSFeasible`, `lprssOptVal`, `epsX`, `stageLambda`, `exists_lprssOptimal`, `exists_ss_dualOptimal` |
| [Concentration.lean](Papers/arxiv_2308_00281/Concentration.lean) | Lemma 3.3 (`stageLambda_concentration`) |
| [Policies.lean](Papers/arxiv_2308_00281/Policies.lean) | `ProcessIndependence`, `noDurHistBlockSet`, `nonAnticipatoryPolicyOfNoDurHist`, `nonAnticipatoryPolicyOfMeasurableHist`, offline static policy `staticDist`/`staticAction`/`staticPolicy`, Algorithm 1 quantities `epsZ`, `epsZEff`, `stageY`, `stageZ`, `mgfFactor`, `phiWeight`, `psiWeight`, `actionScore`, `chooseMinAction` |
| [Algorithm.lean](Papers/arxiv_2308_00281/Algorithm.lean) | `stageA`, `stageHistProd`, `adaptiveStageActions`, `adaptiveActionAt`, `adaptivePolicy`, `adaptiveSafeActions`, `adaptiveSafePolicy`, `adaptiveSafePolicy_isIPCFeasible`, `adaptiveSafePolicy_eq_of_no_overflow`, `resPotentialTerm`, `causalResPotentialTerm`, `hybridPotential` |
| [CarryoverMGF.lean](Papers/arxiv_2308_00281/CarryoverMGF.lean) | `carryover_mgf_le_exp`, `static_step_res_mgf_le`, `static_step_rew_mgf_le` |
| [StaticPotential.lean](Papers/arxiv_2308_00281/StaticPotential.lean) | `resPotential_zero_sum_le`, `rewPotential_zero_sum_le`, `hybridPotential_zero_bound`, `measurable_staticPolicy_X` |
| [StaticStage.lean](Papers/arxiv_2308_00281/StaticStage.lean) | Lemma A.2 (`stage_static_feasibility_and_reward`) via `chernoff_lower_tail_of_mem_Icc` |
| [StaticAnalysis.lean](Papers/arxiv_2308_00281/StaticAnalysis.lean) | Lemma 3.4 (`static_total_reward_bound`) |
| [AdaptivePotential.lean](Papers/arxiv_2308_00281/AdaptivePotential.lean) | `restrictedHybridPotential`, `causalRestrictedHybridPotential`, `restrictedHybridPotential_zero_le`, `causalRestrictedHybridPotential_zero_le`, pointwise linearizations |
| [AdaptiveDrift.lean](Papers/arxiv_2308_00281/AdaptiveDrift.lean) | Block-sigma measurability, uniform bounds, `integrable_restrictedHybridPotential`, `adaptiveStepDrift_integral_eq_mean` |
| [AdaptiveStep.lean](Papers/arxiv_2308_00281/AdaptiveStep.lean) | `causalRestrictedHybridPotential_step_le`, `restrictedHybridPotential_end_eq_causal`, `restrictedHybridPotential_end_le_zero` |
| [AdaptiveCarryover.lean](Papers/arxiv_2308_00281/AdaptiveCarryover.lean) | `adaptive_resPotential_zero_sum_le`, `adaptive_carryover_prob_le`, `adaptiveSafePolicy_eq_of_split_overflow`, `stage_sum_reward_le_total` |
| [AdaptiveAnalysis.lean](Papers/arxiv_2308_00281/AdaptiveAnalysis.lean) | Lemma 3.5 (`adaptive_total_reward_bound`), Theorem 1 (`adaptive_near_optimal_reward`), bounded-support corollary (`adaptive_near_optimal_reward_bounded_support`) |
| [Applications.lean](Papers/arxiv_2308_00281/Applications.lean) | `admissionControlModel`, `admissionControlTotalRevenueModel`, `mnlChoiceProb`, `assortmentPlanningMNLModel`, Equation (4) (`mnl_actionScore_eq`), `detBoolModel`, `richWitnessModel`, `theorem1_joint_nonvacuity_witness` |
| [ErrataCounterexamples.lean](Papers/arxiv_2308_00281/ErrataCounterexamples.lean) | Counterexamples for all seven source notes (`errata_chernoff_boundary_counterexample`, `errata_lemma33_proof_counterexample`, `errata_lemma33_statement_counterexample`, `errata_alg1_line307_counterexample`, `errata_lemmaA2_truncation_counterexample`, `errata_carryover_jensen_counterexample`, `errata_unionZ_exponent_counterexample`, `errata_lemma32_delta_le_gamma_counterexample`) |

## Formalization Notes

This document records statement and proof discrepancies identified in the compiled LaTeX source (`ieee_revision.tex`, `arXiv:2308.00281`) during Lean 4 formalization. Each item is paired with an explicit, compiling counterexample on canonical carriers in [ErrataCounterexamples.lean](Papers/arxiv_2308_00281/ErrataCounterexamples.lean) and the sharp repair verified in the formalization.

### 1. Multiplicative Chernoff Upper-Tail Quadratic Regime (Appendix Lemma, lines 606–640)

- **Source location**: Appendix, *Multiplicative Chernoff bounds* (`ieee_revision.tex`, lines 606–640, specifically quadratic bound at lines 622–633 and quantile forms at lines 615–620, 628–633).
- **Statement discrepancy**: Part (b) states that for independent `X_i ∈ [0, B]` with `μ = E[∑ X_i]`, `Pr(X > μ(1 + ε)) < exp(-ε² μ / (4B))` holds for all `ε ∈ [0, 2e - 1]`. In fact, the sharp Bennett exponent `((1 + ε) log(1 + ε) - ε)` drops strictly below `ε² / 4` for `ε ∈ (4.1157..., 2e - 1]` (reaching `2e log 2 + 1 ≈ 4.768 < 4.921 ≈ ε² / 4` at `ε = 2e - 1`), so the quadratic denominator `4B` fails near the upper endpoint `2e - 1` when `μ` is large. In addition, the quantile forms at lines 615 and 628 omit the bound `δ ≤ 1` needed for `log(1 / δ) ≥ 0`.
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_chernoff_boundary_counterexample` constructs `n = 50000` independent `Bernoulli(1/1000)` variables in `[0, 1]` (`B = 1`, `μ = 50`) and `ε = 2e - 1`, proving `exp(-(ε² μ) / (4 * 1)) < P.real {ω | μ * (1 + ε) < ∑ i, X i ω}`.
- **Repair in formalization**: `Chernoff.lean` proves non-strict `≤` upper-tail bounds on `X ≤ μ(1 - ε)` / `X ≥ μ(1 + ε)` (matching `PaperLib`'s `Bennett` rate API and covering equality at `ε = 0`) with `4B` on `[0, 3]` (`chernoff_upper_tail_div_four_of_mem_Icc`), `3B` on `[0, 1]` (`chernoff_upper_tail_div_three_of_mem_Icc`), the exact Bennett bound for all `ε ≥ 0` (`chernoff_upper_tail_bennett_of_mem_Icc`), `2^{-(1+ε) μ / B}` for `ε ≥ 2e - 1` (`chernoff_upper_tail_pow_two_of_mem_Icc`), and quantile bounds restricted to `δ ≤ 1` (and `exp(-9μ / (4B)) ≤ δ ≤ 1` in the quadratic upper tail).

### 2. Statement & Proof of Lemma 3.3 (`\label{olem:3.3}`, lines 232–238, 648, 653, 724–727)

- **Source location**: Section 3 and Appendix B, *Proof of Lemma 3.3* (`ieee_revision.tex`, lines 232–238, 646–653, and 717–738).
- **Statement & proof discrepancies**:
  1. The literal statement of Lemma 3.3 (`lines 232–238`) quantifies *"For any `η ∈ (0, 1)`"* without coupling `η` to `γ` (such as `3 log(1 / η) / ε ≤ γ`, invoked in the proof at lines 724 and 738). Even when all standing assumptions of Sections 2 and 3 hold simultaneously—including Assumption 1, `ε ∈ [d̄(δ)/T, 1/2]` (line 218, which automatically implies `d_i ≤ T` via `mean_duration_le_T_of_tailBound`), `δ ≤ γ`, and `γ ≥ C log(|I| T / ε) / ε²` for any prescribed constant `C` (line 201)—choosing `η ∈ (0, 1)` exponentially small relative to `γ` breaks the stated `1 - 2η` probability guarantee.
  2. Line 648 drops the factor `a_{ijk}` when bounding `∑_{j,k} p̂^{(r)}_j a_{ijk} d_i x^*_{jk} / (1 + ε_x)`, while retaining the upper-tail threshold `γ / (d_i (1 + ε_x))` from `c_i / a_max ≥ γ`. When `a_{ijk} < a_max`, the mean of `∑_{j,k} p̂^{(r)}_j x^*_{jk} / (1 + ε_x)` can exceed `γ / (d_i (1 + ε_x))`, invalidating line 649.
  3. Line 727 asserts `ε^{(r)}_x ≥ ε` for all `r` in order to pass from `2^{-t^{(r-1)} γ ε^{(r-1)}_x / T}` (line 722) to `2^{-ε² γ}` (line 723). For large `γ`, `ε^{(r-1)}_x` decays as `O(γ^{-1/2})` and falls strictly below `ε`.
- **Lean counterexamples**:
  - `Papers.arxiv_2308_00281.errata_lemma33_statement_counterexample` proves that for every `C : ℝ`, there exists an instance (`T = 2n, t^{(-1)} = n, c = 2n, p_1 = 1/100, d = 1, d̄ = 1, δ = 1/2, γ = n/50`) satisfying Assumption 1 (`HasTailBound M (1/2) 1`), `d̄ ≤ t^{(-1)}` (hence `d_i ≤ T`), `δ ≤ γ`, and `C log(|I| T / ε) / ε² ≤ γ`, together with `η = (1/100)^n / 4 ∈ (0, 1)` violating `3 log(1/η) / ε ≤ γ`, such that whenever all `n` stage-`-1` arrivals are type `1` (probability `(1/100)^n = 4η`), `λ^{(0)} ≥ 1 / (1 + ε_x^{(0)}) > 1/100 = \tilde{λ}^*`, yielding good-event probability `≤ 1 - 4η < 1 - 2η`.
  - `Papers.arxiv_2308_00281.errata_lemma33_proof_counterexample` verifies both proof-step failures: (1) on a unit model (`c = 1, a_max = 2, a = 1/2, d = 1, γ = 1/2`), `γ / (d(1 + ε_x)) < ∑_{j,k} p_j x^*_{jk} / (1 + ε_x)` for all `ε_x ≥ 0`; and (2) on `witnessModel`, `epsX witnessModel witnessSchedule η 0 < witnessSchedule.eps`.
- **Repair in formalization**: `Concentration.lean` (`stageLambda_concentration`) states `hγ_scale : 3 * Real.log (1 / η) / S.eps ≤ gammaParam M` explicitly alongside the standalone short-duration hypothesis `hdT : ∀ i, M.d i ≤ M.T` (which is discharged from Assumption 1 and `d̄ ≤ t^{(-1)}` via `mean_duration_le_T_of_tailBound` in `AdaptiveCarryover.lean`), preserves `a_{ijk}` (`B = a_max`) in the Chernoff summands, and establishes the `ε_y > 3` rate directly from `t^{(r-1)} γ ε^{(r-1)}_x / T = sqrt(4 (t^{(r-1)} / T) γ log(2 |I| / η))` without invoking `ε^{(r)}_x ≥ ε`.

### 3. Algorithm 1 Line 307 Deterministic Means vs. Causal Conditional-MGF Updates (`\label{alg:one}`, lines 117, 240, 307)

- **Source location**: Section 1 (`line 117`), Section 3 Algorithm 1 (`ieee_revision.tex`, line 307 vs. line 240), and Appendix C (`lines 798–832`).
- **Discrepancy**: Line 307 updates `Y^{(r)}_{ist}` and `Z^{(r)}_{is}` using deterministic mean values `a_{i, j^{(r)}(s), k^{(r)}(s)} Pr(D_i ≥ t - s + 1)` and `w_{i, j^{(r)}(s), k^{(r)}(s)}`, whereas line 240 and the potential analysis in Appendix C (`\label{olem:3.5}`, lines 798–832) invoke stochastic realized outcomes. When step outcomes `A` or `W` are stochastic, substituting deterministic means breaks the exponential Markov inequality underlying the potential bound. At the same time, substituting raw future occupancy indicators `1(D^{(r)}_i(τ) ≥ t_0 - τ + 1)` for `t_0 > s` directly into `φ^{(r)}_{i,s,t_0}` would peek at unobserved usage durations `D^{(r)}_i(τ)` before the resource returns, violating online non-anticipativity (`ieee_revision.tex`, line 117).
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_alg1_line307_counterexample` constructs a one-step stochastic instance with `W ∈ {0, 2}` of mean `w = 1` (`w_max = 2`) where at `ε_z = 4/5`, substituting mean `w` yields `(1 - ε_z)^{w / w_max} = 1 / sqrt(5) < 1 / 2 = Pr(Z ≤ 0)`, failing to upper-bound the shortfall probability.
- **Repair in formalization**: `Model.lean` (`causalObsSigma`, `NonAnticipatoryPolicy`) and `Policies.lean` (`noDurHistBlockSet`, `nonAnticipatoryPolicyOfNoDurHist`, `mgfFactor`, `phiWeight`, `stageY`, `stageZ`) separate payoff outcomes `(W, A)` from duration realizations `D` and require strict causal measurability (arrivals through `t`, past payoffs/coins `< t`, and censored return status `min (D_i(τ)) (t - τ + 1)`). `Algorithm.lean` (`stageA`, `stageHistProd`, `adaptiveStageActions`, `adaptiveSafeActions`) updates reward penalties using realized `stageZ` and resource penalties using causal conditional-MGF product weights `mgfFactor(1 + ε, γ / c_i, Pr(D_i ≥ t_0 - τ + 1), A_{i, j(τ), k(τ)}(τ))`, integrating out unobserved future durations in `AdaptiveStep.lean` (`restrictedHybridPotential_end_eq_causal`).

### 4. Lemma A.2 Truncation Buffer, `1/(1 + ε)` Factor & Shortfall Exponent (`\label{olem:A.2}`, lines 743–774)

- **Source location**: Appendix C, Lemma A.2 (`ieee_revision.tex`, lines 743–748 and lines 766–773; also typo `t^{(r-1)} / (2T)` and `≤` at line 791).
- **Statement discrepancy**:
  1. Lemma A.2 states the stage-`r` reward lower bound `≥ t^{(r)} λ^{(r)} (1 - ε^{(r)}_z)` with failure probability `≤ (1 + ε)^δ (t^{(r)} / (2T) ε + η / (2l))` (line 744), while its proof (line 748) leaves the final `d̄(δ)` steps of stage `r` unserved (losing up to `d̄(δ) w_max` per stage) and line 773 uses the `(1 + ε)`-diluted static policy mean `t^{(r)} λ^{(r)} / (1 + ε)` without the `1 / (1 + ε)` factor or `- d̄(δ) w_max` subtraction in line 744 (nor the `0 < η < 1`, `2 d̄(δ) ≤ t^{(-1)}`, `ε^{(r)}_z ≤ 1/2` hypotheses).
  2. Moreover, leaving `d̄(δ)` buffer steps unserved reduces the active reward-earning horizon of stage `r` from `t^{(r)}` to `t^{(r)} - d̄(δ) ≥ t^{(r)} / 2` (under `2 d̄(δ) ≤ t^{(-1)}`). In the lower-tail Chernoff bound (`line 769`), the resulting active-step mean is only `≥ (t^{(r)} / 2) λ^{(r)} / (w_max (1 + ε))`, halving the Chernoff exponent from `log(2 |I| l / η)` (exponent `1`) to `(1 / 2) log(2 |I| l / η)` (exponent `1 / 2`, giving failure bound `|I_r| (η_{sub} / (2 |I| l))^{1/2}` per stage).
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_lemmaA2_truncation_counterexample` exhibits a concrete instance (`detBoolModel 800 1200`, `d̄ = 100`, `t^{(0)} = 200`, `λ^{(0)} = 1`, `ε = 1/4`) where the static policy with `d̄ = 100` unserved buffer steps achieves stage-`0` reward `≤ 100 < t^{(0)} λ^{(0)} (1 - ε^{(0)}_z) / (1 + ε) < t^{(0)} λ^{(0)} (1 - ε^{(0)}_z)` on every sample path (failure probability `1`).
- **Repair in formalization**: `StaticStage.lean` (`stage_static_feasibility_and_reward`) proves the exact buffered stage-`r` guarantee `(t^{(r)} - d̄) λ (1 - ε^{(r)}_z) / (1 + ε)` directly via `chernoff_lower_tail_of_mem_Icc` over the `t^{(r)} - d̄` active steps with failure bound `|I_r| (η_{sub} / (2 |I| l))^{1/2}`. `StaticAnalysis.lean` (`static_total_reward_bound`) instantiates `η_{sub} = (ε / (4 |I| l))^2`, recovering the same `O(ε)` stage shortfall sum across stages under `256 log(16 |I| l / ε) / ε² ≤ γ`.

### 5. Carryover MGF Reversed Jensen Inequality (Appendix C, lines 754 & 801)

- **Source location**: Appendix C, proofs of Lemma A.2 and Lemma 3.5 (`ieee_revision.tex`, lines 754 and 801).
- **Proof discrepancy**: Lines 754 and 801 bound `E[(1 + ε)^{(γ / c_i) Ŷ^{(r)}_{it}} · ...]` by replacing the random carryover `Ŷ^{(r)}_{it}` inside the convex exponential `(1 + ε)^x` with its expectation bound `a_max δ` before integrating, applying Jensen's inequality in the reverse direction. (In addition, line 801 handles cross-stage carryover inside `E[...]` alongside dependent adaptive actions.)
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_carryover_jensen_counterexample` constructs a `Bernoulli(1/2)` variable `Y` with `ε = 1/2`, proving `(1 + ε)^{E[Y]} = sqrt(3/2) < 5/4 = E[(1 + ε)^Y]`.
- **Repair in formalization**: `CarryoverMGF.lean` (`carryover_mgf_le_exp`) proves `E[(1 + ε)^{(γ / c_i) Ŷ}] ≤ exp(ε δ)` directly by conditional backward induction over past stages using `(1 + ε)^x ≤ 1 + ε x ≤ exp(ε x)` on `x ∈ [0, 1]`. For Algorithm `A`, `AdaptiveCarryover.lean` (`adaptive_carryover_prob_le`, `adaptiveSafePolicy_eq_of_split_overflow`) enforces a capacity split allocating `(1 - θ) c_i` within-stage and `θ c_i` to carryover, bounding the carryover overflow tail directly via the same MGF bound.

### 6. Missing `1/(1 + ε)` Factor in `\eqref{oeq:unionZ}` (Appendix C, line 817 & lines 297, 314, 825–830)

- **Source location**: Appendix C (`ieee_revision.tex`, line 817 `\eqref{oeq:unionZ}`, lines 825–830, and Algorithm 1 lines 297 and 314).
- **Discrepancy**: `\eqref{oeq:unionZ}` (and `ψ^{(r)}_{i, 1}`, `ψ^{(r)}_{i, s+1}` in Algorithm 1) omits the `1 / (1 + ε)` factor in the denominator exponent `(1 - ε^{(r)}_z) t^{(r)} λ^{(r)} / w_max` (and the `d̄(δ)` buffer reduction), while retaining `1 / (1 + ε)` in the future drift factors `∏ (1 - ε^{(r)}_z λ^{(r)} / (w_max (1 + ε)))`. Without `1 / (1 + ε)` in the denominator exponent, even the initial `s = 0` static potential exceeds `1` and fails to bound the shortfall probability.
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_unionZ_exponent_counterexample` shows that for `ε = 1/2`, `ε_z = 1/4`, `len = 4`, `λ = w_max = 1`, the `s = 0` ratio without `1 / (1 + ε)` exceeds `1` (`625/1296 ÷ 27/64 > 1`), whereas including `1 / (1 + ε)` gives `< 1` (`625/1296 ÷ 9/16 < 1`).
- **Repair in formalization**: `Policies.lean` (`psiWeight`) and `Algorithm.lean` (`rewPotentialTerm`) include both `(S.stageLen r - dBar)` and the `1 / (1 + S.eps)` factor in the denominator exponent, ensuring `restrictedHybridPotential_zero_le` bounds the initial potential by `≤ ε (1 + ε)^δ`.

### 7. Lemma 3.2 Missing `δ ≤ γ` Condition (`\label{olem:3.2}`, lines 188–190 & 522–531)

- **Source location**: Section 2, Assumption 1 and Lemma 3.2 (`ieee_revision.tex`, lines 184–190), and Appendix A (`lines 522–534, 590–600`).
- **Statement discrepancy**: Assumption 1 assumes only `δ ∈ (0, 1)` and `d̄(δ) ≤ T`, without requiring `δ ≤ γ`. However, the proof of Lemma 3.2 (`lines 523–534, 591–592`) scales truncated LP solutions by `(1 - δ / γ)` assuming `1 - δ / γ ≥ 0`. When `δ > γ` and `T λ^* < d̄(δ) w_max`, both `(1 - δ / γ)` and `(T λ^* - d̄(δ) w_max)` are negative, making their product strictly larger than `T \tilde{λ}^*` and invalidating the stated lower bound `(1 - δ / γ)(T λ^* - d̄(δ) w_max) ≤ T \tilde{λ}^*`.
- **Lean counterexample**: `Papers.arxiv_2308_00281.errata_lemma32_delta_le_gamma_counterexample` constructs a valid model (`T = 2, c = 1/10, d_max = 4, d̄ = 2, δ = 1/2 > γ = 2/25`) satisfying `0 < δ` and `HasTailBound M (1/2) 2`, where `lpssOptVal M = 1/25` and `lpeOptVal M = 1/20`, yielding `T \tilde{λ}^* = 2/25 < 399/40 = (1 - δ/γ)(T λ^* - d̄ w_max)`.
- **Repair in formalization**: `SteadyStateLP.lean` (`lpssOptVal_bounds`) makes the needed regime condition `hδγ : δ ≤ gammaParam M` explicit, and `AdaptiveAnalysis.lean` (`adaptive_near_optimal_reward`) discharges `hδγ` automatically from `δ < 1 ≤ γ`.
