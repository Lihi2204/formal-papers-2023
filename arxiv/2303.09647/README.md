# Anomaly Search Over Many Sequences With Switching Costs (`arXiv:2303.09647v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below concern compiled text in `main.tex` (`arXiv:2303.09647v1`, 2023-03-16) and are backed by compiling proofs and counterexamples in `Papers.arxiv_2303_09647` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 2 and Problem 2 Boundary Domain at Positive Switching Cost (`main.tex:327, 337, 349, 368`)

- **Source statement**: Problem 2 (`approxprob`, `main.tex:327`) states the search domain `δL ∈ [0, 1]`, and Proposition 2 (`prop2`, `main.tex:337`) states: *"For any fixed `δ̂U > 1`, `C(·, δ̂U)` is strongly convex on the domain `(0, 1]`."* (Algorithm 1, `main.tex:368`, likewise writes `arg min_{[0,1]} C(·, δU^*)`.)
- **Note**: For any `π ∈ (0, 1)` and `δU > 1`:
  - As `δL → 0⁺`, `C(δL, δU) → +∞` due to the `-log δL` term in `C₁`.
  - Whenever switching cost `bl > 0`, as `δL → 1⁻`, `C(δL, δU) → +∞` because `C₃(δL, δU) = bl ((δU - δL) / (1 - δL)) / (1 + π (δU - 1))` has a `(1 - δL)⁻¹` pole with positive coefficient `bl (δU - 1) / (1 + π (δU - 1))`. Consequently, no function `F : ℝ → ℝ` agreeing with `C(·, δU)` on `(0, 1)` can be convex on `(0, 1]` or `[0, 1]`.
- **Lean repair & witness**:
  - Boundary blowup & impossibility: `tendsto_costApprox_nhdsGT_zero_atTop` (`GaussianBenchmark.lean`), `tendsto_costApprox_nhdsLT_one_atTop`, `not_convexOn_Ioc_of_eq_costApprox_Ioo` (`CostOptimization.lean`), `not_convexOn_Icc_of_eq_costApprox_Ioo`, and the explicit Section V witness `not_convexOn_Ioc_benchmark` (`nominalGauss = N(0, 3/2)`, `targetGauss = N(0, 1)`, `π = 1/10`, `bl = 1`, `δU = 891`, `GaussianBenchmark.lean`).
  - Sharp domain repair: `C(·, δU)` is strongly convex on the open domain `(0, 1)` (`strongConvexOn_costApprox_Ioo`, `strongConvexOn_measureCostApprox_Ioo`), and for `bl > 0` its unique minimizer `deltaLStar` lies strictly in `(0, 1)` (`deltaLStar_mem_Ioo`, `existsUnique_isMinOn_costApprox_Ioo`). At `bl = 0`, the singularity at `δL = 1` is removable and the continuous extension `costApproxZeroSwitchExt` is strongly convex on `(0, 1]` with unique minimizer `δL^* = 1` (`continuousOn_costApproxZeroSwitchExt`, `strongConvexOn_costApproxZeroSwitchExt_Ioc`, `existsUnique_isMinOn_costApproxZeroSwitchExt_Ioc`).

### 2. Factor of `2` in `lim_{δL → 0⁺} ∂²C₃ / ∂δL²` (`main.tex:351`)

- **Source statement**: The proof of Proposition 2 (`main.tex:351`) states `lim_{δL → 0⁺} ∂²C₃(δL, δ̂U) / ∂δL² = bl (δ̂U - 1) / (1 + π̂ (δ̂U - 1))`.
- **Note**: Differentiating `C₃(δL, δU) = bl ((δU - δL) / (1 - δL)) / (1 + π (δU - 1))` twice with respect to `δL` gives `∂²C₃/∂δL² = 2 bl (δU - 1) / ((1 + π (δU - 1)) (1 - δL)³)`, whose limit as `δL → 0⁺` is `2 bl (δU - 1) / (1 + π (δU - 1))` — twice the stated value when `bl > 0` and `δU > 1`.
- **Lean repair & witness**: Exact derivative & limit are proved in `costTerm3Deriv2`, `hasDerivAt_costApproxDeriv1`, `tendsto_costTerm3Deriv2_nhdsGT_zero`, and `bl_mul_lt_tendsto_costTerm3Deriv2` (`CostApproxDerivs.lean`). Because `bl ≤ 2 bl`, Proposition 2's stated strong-convexity modulus remains valid (`strongConvexOn_costApprox_Ioo`), sharpened to `2 bl` in `strongConvexOn_costApprox_Ioo_two_mul` (`CostOptimization.lean`).

### 3. Equation (10) Switching-Cost Term Includes `+ bl` (`main.tex:270, 303–305`)

- **Source statement**: Problem 1 (`main.tex:231, 270`) defines `s = ∑_{i=1}^{k_τ - 1} λ_i` with `E[s] = E[k_τ - 1] bl`, while Eq. (10) (`eqn:cost`, `main.tex:303–305`) writes `C₃(δL, δU) = bl ((δU - δL) / (1 - δL)) / (1 + π̂ (δU - 1))`.
- **Note**: Substituting Eq. (9) (`eqn:switchesalphabeta`, `E_bm[k_τ] = ((δU - δL) / (1 - δL)) / (1 + π̂ (δU - 1))`) shows `C₃(δL, δU) = E_bm[k_τ] bl = E_bm[k_τ - 1] bl + bl`. Since `+ bl` is independent of `(δL, δU)`, the minimizers `(δL^*, δU^*)` and all monotonicity/convexity properties of `C(δL, δU)` are unchanged; whenever `bl > 0`, the Problem 1 expected observation-plus-switching cost using `k_τ - 1` switches is strictly less than `C(δL, δU)` by `bl`.
- **Lean witness**: `expectedStreamsFromRates_bm`, `costApprox_eq_bmApprox`, `costApprox_sub_bl_eq_bmApprox` (`CostApproxDerivs.lean`), and `bmApprox_lt_costApprox_of_bl_pos` (`GaussianBenchmark.lean`).

### 4. Numerical Value of `γU` in Section V (`main.tex:423`)

- **Source statement**: For `π̂ = 0.1` and `ε = 0.01`, Section V (`main.tex:423`) reports `γU = 6.794`.
- **Note**: Exact evaluation gives `δU^* = ((1 - 0.1) / 0.1)((1 - 0.01) / 0.01) = 891` and `γU^* = log 891 ∈ (6.792, 6.793)` (`≈ 6.792344... < 6.794`).
- **Lean witness**: `deltaUStar_benchmark_eq` and `gammaUStar_benchmark_bounds` (`GaussianBenchmark.lean`).

## Source & Attribution

- **Title**: *Anomaly Search Over Many Sequences With Switching Costs*
- **Author(s)**: Matthew Ubl, Benjamin D. Robinson, Matthew T. Hale
- **Copyright**: Copyright © 2023 Matthew Ubl, Benjamin D. Robinson, Matthew T. Hale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.09647 (`arXiv:2303.09647v1`, 2023-03-16); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, sequential-analysis derivations, propositions, Algorithm 1 execution equivalence, asymptotic discussions, and Section V Gaussian–Gamma benchmark parameters in `main.tex` (`arXiv:2303.09647v1`, lines 197–438), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems or conjecture axioms.

Minor local statement and proof-limit discrepancies in the compiled preprint (the `(0, 1]`/`[0, 1]` boundary domain of Proposition 2 / Problem 2 at positive switching cost, a missing factor of `2` in a second-derivative limit, an additive `+ bl` constant in Eq. (10), and the rounding of `log 891` in Section V) are documented with compiling witnesses and adjusted formulations in [Formalization Notes](#formalization-notes).

Empirical Monte Carlo curves and MATLAB simulation code (`code/comparison.m`, Figures 2–4, simulated point values `113.21`, `42.04`, `0.005`, `16.3`, and the numerical baseline comparison with Lai–Poor–Quickest `[12]`), conclusion prose (Section VI), and uncompiled draft `.tex` files (`bandit-search-old.tex`, `updates-feb-26.tex`) fall outside formal theorem verification; the mathematical specification of the Section V Gaussian–Gamma problem (`F₀ = N(0, 1.5)` under the standard variance parameterization `σ² = 3/2`, `F₁ = N(0, 1)`, `π̂ = 0.1`, `ε = 0.01`, `λ_k ~ Gamma(a, 1)` for `a > 0` and deterministic zero-cost endpoint `L = dirac 0` at `a = 0`) and its exact thresholds are verified in `GaussianBenchmark.lean`.

## Module Map

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| [`Papers.arxiv_2303_09647`](Papers/arxiv_2303_09647/) | Root export module importing all seven formalization files | — |
| [`Defs.lean`](Papers/arxiv_2303_09647/Defs.lean) | Prior expectations, stage LLR/stopping time/error rates, multi-stream stopping observables, `streamMixtureMeasure`, `algStep`, `costApprox`, `measureCostApprox`, `deltaUStar`, `gammaUStar` | Lines 197–382 |
| [`StageSequential.lean`](Papers/arxiv_2303_09647/StageSequential.lean) | Stopping-time filtration/moment bounds, Radon–Nikodym product identity, SPRT inequalities (Eqs. 3–6), single-stage Wald identities and Eq. (7)–(8) remainder/error bounds, overshoot bounds | Lines 214–286, 391–400 |
| [`MultiStreamSearch.lean`](Papers/arxiv_2303_09647/MultiStreamSearch.lean) | Mixture-law integrals, geometric stopping law of `firstTargetIdx` and `streamsVisited`, Eq. (9), stopped prefix-sum measurability/integrability | Lines 199–205, 287–290 |
| [`MultiStreamWald.lean`](Papers/arxiv_2303_09647/MultiStreamWald.lean) | Multi-stream Wald identities for `E[τ]` and `E[s]`, Problem 1 feasibility (`measureReal_falseAlarmEvent_le_eps`), Algorithm 1 execution equivalence (`algStep_iterate_terminal`) | Lines 225–232, 269–271, 317, 362–382 |
| [`CostApproxDerivs.lean`](Papers/arxiv_2303_09647/CostApproxDerivs.lean) | Rate inversion, Eq. (10) derivation (`costApprox_eq_bmApprox`), Proposition 1 (`strictMonoOn_costApprox_deltaU`, `costApprox_deltaUStar_le`), partial derivatives and component monotonicity/limits | Lines 292–352 |
| [`CostOptimization.lean`](Papers/arxiv_2303_09647/CostOptimization.lean) | Strong convexity on `(0, 1)` (`strongConvexOn_costApprox_Ioo`, `strongConvexOn_costApprox_Ioo_two_mul`), zero-switching extension on `(0, 1]`, `1⁻` blowup and `not_convexOn_Ioc_of_eq_costApprox_Ioo`, Proposition 2 uniqueness/interiority (`costApproxDeriv1_deltaLStar`, `hasDerivAt_costApprox_deltaLStar`, `deltaLStar_mem_Ioo`, `existsUnique_isMinOn_costApprox_prod`), Section IV-B/C asymptotics | Lines 322–356, 402–419 |
| [`GaussianBenchmark.lean`](Papers/arxiv_2303_09647/GaussianBenchmark.lean) | `0⁺` blowup, `measureCostApprox` convexity/optimality, Section IV relative overshoot & Gaussian KL limits, canonical infinite-product synthesis (`problem1_and_problem2_synthesis`), Section V Gaussian–Gamma benchmark (`benchmark_synthesis`, `benchmark_zero_switching_cost`, `gammaUStar_benchmark_bounds`), `## Formalization Notes` witnesses | Lines 225–356, 384–438 |

## Key Formalized Results

- **Stage-wise SPRT & Wald analysis (`StageSequential.lean`)**: `log_stageFNR_div_one_sub_stageFPR_le`, `le_log_one_sub_stageFNR_div_stageFPR`, `le_priorCondExp_stageTargetEvent`, `priorCondExp_stageNominalEvent_le`, `integral_stoppedValue_stageStatistic_target`, `integral_stoppedValue_stageStatistic_nominal`, `priorExpectation_stageStoppingTime_eq`, `priorExpectation_stageStoppingTime_sub_bmApprox_eq`, `abs_priorExpectation_stageStoppingTime_sub_bmApprox_le`, `abs_priorExpectation_stageStoppingTime_sub_bmApprox_le_of_llr_bound`, and `condExp_overshoot_stageTargetEvent_bounds` / `condExp_overshoot_stageNominalEvent_bounds`.
- **Multi-stream search, Problem 1 & Algorithm 1 (`MultiStreamSearch.lean`, `MultiStreamWald.lean`)**: `integral_streamsVisited_eq_expectedStreamsFromRates` (Eq. 9), `integral_totalObservations_add_totalSwitchingCost_eq` (`E[τ + s]`), `measureReal_falseAlarmEvent`, `measureReal_falseAlarmEvent_le_eps` (`P(H^{k_τ} = H₀) ≤ ε`), and `algStep_iterate_terminal` (linking `algStep` execution to `firstTargetIdx` and `totalObservations`).
- **Approximate optimization Problem 2, Proposition 1 & Proposition 2 (`CostApproxDerivs.lean`, `CostOptimization.lean`)**: `costApprox_eq_bmApprox` (Eq. 10 up to `+ bl`), `strictMonoOn_costApprox_deltaU` and `costApprox_deltaUStar_le` (Proposition 1), `strongConvexOn_costApprox_Ioo` / `strongConvexOn_costApprox_Ioo_two_mul`, `strongConvexOn_costApproxZeroSwitchExt_Ioc` (`bl = 0` on `(0, 1]`), `not_convexOn_Ioc_of_eq_costApprox_Ioo` (`bl > 0` obstruction), `deltaLStar_mem_Ioo`, `costApproxDeriv1_deltaLStar`, `hasDerivAt_costApprox_deltaLStar`, `existsUnique_isMinOn_costApprox_prod`, and asymptotic limits `tendsto_gammaUStar_nhdsGT_zero`, `tendsto_gammaLStar_atTop`, `tendsto_gammaLStar_nhdsGT_zero`.
- **End-to-end synthesis & Section V Gaussian–Gamma benchmark (`GaussianBenchmark.lean`)**: `problem1_and_problem2_synthesis` on `searchProductMeasure` (`Measure.infinitePi`), `stageTargetProb_pos_of_ne`, `tendsto_toReal_klDiv_gaussianReal_one`, `overshoot_gaussianReal_le_half_log`, `benchmark_synthesis` (`N(0, 3/2)` vs `N(0, 1)`, `π = 1/10`, `ε = 1/100`, `L = gammaMeasure a 1` for `0 < a`), `benchmark_zero_switching_cost` (`a = 0`, `L = dirac 0`), `bmApprox_lt_costApprox_of_bl_pos`, and `gammaUStar_benchmark_bounds` (`6.792 < log 891 < 6.793`).
