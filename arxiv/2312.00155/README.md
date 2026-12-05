# A Threshold Greedy Algorithm for Noisy Submodular Maximization (`arXiv:2312.00155`)

Lean 4 (`v4.36.0`) formalization of *A Threshold Greedy Algorithm for Noisy Submodular Maximization* by Wenjing Chen, Shuo Xing, and Victoria G. Crawford (`arXiv:2312.00155`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *A Threshold Greedy Algorithm for Noisy Submodular Maximization*
- **Author(s)**: Wenjing Chen, Shuo Xing, Victoria G. Crawford
- **Copyright**: Copyright © 2023 Wenjing Chen, Shuo Xing, Victoria G. Crawford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00155 (`arXiv:2312.00155`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every declaration lives in `namespace Papers.arxiv_2312_00155` and is re-exported by `Papers/arxiv_2312_00155.lean`:

- [`Papers/arxiv_2312_00155/Concentration.lean`](Papers/arxiv_2312_00155/Concentration.lean):
  Hoeffding's inequality for independent `[0, R]`-valued averages (`hoeffding_mean_abs_ge_le`), counterexamples and sharp repairs for Appendix Lemmas 2–3, the logarithmic decay bound (`log_div_le_of_ge`), sub-Gaussianity of differences of independent noisy value evaluations (`subGaussian_marginalGain_of_indep_noisy_eval`), restated singleton and fixed-size concentration lemmas (`approx_max_singleton_prob`, `clean_event_fixed_size_prob`), and the anytime confidence radius `anytimeConfidenceRadius` with its sample-complexity inversion (`anytimeConfidenceRadius_le_of_ge`).
- [`Papers/arxiv_2312_00155/ThresholdGreedy.lean`](Papers/arxiv_2312_00155/ThresholdGreedy.lean):
  Cardinality-constrained monotone submodular maximization (`SM`) built directly on `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, and `weightedCoverage`; the data-summarization set-cover objective (`tagCoverage`); the `(ε, δ)`-PAC approximation predicate (`IsPACApprox`); geometric threshold round bounds (`one_sub_pow_thresholdRounds_le`, `thresholdRounds_le_ceil_hAlpha`, `thresholdRounds_le_hAlpha_of_exp_three_le`); and the deterministic and approximate-threshold approximation theorems (`noisyThresholdGreedy_approx`, `exactThresholdGreedy_approx`).
- [`Papers/arxiv_2312_00155/ConfidentSample.lean`](Papers/arxiv_2312_00155/ConfidentSample.lean):
  The `Confident Sample` (`CS`) adaptive stopping subroutine (`confidentSample`), its clean-event soundness (`confidentSample_sound_true`, `confidentSample_sound_false`), instance-dependent per-call sample bound (`confidentSample_samples_le_instBound`), and measurability (`measurableSet_confidentSample_true`).
- [`Papers/arxiv_2312_00155/ConfidentThresholdGreedy.lean`](Papers/arxiv_2312_00155/ConfidentThresholdGreedy.lean):
  The genuine adaptive noisy marginal-gain process (`NoisyMarginalProcess`), `Confident Threshold Greedy` (`CTG`: `ctgOutput`, `ctgSlotSamples`, `ctgTotalSamples`), the fixed-size baseline `EPS-AP` (`epsApOutput`, `epsApTotalSamples`), the adaptive chronological-slot union bound, the main high-probability approximation and instance-dependent sample complexity theorem (`ctg_main_theorem`), its `(2ε, δ)`-PAC corollary (`ctg_isPACApprox`), deterministic worst-case sample complexity (`ctg_totalSamples_le_worst_case`), and `epsAp_isPACApprox`.
- [`Papers/arxiv_2312_00155/Witness.lean`](Papers/arxiv_2312_00155/Witness.lean):
  Unconditional non-degenerate joint-hypothesis witness (`ctg_main_theorem_nonvacuity`) on a concrete strictly submodular 3-element, 4-tag set-coverage instance (`κ = 2`, `R = 2`, `α = 1/4`, `ε = 1/10`, `δ = 1/5`, `optValue = 4`, `f {0, 1} = 3 < 4 = f {0} + f {1}`) with an explicit `Measure.pi` scaled-Bernoulli `NoisyMarginalProcess`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2312_00155.*`) |
| :--- | :--- |
| Submodular / monotone / `SM` (`main.tex:133–139`) | `Cslib.Algorithms.Lean.Submodular.{IsSubmodular, marginalGain}`, `optValue`, `le_optValue`, `exists_opt_subset` |
| Threshold Greedy (`TG`, `main.tex:161`) | `exactThresholdGreedy`, `exactThresholdGreedy_approx` |
| Data summarization set cover (`main.tex:197`) | `tagCoverage`, `tagCoverage_eq_weightedCoverage`, `monotone_tagCoverage`, `isSubmodular_tagCoverage` |
| `EPS-AP` fixed-size baseline (`main.tex:219`) | `epsApOutput`, `epsApTotalSamples`, `epsAp_isPACApprox` |
| `CS` per-call sample bound (`main.tex:320–323, 348`) | `confidentSample`, `instSampleBound`, `confidentSample_samples_le_instBound` |
| Definition: PAC learning in `SM` (`main.tex:353–355`) | `IsPACApprox`, `isPACApprox_iff`, `IsPACApprox.prob_ge_of_feasible` |
| `CTG` main theorem & `(2ε, δ)`-PAC (`main.tex:145–146, 356`) | `ctgOutput`, `ctg_main_theorem`, `ctg_isPACApprox`, `ctg_totalSamples_le_worst_case` |
| Section 6 "Other Noisy Model" (`main.tex:359`) | `subGaussian_marginalGain_of_indep_noisy_eval` |
| Lemma 1: Hoeffding's Inequality (`\label{hoeffding}`, `main.tex:362–368`) | `hoeffding_mean_abs_ge_le` |
| Restated Lemma `\ref{lem:approx_max_singleton}` (`main.tex:370–394`) | `approx_max_singleton_prob` |
| Restated Lemma `\ref{lem:clean_event_fixed_size}` (`main.tex:396–409`) | `hAlpha`, `clean_event_fixed_size_prob` |
| Appendix Lemma 2 (`main.tex:411–420`) | `hoeffding_sample_complexity_literal_counterexample`, `hoeffding_sample_complexity_of_le_half`, `hoeffding_sample_complexity_sharp` |
| Appendix Lemma 3 (`main.tex:422–435`) | `hoeffding_confidence_interval_literal_counterexample`, `hoeffding_confidence_interval` |
| Appendix Lemma 4 (`\label{lem:logx_over_x}`, `main.tex:437–452`) | `antitoneOn_log_div_self`, `log_div_le_of_pos_of_ge`, `log_div_le_of_ge` |

## Upstream Reuse

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`, `weightedCoverage`, `IsSubmodular.marginalGain_le_of_monotone`, `IsSubmodular.sub_le_sum_marginalGain_of_monotone`, `monotone_weightedCoverage`, `isSubmodular_weightedCoverage`.
- `Mathlib.Probability.Moments.SubGaussian`: `HasSubgaussianMGF`, `hasSubgaussianMGF_of_mem_Icc`, `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`, `HasSubgaussianMGF.sub_of_indepFun`.
- `Mathlib.Probability.Independence.Basic`: `iIndepFun`, `iIndepFun.indepFun_finset`, `iIndepFun.precomp`, `iIndepFun_pi`.

## Formalization Notes

1. **Section 3 omission in staged `main.tex` (`arXiv:2312.00155`, `main.tex:179–182`)**: The staged source file `main.tex` includes the introductory paragraph of Section 3 referencing Sections `\ref{sec:prelim}`, `\ref{sect:alg}`, `\ref{sect:analysis}`, `Algorithm \ref{alg:ATG}`, `Algorithm \ref{alg:TAMG}`, and `Theorem \ref{mainthm}`, but does not include those TeX subsections. All explicit compiled definitions, lemmas, and proofs in `main.tex` are formalized 1-to-1, and `Confident Sample` (`CS`), `Confident Threshold Greedy` (`CTG`), `EPS-AP`, and the main PAC approximation and instance-dependent/worst-case sample complexity theorems are reconstructed faithfully from the explicit parameter formulas (`N₂`, `h(α)`, `d`), stopping comparisons (`main.tex:348`), sample complexity formula (`main.tex:322`), `(2ε, δ)`-PAC `(1 - 1/e - α)`-approximation statement (`main.tex:356`), and Appendix proofs (`main.tex:370–452`).
2. **Appendix Lemma 2 (`arXiv:2312.00155`, `main.tex:411–417`)**: The literal sample-size condition `N ≥ R^2 ln(1/δ) / t^2` yields the Hoeffding tail bound `2 δ^2`, which can exceed `δ` when `δ > 1/2`. `Papers.arxiv_2312_00155.hoeffding_sample_complexity_literal_counterexample` gives a concrete `Bernoulli(1/2)` counterexample at `N = 1`, `R = 1`, `t = 1/2`, `δ = 4/5` where the sample bound holds (`4 ln(5/4) ≤ 1`) yet the deviation probability is `1 > 4/5`. Two sharp repairs are proved: `hoeffding_sample_complexity_of_le_half` retains the exact formula of `main.tex:414` under `0 < δ ≤ 1/2`, and `hoeffding_sample_complexity_sharp` establishes the sharp Hoeffding bound `N ≥ R^2 ln(2/δ) / (2 t^2)` for all `δ > 0` (which matches the formula for `N₂` in `main.tex:401`).
3. **Appendix Lemma 3 (`arXiv:2312.00155`, `main.tex:422–432`)**: Line 430 prints `P(μ ∈ [X̄ - c, X̄ + c]) ≤ δ` with reversed membership (`∈` instead of `∉`). `Papers.arxiv_2312_00155.hoeffding_confidence_interval_literal_counterexample` exhibits a `Bernoulli(1/2)` counterexample at `N = 1`, `R = 1`, `δ = 1/2`, `c = 1` where the probability equals `1 > 1/2`, and `hoeffding_confidence_interval` proves the intended complement bound `P(μ ∉ [X̄ - c, X̄ + c]) ≤ δ`.
4. **Appendix Lemma 4 (`\label{lem:logx_over_x}`, `arXiv:2312.00155`, `main.tex:437–452`)**: The statement tacitly requires `a > 0` so that `log(2/a)` is defined, and the proof at `main.tex:447` remarks that `log x / x` decreases for `x ≥ 2`, whereas monotonicity holds on `[e, ∞)` (`antitoneOn_log_div_self`). The theorem conclusion `log x / x ≤ a` holds for all `a > 0` and `x > 0` (proved via `e⁻¹ ≤ a` vs. `a < e⁻¹`, where `(2/a) log(2/a) > e`, in `log_div_le_of_pos_of_ge` and `log_div_le_of_ge`).
5. **Restated Lemma `\ref{lem:clean_event_fixed_size}` (`arXiv:2312.00155`, `main.tex:396–409`) and threshold round count**: Lines 399 and 406 contain minor typographical omissions (`∀ t ∈ ℕ_+` and missing `≥ ε` inside `P(...)`). For the geometric threshold schedule `w_r = (1 - α)^(r + 1) max(d, 0)` with `L = thresholdRounds κ α = ⌈log(κ/α) / (-log(1 - α))⌉`, we prove `(1 - α)^L ≤ α / κ` unconditionally (`one_sub_pow_thresholdRounds_le`), `L ≤ ⌈h(α)⌉` for all `κ ≥ 1, α ∈ (0, 1)` (`thresholdRounds_le_ceil_hAlpha`), and `L ≤ h(α)` whenever `κ / α ≥ e³` (`thresholdRounds_le_hAlpha_of_exp_three_le`).
6. **Empirical evaluations (`main.tex:189–295, 455–528`)**: Experimental plots on Delicious, Corel5k, and EuAll are computational benchmarks outside the scope of theorem proving; the underlying set-cover objective for noisy data summarization (`main.tex:197`) is formalized as `tagCoverage`.
