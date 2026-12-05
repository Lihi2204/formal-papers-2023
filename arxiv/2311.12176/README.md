# Covert Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits

Lean 4 formalization of Meng-Che Chang and Matthieu R. Bloch, *Covert Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits* (`arXiv:2311.12176v1`, `cs.IT` / `math.IT`, 2023).

## Overview

The paper studies online sequential decision making under an active covertness constraint against an adversary (Willie) who observes all channel outputs with total relative entropy bounded by a fixed constant $\eta > 0$ relative to the null-action product law $q_0^{\otimes m}$:

1. **Covert Active Hypothesis Testing `(P1)`**: Sequential hypothesis testing over a parameter set $\Theta$ using a causal randomized policy $\pi$ with time budget $\mathbb{E}[\tau] \le n$. Theorems 1 and 2 characterize the optimal $\eta$-covert error exponent as
   $$E_{\mathrm{P1}}^*(\eta) = \sqrt{2\eta} \max_{P_X \in \Delta(\mathcal{X} \setminus \{0\})} \min_{\theta \neq \theta'} \frac{\sum_{x \neq 0} P_X(x)\, D(q_\theta^x \Vert q_{\theta'}^x)}{\sqrt{\chi^2\!\left(\sum_{x \neq 0} P_X(x)\, q_\theta^x \,\middle\Vert\, q_0\right)}}.$$
2. **Covert Fixed-Confidence Best-Arm Identification `(P2)`**: Fixed-confidence best-arm identification for a $K$-armed unit-variance Gaussian bandit $\mathcal{V} = \{\nu_x\}_{x=1}^K$ with null arm $x = 0$ and error budget $\delta \to 0^+$. Theorems 3 and 4 characterize the optimal $\eta$-covert sample-complexity exponent $\liminf_{\delta \to 0^+} \frac{|\log \delta|}{\mathbb{E}[\tau]}$ as
   $$E_{\mathrm{P2}}^*(\eta) = \sqrt{2\eta} \max_{P_X \in \Delta(\mathcal{X} \setminus \{0\})} \inf_{\mathcal{V}' \in \mathrm{Alt}(\mathcal{V})} \frac{\sum_{x \neq 0} P_X(x)\, D(\nu_x \Vert \nu_x')}{\sqrt{\chi^2\!\left(\sum_{x \neq 0} P_X(x)\, q_x \,\middle\Vert\, q_0\right)}}.$$

## Formalized Results

All declarations live in `namespace Papers.«arxiv-2311.12176»`.

| Paper Reference | Formal Declaration(s) | Module |
|---|---|---|
| Section 3.1: Causal policies, trajectory law, stopping time $\tau$ | `Policy`, `trajLaw`, `dummyPolicy`, `nullPolicy`, `zLaw`, `nullProdZ`, `stopTime`, `armCount`, `activePulls`, `stoppedArmPulls` | `Model.lean` |
| Section 3.2, Definition 1 & Remark 1: `(P1)` constraints, achievability, and asymptotics | `timeBudgetOk`, `errProbP1`, `covertnessP1`, `IsAchievableP1`, `optExponentP1`, `remark1_asymptotic` | `ModelConstraints.lean` |
| Section 3.3, Definition 2 & Remarks 2–3: `(P2)` constraints, achievability, and Gaussian bandits | `GaussianBandit`, `altBandits`, `confidenceOk`, `errProbP2`, `covertnessP2`, `IsAchievableP2`, `optExponentP2`, `remark2_asymptotic` | `ModelConstraints.lean` |
| Section 4.1, Theorem 1 (Achievability for `(P1)`) | `p1OptValue`, `glrPolicy`, `glrPolicy_errProbP1_le`, `isAchievableP1_of_lt`, `thm_main_result1`, `thm_main_result1_fintype` | `SequentialTestingRate.lean`, `SequentialTestingPolicy.lean`, `SequentialTestingAchievability.lean` |
| Section 4.1, Tables 1 & 2 | `bernoulliTable1`, `bernoulliTable2`, `bernoulliTable1_table2_thm1`, `bernoulliTable1_table2_glr_tight`, `bernoulliTable1Perturbed_table2_minimax` | `ModelConstraints.lean`, `SequentialTestingAchievability.lean`, `SequentialTestingTightness.lean` |
| Section 4.1, Theorem 2 (Converse for `(P1)`) | `IsMLControlPolicy`, `thm_main_result2`, `thm_main_result2_fintype`, `thm_main_result2_nonvacuity` | `SequentialTestingConverse.lean`, `SequentialTestingConverseII.lean`, `SequentialTestingTightness.lean` |
| Section 4.2, Theorem 3 (Achievability for `(P2)`) | `p2OptValue`, `cTrackPolicy`, `cTrackPolicy_errProbP2_le`, `cTrackPolicy_confidenceOk`, `cTrackPolicy_covertnessP2`, `thm_main_result3` | `BanditPolicy.lean`, `BanditStoppingAnalysis.lean`, `BanditAchievability.lean` |
| Section 4.2, Table 3 | `gaussianTable3`, `gaussianTable3_thm3` | `ModelConstraints.lean`, `BanditAchievability.lean` |
| Section 4.2, Theorem 4 (Converse for `(P2)`) | `IsBanditControlPolicy`, `UniformlyPacP2`, `TauConcentratesP2`, `thm_main_result4`, `thm_main_result4_nonvacuity` | `BanditConverse.lean`, `BanditConverseTail.lean`, `BanditConverseWitness.lean` |
| Section 5, Lemma 1 (Bretagnolle–Huber Inequality) | `bretagnolle_huber`, `bretagnolle_huber_uncond`, `ofReal_neg_log_two_mul_le_klDiv` | `DivergenceTools.lean` |
| Section 5, Lemma 2 (Relative Entropy Decomposition) | `klDiv_trajLaw_frestrictLe`, `klDiv_trajLaw_eq_sum_stoppedArmPulls` | `DivergenceTools.lean` |
| Section 5, Lemma 3 (Bernstein's Inequality) | `bernstein_sum_ge_le`, `bernstein_sum_le_neg_le` | `SequentialDivergence.lean` |
| Section 5, Lemma 4 (Freedman's Inequality) | `freedman_supermartingale_ge_le`, `freedman_martingale_abs_ge_le` | `SequentialDivergence.lean` |
| Section 6 & Appendix A, Lemma 5 (ML Error Tail Bound) | `lem1_mlWrong_tail_bound`, `lem1_mlWrong_tail_bound_of_actionProb_ge`, `trajLaw_stopped_change_of_measure_le` | `LikelihoodRatioMartingale.lean` |
| Section 7 & Appendices B–C, Lemmas 6–7 (Converse Drift & Action Decay) | `lem2_stopTime_ge`, `actionProb_ge_of_lt_exponentP1`, `lem3_actionProb_le` | `SequentialTestingConverse.lean`, `SequentialTestingConverseII.lean` |
| Section 8 & Appendices D–E, Bandit Lemmas 1–4 | `lem_bandit_0_general`, `lem_bandit_0_cTrackPolicy`, `cTrackPolicy_stopTime_lower_sq`, `gaussian_anytime_mean_bound`, `sup_sum_process_tail_le` | `BanditDivergenceTools.lean`, `BanditStoppingAnalysis.lean` |
| Bloch (2016) Lemma 1 & Wang–Wornell–Zheng Chain Rule | `klDiv_mix_le`, `bloch_lemma1_lower_uniform`, `card_mul_klDiv_avgMarginal_zLaw_le` | `BlochDivergence.lean`, `SequentialDivergence.lean` |
| Formal Counterexamples & Sharp Repairs | `erratum_freedman_factor_two`, `erratum_table2_null_support`, `erratum_misspecified_gaussian_alt_formula`, `erratum_gaussian_chisq_mixture_formula`, `erratum_klDiv_null_substitution_false`, `erratum_bandThresholdFun_non_injective`, `erratum_rawAlpha_gt_one`, `erratum_assumption4_not_implies_assumption5`, `erratum_assumption4_not_implies_alpha_lt_one`, `erratum_table1_hkl_pos_violation`, `erratum_lattimore_prop33_9_a_lt_K` | `Errata.lean`, `SequentialTestingTightness.lean` |

## Formalization Notes

During formalization of `arXiv:2311.12176v1`, the following minor local discrepancies in compiled source displays and proof steps were encountered, witnessed by formal counterexamples under standard Lean axioms, and repaired so that all main results (Theorems 1–4) hold in full:

1. **Missing factor of `2` in Freedman's inequality (`main.tex:478–494`, display at `main.tex:490`)**: The stated tail bound omits the factor of `2` in `exp(-δ² / (2 (σ² + C δ / 3)))`. `Papers.«arxiv-2311.12176».erratum_freedman_factor_two` (`Errata.lean`) verifies this on a single fair `{-1, +1}` Rademacher step (`1 / 2 > exp(-3 / 4)`), and `Papers.«arxiv-2311.12176».freedman_supermartingale_ge_le` (`SequentialDivergence.lean`) supplies the standard bound with `2`.
2. **Table 2 null-arm support (`main.tex:312–323, 330`)**: Setting `q_θ^0(1) = 0` (`Bern(0)`) alongside active laws `Bern(0.6)` and `Bern(0.9)` makes `χ²(q_θ^x ‖ q_θ^0) = ∞`, collapsing `p1OptValue` to `0` (`Papers.«arxiv-2311.12176».erratum_table2_null_support`, `Errata.lean`). Parameterizing `bernoulliTable2 q₀` for `0 < q₀ < 3 / 5` restores `0 < p1OptValue` and Theorem 1 (`Papers.«arxiv-2311.12176».bernoulliTable1_table2_thm1`).
3. **Gaussian alternative-bandit display (`main.tex:375, 384`)**: The source displays at `main.tex:375` and `main.tex:384` write `μ(ν₁) - μ(νₓ)^2` without grouping `(μ(ν₁) - μ(νₓ))²` and omit the null-arm comparison branch `x = 0` (relevant when arm means can be negative). `Papers.«arxiv-2311.12176».erratum_misspecified_gaussian_alt_formula` (`Errata.lean`) gives a nonnegative bandit where the unparenthesized formula is `-161 / 800 < 0 < gaussianAltValue`; `Papers.«arxiv-2311.12176».gaussianAltFormula` and `Papers.«arxiv-2311.12176».gaussianAltValue_eq_inf'_of_nonneg` (`BanditDivergenceTools.lean`) establish the exact expression.
4. **Gaussian mixture `χ²`-divergence (`main.tex:380, 384`)**: The source display at `main.tex:380` writes `exp((∑_{x ≠ 0} P̄_X(x) μ(q_x))²) - 1` rather than the mixture formula `∑_{x,y} P̄_X(x) P̄_X(y) exp(μ(q_x) μ(q_y)) - 1`. `Papers.«arxiv-2311.12176».erratum_gaussian_chisq_mixture_formula` (`Errata.lean`) proves the strict inequality on Table 3, and `Papers.«arxiv-2311.12176».toReal_chiSqDiv_gaussianReal_mix_eq` (`BanditDivergenceTools.lean`) proves the exact formula.
5. **Null-distribution mixture substitution in converse proofs (`main.tex:863, 1371`)**: Replacing an active-arm distribution on a bad event with `q₀` does not monotonically decrease `D(· ‖ q₀)`, even under the standing finite-`χ²` and no-null-mixture hypotheses (`Papers.«arxiv-2311.12176».erratum_klDiv_null_substitution_false`, `Errata.lean`, on a `Fin 3` channel with `q 0 = (3/8, 3/8, 1/4)`, `q 1 = (3/4, 1/16, 3/16)`, `q 2 = (1/16, 3/4, 3/16)`). Both `Papers.«arxiv-2311.12176».thm_main_result2` and `Papers.«arxiv-2311.12176».thm_main_result4` bypass this step by applying Bloch's uniform lower bound directly to the true time-averaged action mixture.
6. **Non-injectivity of `f(a) = exp(K - a) (a / K)^K` on `(0, ∞)` (`main.tex:943, 951–953`)**: `f` increases on `(0, K]` and decreases strictly only on `[K, ∞)`, so every `δ ∈ (0, 1)` has two preimages (`Papers.«arxiv-2311.12176».erratum_bandThresholdFun_non_injective`, `Errata.lean`). `bandThresholdInv` (`BanditDivergenceTools.lean`) selects the decreasing branch `[K, ∞)`.
7. **Unclamped active-sampling rate `α_{𝒱'}^ζ` (`main.tex:969–977`)**: The unclamped formula at `main.tex:969` (both in its literal unregularized form for every `IsZetaWeights ζ w` and in the regularized `rawAlpha`) can exceed `1` on valid unique-best-arm bandits as arm gaps grow (`Papers.«arxiv-2311.12176».erratum_rawAlpha_gt_one`, `Errata.lean`). `cTrackPolicy` (`BanditPolicy.lean`) clamps `rawAlpha` to `[alphaLo δ, alphaHi δ] ⊆ (0, 1 / 2]`, agreeing with `rawAlpha` near `V` for small `δ`.
8. **Ratio regularity vs. polylogarithmic decay (`main.tex:421, 428–433, 1277`)**: Ratio regularity (`main.tex:421`) implies neither `main.tex:430–432` (`Papers.«arxiv-2311.12176».erratum_assumption4_not_implies_assumption5`, `Errata.lean`) nor `0 < α < 1` (`Papers.«arxiv-2311.12176».erratum_assumption4_not_implies_alpha_lt_one`, `Errata.lean`). The formalization retains `main.tex:430–432` directly in `IsBanditControlPolicy` and proves `Papers.«arxiv-2311.12176».thm_main_result4` for arbitrary `α > 0` (including the optimal `α = 1`).
9. **Zero-KL active pairs in Table 1 (`main.tex:299–310, 1574–1601`)**: Table 1 has `D(ν_a^1 ‖ ν_b^1) = 0` and `D(ν_b^2 ‖ ν_c^2) = 0` (`Papers.«arxiv-2311.12176».erratum_table1_hkl_pos_violation`, `SequentialTestingTightness.lean`), whereas Appendix C assumes strict per-arm KL positivity. Tight converse bounds are proved directly on Table 1 (`Papers.«arxiv-2311.12176».bernoulliTable1_table2_glr_tight`), alongside the full minimax identity on arbitrary small perturbations (`Papers.«arxiv-2311.12176».bernoulliTable1Perturbed_table2_minimax`).
10. **Missing `a ≥ |𝒳| - 1` threshold condition in Lattimore Proposition 33.9 (`main.tex:1158–1170`, hypothesis at `main.tex:1164`)**: The quoted joint maximal tail bound states *"for any $a > 0$"*, but fails whenever `0 < a < K` (where `K = |𝒳| - 1`). `Papers.«arxiv-2311.12176».erratum_lattimore_prop33_9_a_lt_K` (`Errata.lean`) refutes the `0 < a` statement for `K = 2`, `a = 1 / 2`, `g ≡ 0`, and two independent `Bernoulli(1 / 3)` constant processes (`5 / 9 > (1 / 16) * exp(3 / 2)`), and `Papers.«arxiv-2311.12176».sup_sum_process_tail_le` (`BanditDivergenceTools.lean`) supplies the sharp repaired bound under `(K : ℝ) ≤ a` (which holds automatically for `a = bandThresholdInv K δ ≥ K` in the proof of Theorem 3).

## Module Structure

- `Papers/arxiv-2311.12176.lean`: Root umbrella module re-exporting all 22 sub-modules.
- `Papers/arxiv-2311.12176/Model.lean`: Causal policies, Ionescu–Tulcea trajectory measure `trajLaw`, Adversary observation marginal `zLaw`, stopping time `stopTime`, and arm-pull counters.
- `Papers/arxiv-2311.12176/ModelConstraints.lean`: `(P1)` and `(P2)` constraints, achievability definitions, Gaussian bandits, `altBandits`, Remarks 1–2, and Tables 1–3.
- `Papers/arxiv-2311.12176/DivergenceTools.lean`: Bretagnolle–Huber inequality and stopping-time relative entropy decomposition.
- `Papers/arxiv-2311.12176/BlochDivergence.lean`: Bloch (2016) quadratic KL vs. $\chi^2$ upper bound and uniform-simplex lower bound.
- `Papers/arxiv-2311.12176/SequentialDivergence.lean`: One-step `zLaw` relative entropy chain rule, marginal averaging bound, Freedman's inequality, and Bernstein's inequality.
- `Papers/arxiv-2311.12176/BanditDivergenceTools.lean`: Stopping threshold function `bandThresholdFun` and inverse `bandThresholdInv`, closed-form Gaussian alternative value `gaussianAltValue`, exact Gaussian mixture $\chi^2$-divergence, and anytime Gaussian deviation bounds (Lattimore Lemma 33.8 & Proposition 33.9).
- `Papers/arxiv-2311.12176/LikelihoodRatioMartingale.lean`: Step and path log-likelihood ratios, maximum-likelihood estimator `mlEst`, Freedman martingale concentration, and stopped change-of-measure lemma.
- `Papers/arxiv-2311.12176/RewardTableCoupling.lean`: Pre-generated reward-table trajectory simulation coupling `trajLaw` with i.i.d. arm reward tables.
- `Papers/arxiv-2311.12176/SequentialTestingRate.lean`: `(P1)` minimax rate `p1OptValue`, positivity, and near-optimal weight selection.
- `Papers/arxiv-2311.12176/SequentialTestingPolicy.lean`: Covert GLR policy `glrPolicy`, time-budget verification, and `(P1)` covertness verification.
- `Papers/arxiv-2311.12176/SequentialTestingAchievability.lean`: Error-probability decay and Theorem 1 (`thm_main_result1`, `thm_main_result1_fintype`, `bernoulliTable1_table2_thm1`).
- `Papers/arxiv-2311.12176/SequentialTestingConverse.lean`: `(P1)` control-policy regularity, log-likelihood drift lower bound, and Lemma 6 (`lem2_stopTime_ge`).
- `Papers/arxiv-2311.12176/SequentialTestingConverseII.lean`: Appendix C active-action decay (`lem3_actionProb_le`) and Theorem 2 (`thm_main_result2`, `thm_main_result2_fintype`).
- `Papers/arxiv-2311.12176/SequentialTestingTightness.lean`: Tightness of `glrPolicy` on Table 1 without strict per-arm KL positivity, `thm_main_result2_nonvacuity`, and minimax optimality on perturbed Table 1 (`bernoulliTable1Perturbed_table2_minimax`).
- `Papers/arxiv-2311.12176/BanditAltSurrogate.lean`: Empirical bandit `empBandit` and continuous alternative-value surrogate `contAltValue`.
- `Papers/arxiv-2311.12176/BanditPolicy.lean`: `(P2)` minimax rate `p2OptValue`, clamped active-sampling rate `cTrackAlpha`, C-tracking arm distribution `cTrackArmDist`, and covert C-tracking policy `cTrackPolicy`.
- `Papers/arxiv-2311.12176/BanditStoppingAnalysis.lean`: Empirical bandit concentration (`lem_bandit_0_general`, `lem_bandit_0_cTrackPolicy`) and high-probability stopping-time upper bound (`cTrackPolicy_stopTime_upper`).
- `Papers/arxiv-2311.12176/BanditAchievability.lean`: Fixed-confidence error bound, `(P2)` covertness bound, Theorem 3 (`thm_main_result3`), and Table 3 instantiation (`gaussianTable3_thm3`).
- `Papers/arxiv-2311.12176/BanditConverse.lean`: `(P2)` control-policy regularity (`IsBanditControlPolicy`, `UniformlyPacP2`, `TauConcentratesP2`), expected pull-count lower/upper bounds, and Theorem 4 (`thm_main_result4`).
- `Papers/arxiv-2311.12176/BanditConverseTail.lean`: Stationary witness policy `witnessPolicy`, `IsBanditControlPolicy` regularity, PAC confidence bound, finite-horizon KL covertness bound, Freedman pull-count bounds, and exponential stopping-time upper tail.
- `Papers/arxiv-2311.12176/BanditConverseWitness.lean`: Stopping-time lower-tail and expectation bounds, `TauConcentratesP2` verification, and unconditional joint-hypothesis non-vacuity (`thm_main_result4_nonvacuity`) for Theorem 4 on `gaussianTable3`.
- `Papers/arxiv-2311.12176/Errata.lean`: Formal counterexamples and edge-case witnesses for the source discrepancies documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Covert Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits*
- **Author(s)**: Meng-Che Chang, Matthieu R. Bloch
- **Copyright**: Copyright © 2023 Meng-Che Chang, Matthieu R. Bloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12176 (`arXiv:2311.12176v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
