# Formalization of `arXiv:2310.01547v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the near-optimality of betting confidence sets for bounded means*
- **Author(s)**: Shubhanshu Shekhar, Aaditya Ramdas
- **Copyright**: Copyright © 2023 Shubhanshu Shekhar, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01547 (`arXiv:2310.01547`, pinned to `arXiv:2310.01547v2`, 2023-10-02); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes the mathematical definitions, constructions, facts, lemmas, propositions, and theorems of Shekhar and Ramdas, *On the near-optimality of betting confidence sets for bounded means* (`arXiv:2310.01547v2`, compiled source `newMain.tex`), inside `namespace Papers.arxiv_2310_01547` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem` axioms. Where the source preprint contains minor typographical or statement discrepancies, we formally refute the literal formulas (`not_uniform_regret_mixtureBetZeroInit`, `not_fact_limiting_computations_sqrt`, `not_fact_limiting_computations_sqrt_trunc`, `not_lemma_coarse_betting_CI_sigma_factor`, `not_prop_second_order_mpeb_literal`) and prove the sharp repaired statements together with all downstream theorems (see [Formalization Notes](#formalization-notes)).

## Modules

Root module: [`Papers.arxiv_2310_01547`](Papers/arxiv_2310_01547/) exports all 23 submodules:

| Module | Coverage |
|---|---|
| `Defs.lean` | Confidence intervals/sequences, widths, first-order limiting widths (`gammaLe`/`gammaLt`/`gammaEq`), Hoeffding/Bernstein/MP-EB/PrPl-EB/betting CIs, regret, and mixture betting definitions |
| `PayoffRecovery.lean` | Betting CI/CS validity (`isConfidenceInterval_bettingCI`, `bettingCS_time_uniform_valid`, `bettingCS_isConfidenceSequence`), Fan's inequality, Hoeffding & PrPl-EB payoff recovery (Remark 2.1, `remark:prpieb-ci-as-betting`) |
| `MixtureStrategy.lean` | Positivity, predictability, `≤ log(n+1)` and `≤ 1.8 log n` regret bounds for continuous mixture betting, anytime CS validity, Orabona–Jun CS validity, and refutation of literal `λ_1 = 0` initialization |
| `LimitingWidth.lean` | First-order widths for Hoeffding/Bernstein/MP-EB, Borel–Cantelli, Wald's equation, repaired `fact:limiting-computations` (`log(2/α)` limit), Fact 3.1 (`fact:eb-ci`), and `not_fact_limiting_computations_sqrt{_trunc}` |
| `LimitingWidthBetting.lean` | Outer enclosure `fanCI` (Lemma 9.1, `lemma:betting-CI-1`) and high-probability prefix event `eventE` with `P(E_t^c) ≤ 8 / t^2` (Lemma 9.2, `lemma:betting-CI-2`) |
| `LimitingWidthBettingChain.lean` | A.s.-finite threshold time (Lemma 9.3, `lemma:betting-CI-3`), Theorem 3.2 (`bettingCI_vs_ebCI`, `bettingCI_vs_ebCI_trunc`), and the full §2.1 `firstOrderWidth` ordering chain |
| `InfoProjection.lean` | General `klInfPlus`/`klInfMinus`/`klInfPlusInv`/`klInfMinusInv` (Definition 4.1, `def:klinf`) and `[0, 1]` specializations bridged to `InformationTheory.klInfGe`/`klInfLe` |
| `InfoProjectionDual.lean` | Inverse projection continuity/attainment, `dualPayoffObj` (`eq:klinf-dual`) bridged to `klDualObj`/`klDualSup`, and differentiability / root uniqueness |
| `InfoProjectionLocal.lean` | Closed-interval dual attainment, optimal bets `optBetPlus`/`optBetMinus`, Honda–Takemura FOC, and Lemma 10.2 (`lemma:small-lambda-star`) |
| `NonasympCILower.lean` | Univariate CI width lower bound (Proposition 4.3, `prop:lower-bound-1`), multivariate projection `klInfMulti`/`klInfMultiInv`, and multivariate CI diameter lower bound (Proposition 6.1, `prop:multivariate-lower-bound-1`) |
| `LowerBoundInstantiations.lean` | Section 6.1 closed-form Bernoulli and fixed-variance Gaussian lower-bound instantiations (`prop_lower_bound_1_bernoulli`, `prop_lower_bound_1_gaussian`) and quantile oracle CIs |
| `NonasympCIUpper.lean` | Empirical projections `hatKLPlus`/`hatKLMinus`, random betting CI upper bound (`prop_betting_ci_width_random_sharp`, `prop_betting_ci_width_random`), refutation `not_lemma_coarse_betting_CI_sigma_factor`, and repaired Lemma 10.1 (`lemma_coarse_betting_CI`) |
| `NonasympCIUpperDet.lean` | Empirical projection concentration (Lemma 10.3, `lemma_klinf_concentration_{plus,minus}`), `BettingCILargeN`, and deterministic betting CI width upper bound (Theorem 4.6, `prop_betting_ci_width_deterministic{_eventually}`) |
| `NonasympCS.lean` | Confidence sequence effective width (`stoppingTimeWidth`, `effectiveWidth`), Lemmas 11.1–11.2 (`lemma_lower_bound_2_1`, `lemma_lower_bound_2_2`), univariate CS lower bound (Proposition 5.4, `prop_lower_bound_2`), and multivariate CS lower bound (Proposition 6.2, `prop_multivariate_lower_bound_2`) |
| `NonasympCSUpper.lean` | Strict interior support (`StrictSupportIcc`), oracle wealth processes and stopping times `oracleStopPlus`/`oracleStopMinus`, and Lemma 11.3 (`lemma:oracle-stopping-time`) |
| `NonasympCSUpperMain.lean` | Wald + Jensen upper bounds on oracle stopping times and Theorem 5.6 (`prop_betting_cs_width_of_regret`, `prop_betting_cs_width_log_succ`, `prop_betting_cs_width`) |
| `SamplingWithoutReplacement.lean` | WoR setup, Hoeffding's convex relation (`fact_hoeffding_relation`), Serfling and Hoeffding–Serfling inequalities (`fact_wor_serfling`, `fact_wor_hoeffding_1`), `worBernsteinCI`, `WorLimitingAssumption`, Lemmas 13.5–13.6 (`lemma_eb_cs_width_1`, `lemma_eb_cs_width_2`) |
| `SamplingWithoutReplacementBernstein.lean` | Bardenet–Maillard (2015, Corollary 3.6) Bernstein–Serfling maximal and fixed-sample concentration inequalities (`fact_wor_bernstein_upper`, `_lower`, `_two_sided`, `_two_sided_half`, `_ci`, `_ci_half`) |
| `SamplingWithoutReplacementBetting.lean` | WoR numerator/denominator limiting computations (Lemmas 13.7–13.8, `lemma_eb_cs_width_3`, `lemma_eb_cs_width_4`), WoR PrPl-EB limiting width, and rescaled Fan enclosure `worFanCI` |
| `SamplingWithoutReplacementMain.lean` | Band approximation (Lemmas 13.9–13.10, `lemma_wor_lemma_2`, `lemma_wor_lemma_3`) and WoR limiting-width comparison (Proposition 6.4, `prop_wor_limiting_width` and `ceil`/`floor`/`trunc` corollaries) |
| `SecondOrderWidth.lean` | Second-order limiting width (`secondOrderStat`), Hoeffding/Bernstein deterministic limits, CLT for `empVarianceUnbiased`, delta method, repaired Proposition 6.7 (`prop_second_order_mpeb`), and `not_prop_second_order_mpeb_literal` |
| `SecondOrderPrPl.lean` | Second-order width expansion for PrPl-EB (`prop_second_order_prpl`, `prop_second_order_prpl_trunc`, `prop_second_order_prplCI_trunc`) |
| `Witnesses.lean` | Active joint non-vacuity witnesses instantiating all main theorems on non-degenerate `[0, 1]`, Gaussian, 2D multivariate, and WoR populations |

## Source-to-Lean Correspondence

| Paper Reference (`newMain.tex`) | Formalization |
|---|---|
| §2.1 Hoeffding, Bernstein, MP-EB, PrPl-EB (`105–159`) | `hoeffdingCI`, `bernsteinCI`, `mpebCI`, `prplCI`, `firstOrderWidth_*`, §2.1 chain in `LimitingWidthBettingChain` |
| Remark 2.1 (`remark:prpieb-ci-as-betting`, `179–192`) | `hoeffdingPayoff_eq_hoeffdingCI_Ioo`, `prplPayoff_eq_prplCI_Ioo` (`PayoffRecovery`) |
| Definition 2.2 (`def:betting-CI-def`, `195–204`) | `bettingWealth`, `bettingCI`, `isConfidenceInterval_bettingCI` |
| §2.2 Log-optimal betting & regret (`207–224`) | `bettingRegret`, `IsNoRegret` |
| Definition 2.3 (`def:mixture-method`, `225–233`) | `mixtureWealth`, `mixtureBet`, `bettingRegret_mixtureBet_le_{log_succ,log_add_two,const_mul_log}`, `isNoRegret_mixtureBet`, `not_uniform_regret_mixtureBetZeroInit` |
| Eq. `eq:orabona-jun` (`234–239`) | `orabonaJunCS`, `orabonaJunCS_cs_valid` |
| Fact 3.1 (`fact:eb-ci`, `245–251`) | `isConfidenceInterval_prplCI_trunc`, `firstOrderWidth_prplCI`, `firstOrderWidth_prplCI_trunc` |
| **Theorem 3.2** (`prop:betting-CI-vs-EB-CI`, `264–272`) | `bettingCI_vs_ebCI`, `bettingCI_vs_ebCI_trunc` |
| Definition 4.1 (`def:klinf`, `eq:inverse-klinf`, `eq:inverse-klinf-minus`, `304–316`) | `klInfPlus`, `klInfMinus`, `klInfPlusInv`, `klInfMinusInv`, `[0, 1]` unit specializations |
| **Proposition 4.3** (`prop:lower-bound-1`, `323–329`) | `prop_lower_bound_1`, `prop_lower_bound_1_binaryKL` |
| **Theorem 4.6** (`prop:betting-ci-width`, `eq:ci-random-upper-bound`, `eq:ci-deterministic-upper-bound`, `368–380`) | `prop_betting_ci_width_random_sharp`, `prop_betting_ci_width_random`, `prop_betting_ci_width_deterministic`, `prop_betting_ci_width_deterministic_eventually` |
| Definition 5.1 (`def:betting-CS-def`, `406–416`) | `bettingCS_time_uniform_valid`, `bettingCS_isConfidenceSequence`, `mixtureWealthExt_cs_valid` |
| Definition 5.2 (`def:effective-width`, `425–437`) | `stoppingTimeWidth`, `effectiveWidth`, `effectiveWidth_eq_of_antitone`, `effectiveWidth_hoeffdingCI` |
| **Proposition 5.4** (`prop:lower-bound-2`, `452–460`) | `prop_lower_bound_2_binaryKL`, `prop_lower_bound_2`, `prop_lower_bound_2_infinitePi` |
| Assumption 5.5 (`assump:support`, `467–470`) | `StrictSupportIcc` |
| **Theorem 5.6** (`prop:betting-cs-width`, `472–480`) | `prop_betting_cs_width`, `prop_betting_cs_width_log_succ`, `prop_betting_cs_width_of_regret` |
| §6.1 Bernoulli & Gaussian instantiations (`504–522`) | `prop_lower_bound_1_bernoulli{_binaryKL,}`, `prop_lower_bound_1_gaussian{_binaryKL,}`, `binomialOracleWidth`, `gaussianOracleWidth`, `isConfidenceInterval_gaussianOracleCI`, `lower_bound_le_gaussianOracleWidth` |
| **Proposition 6.1** (`prop:multivariate-lower-bound-1`, `541–548`) | `klInfMulti`, `klInfMultiInv`, `prop_multivariate_lower_bound_1{_binaryKL,_of_forall_norm_le,}` |
| **Proposition 6.2** (`prop:multivariate-lower-bound-2`, `561–568`) | `stoppingTimeWidthMulti`, `effectiveWidthMulti`, `prop_multivariate_lower_bound_2{_binaryKL,_infinitePi,}` |
| Assumption 6.3 (`assump:eb-cs-limiting-width`, `585–592`) | `WorLimitingAssumption` |
| **Proposition 6.4** (`prop:wor-limiting-width`, `598–604`, Remark 6.5, `607–609`) | `prop_wor_limiting_width`, `prop_wor_limiting_width_ceil`, `prop_wor_limiting_width_floor`, `worBernsteinWidth_tendsto`, `remark_wor_bernstein_lt_prpl_half` |
| Definition 6.6 (`def:second-order-limiting-width`, `616–622`) | `secondOrderStat`, `secondOrderWidth_hoeffding`, `secondOrderWidth_bernstein` |
| **Proposition 6.7** (`prop:second-order-mpeb`, `624–634`) | `prop_second_order_mpeb`, `prop_second_order_mpeb_zero_mean`, `not_prop_second_order_mpeb_literal`, `prop_second_order_prpl`, `prop_second_order_prpl_trunc`, `prop_second_order_prplCI_trunc` |
| App. A Facts (`fact:borel-cantelli`, `fact:walds-equation`, `def:fans-inequality`, `fact:limiting-computations`) | `borel_cantelli_first`, `walds_equation`, `fan_inequality`, `prplBet_sum_tendsto_ae`, `four_mul_psiE_prplBet{_trunc,}_weighted_sum_tendsto_ae`, `not_fact_limiting_computations_sqrt{_trunc}` |
| App. B Lemmas 9.1–9.3 (`lemma:betting-CI-1..3`, `703–748`) | `lemma_betting_CI_1{_trunc,}`, `lemma_betting_CI_2`, `lemma_betting_CI_3{_trunc,}` |
| App. C Lemmas 10.1–10.3 (`lemma:coarse-betting-CI`, `lemma:small-lambda-star`, `lemma:klinf-concentration`, `appendix:n-large-enough`) | `not_lemma_coarse_betting_CI_sigma_factor`, `lemma_coarse_betting_CI{_prob,}`, `lemma_small_lambda_star_{plus,minus}`, `lemma_klinf_concentration_{plus,minus}`, `BettingCILargeN`, `eventually_bettingCILargeN` |
| App. D Lemmas 11.1–11.3 (`lemma:lower-bound-2-1`, `lemma:lower-bound-2-2`, `lemma:oracle-stopping-time`) | `lemma_lower_bound_2_1`, `lemma_lower_bound_2_2{_binaryKL,}`, `lemma_oracle_stopping_time{_of_regret,}` |
| App. F `fact:hoeffding-relation`, `fact:wor-hoeffding-1`, `fact:wor-bernstein`, Lemmas 13.5–13.10 (`lemma:eb-cs-width-1..4`, `lemma:wor-lemma-2..3`) | `fact_hoeffding_relation`, `fact_wor_serfling`, `fact_wor_hoeffding_1{_sampleWithoutReplacement,}`, `fact_wor_bernstein_{upper,lower,two_sided,two_sided_half,ci,ci_half}`, `lemma_eb_cs_width_1..4`, `lemma_wor_lemma_2`, `lemma_wor_lemma_3` |

## Figures and Non-Vacuity Notes

- Both figures in the paper (`Figures/bernoulli-bounds.png`, `Figures/gaussian-bounds.png` in `fig:lower-bound`; `fig:comparison-of-CIs` references `Figures/Bernoulli_0_5_.tex` and `Figures/Bernoulli_0_95_.tex`) are numerical empirical/oracle comparison plots and do not supply mathematical definitions or proof steps.
- `Witnesses.lean` provides explicit non-degenerate witnesses (`witness_theorem1_bernoulliHalf`, `witness_prop1_univariate`, `witness_prop1_multivariate`, `witness_theorem2_bernoulliHalf`, `witness_prop2_and_theorem3_interiorTwoPoint`, `witness_wor_alternatingPop`, `witness_secondOrder_bernoulliQuarter`) demonstrating that all main theorems' hypotheses are jointly satisfied under positive variance.

## Formalization Notes

During formalization of `arXiv:2310.01547v2` (`newMain.tex`), several minor typographical and statement discrepancies in the preprint were identified. Each literal formula below is formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on concrete carriers satisfying all standing and local hypotheses, alongside proofs of the sharp repaired statements and all downstream theorems.

### Formally Refuted Literal Statements (with Repaired Proofs)

1. **Definition 2.3 (`def:mixture-method`, `newMain.tex:227–232`, `arXiv:2310.01547v2`) — literal `λ₁(m) = 0` initialization:**
   - **Literal statement:** Initializes `λ₁(m) = 0` for all `m ∈ [0, 1]` while claiming uniform regret `R_n(m) ≤ log(n) + 2` (and `≤ c log n` with `c ≈ 1.8` for `n ≥ 13`).
   - **Refutation:** Dropping the round-1 contribution at small `m` breaks the uniform regret bound against `log(1 + λ*(X₁ - m))`: proved under standard Lean axioms in `Papers.arxiv_2310_01547.not_uniform_regret_mixtureBetZeroInit` ([`MixtureStrategy.lean`](Papers/arxiv_2310_01547/MixtureStrategy.lean)).
   - **Repair:** Evaluating the uniform continuous mixture from round `t = 0` (`mixtureBet`, empty product `1` at `t = 0`) yields `R_n(m) ≤ log(n + 1)` (`bettingRegret_mixtureBet_le_log_succ`), `≤ log(n) + 2` for `n ≥ 1` (`bettingRegret_mixtureBet_le_log_add_two`), and `≤ (9/5) log n` for `n ≥ 13` (`bettingRegret_mixtureBet_le_const_mul_log`).

2. **`fact:limiting-computations` (`newMain.tex:687, 795, 797, 819, 1853, 1855, 1872`, `arXiv:2310.01547v2`) — `√(log(2/α))` vs `log(2/α)`:**
   - **Literal statement:** States `4 ∑_{t=1}^n ψ_E(λ_{t,n}) (X_t - μ̂_{t-1})² → √(log(2/α))` almost surely (and repeats `√(log(2/α))` in the Theorem 3.2 and WoR proof numerator limits).
   - **Refutation:** For `α ≠ 2 / e`, `√(log(2/α)) ≠ log(2/α)`; falsified on symmetric `Bernoulli(1/2)` at `α = 1/2` under standard Lean axioms for both untruncated `prplBet` and truncated `prplBetTrunc` (`Papers.arxiv_2310_01547.not_fact_limiting_computations_sqrt`, `Papers.arxiv_2310_01547.not_fact_limiting_computations_sqrt_trunc` in [`LimitingWidth.lean`](Papers/arxiv_2310_01547/LimitingWidth.lean)).
   - **Repair:** Since `4 ψ_E(λ) ≈ λ² / 2 = log(2/α) / (n V_{t-1})`, the true almost-sure limit is `log(2/α)`, proved in `four_mul_psiE_prplBet_weighted_sum_tendsto_ae` and `four_mul_psiE_prplBetTrunc_weighted_sum_tendsto_ae` (and `lemma_eb_cs_width_3`, `lemma_eb_cs_width_3_trunc` in the WoR setting). All downstream Theorem 3.2 and Proposition 6.4 (`prop:wor-limiting-width`) limits match the paper's stated `2 σ √(2 log(2/α))` and `2 σ √(2 log(2/α)) (ρ / (-log(1 - ρ)))`.

3. **Lemma 10.1 (`lemma:coarse-betting-CI`, `newMain.tex:1120, 1228`, `arXiv:2310.01547v2`) — `σ̂_n` factor in coarse outer CI:**
   - **Literal statement:** Claims that for large `n`, every `m ∈ C_n^{(bet)}` satisfies `|m - μ̂_n| ≤ σ̂_n √(2 log(3 n^c / α) / n)` (lines 1120, 1228).
   - **Refutation:** When observations are constant (`X_t ≡ 1`), `σ̂_n = 0`, which forces `C_n^{(bet)} ⊆ {1}`, whereas the mixture CI retains `m = 1 - 1 / (4 n)` for every `n ≥ 2` and `α ∈ (0, 1)`. Falsified for every `c : ℝ`, `α ∈ (0, 1)`, and large-`n` threshold `N : ℕ` (taking `n = max N 2`) under standard Lean axioms in `Papers.arxiv_2310_01547.not_lemma_coarse_betting_CI_sigma_factor` ([`NonasympCIUpper.lean`](Papers/arxiv_2310_01547/NonasympCIUpper.lean)).
   - **Repair:** Using the quadratic lower bound `log(1 + u) ≥ u - u²` on `|u| ≤ 1/2` gives the deterministic variance-free enclosure `|m - μ̂_n| ≤ 2 √(log(3 n² / α) / n)` (`lemma_coarse_betting_CI`), which together with Hoeffding's inequality preserves the event `E₁` radius `b_n = 2 √(2 log(3 n² / α) / n)` with probability `≥ 1 - α / 3` (`lemma_coarse_betting_CI_prob`).

4. **Proposition 6.7 (`prop:second-order-mpeb`, `newMain.tex:629, 2020`, `arXiv:2310.01547v2`) — `1 / σ²` factor in MP-EB asymptotic variance:**
   - **Literal statement:** Claims `T_n^{(MP-EB)} →_d N(0, 2 log(4/α) (μ₄ - σ⁴))`, omitting the `1 / σ²` factor from the delta-method derivative `d/dv (√v) = 1 / (2 √v)` at `v = σ²` in `newMain.tex:2016`.
   - **Refutation:** On i.i.d. `Bernoulli(1/4)` (`σ² = 3/16`, `μ₄ - σ⁴ ≠ 0`, `α = 1/2`), the limiting variance differs from `2 log(4/α) (μ₄ - σ⁴)` by `1 / σ² = 16 / 3 ≠ 1`. Falsified under standard Lean axioms in `Papers.arxiv_2310_01547.not_prop_second_order_mpeb_literal` ([`SecondOrderWidth.lean`](Papers/arxiv_2310_01547/SecondOrderWidth.lean)).
   - **Repair:** Proved with the exact limiting distribution `N(0, 2 log(4/α) (μ₄ - σ⁴) / σ²)` (`prop_second_order_mpeb` and zero-mean `prop_second_order_mpeb_zero_mean`).

### Additional Statement Clarifications Repaired in Formal Statements

* **Explicit positivity condition on `lowerBoundRate n α` in Propositions 4.3 and 5.4 (`prop_lower_bound_1`, `prop_lower_bound_2`):** Because the paper's rate `a(n, α) = log((1 - α)^(1 - α) α^(2α - 1)) / n` (`lowerBoundRate n α`) becomes nonpositive for `α` near `1/2`, `prop_lower_bound_1` and `prop_lower_bound_2` carry the explicit positivity condition `0 < lowerBoundRate n α` (proved to hold for all `α ∈ (0, 1/3]` in `lowerBoundRate_pos_of_mem_Ioc`). By contrast, the sharp binary-KL counterparts `prop_lower_bound_1_binaryKL` and `prop_lower_bound_2_binaryKL` (at rate `binaryKLDiv (1 - α) α / n`) hold for all `α ∈ (0, 1/2)`.
* **Factor `4` in Fan / PrPl-EB payoff and outer CI (`newMain.tex:188, 707, 843, 847, 854, 1797–1802`):** Remark 2.1 (`remark:prpieb-ci-as-betting`, `188`), Lemma 9.1 (`lemma:betting-CI-1`, `707`), and the WoR outer enclosure (`1797–1802`) write `ψ_E(λ)` where `eq:prpieb-width` (`142`) and `eq:fan-inequality-0` (`677`) have `4 ψ_E(λ)` (matching `ψ_E(λ) = (-log(1 - λ) - λ) / 4 ≈ λ² / 8`); additionally, `newMain.tex:1797–1805` applies Fan's inequality to `X_t - m_t` as if `|X_t - m_t| ≤ 1`, whereas `|X_t - m_t| ≤ M / (M - t) ≤ B := 1 / (1 - ρ')` for `t < n`. Formalized with `4 ψ_E(λ)` (and rescaled `B` in `worFanCI`), yielding the exact stated limiting widths.
* **PrPl-EB bet truncation and strict inequality at `σ = 1/2` (`newMain.tex:136, 153, 698, 704`):** Untruncated `λ_{t,n}` can exceed `1` at small `n` or `σ = 0`; formalized for both `prplBetTrunc` (`σ ≥ 0`) and `prplBet` (`σ > 0`). In `newMain.tex:153`, Bernstein CI is strictly narrower than Hoeffding CI (`gammaLt`) for `σ < 1/2` and equal (`gammaEq`) at `σ = 1/2` (`gammaLe` for `σ ≤ 1/2`).
* **Sign convention in empirical information projection (`newMain.tex:1099–1100`):** `eq:empirical-info-projection` writes `m - X_t` instead of `X_t - m`; formalized as `hatKLPlus`/`hatKLMinus` with `X_t - m` matching `newMain.tex:364, 1102, 1271, 1284`.
* **Theorem 4.6 constants (`newMain.tex:372, 377` vs `1196`) and Lemma 10.3 (`lemma:klinf-concentration`, `newMain.tex:1141, 1145, 1275, 1309`):** `eq:ci-random-upper-bound` (`372`) omits `/ n` inside the inverse projection argument (we formalize both the sharp `/ n` bound `prop_betting_ci_width_random_sharp` and literal `prop_betting_ci_width_random`), and `377` omits factor `2` and `2 / n²` given in `1196` (formalized matching `1196`). Lemma 10.3 (`lemma:klinf-concentration`) swaps `β` with `1 - β`, omits `(1 - δ)` in the cubic remainder, and drops `√` around `log(4/β)/(2n)`; formalized with `|u|³ / (3(1 - δ))` and probability `≥ 1 - β`.
* **Minor typographical clarifications across `newMain.tex`:**
  - `newMain.tex:299`: writes `log(1/α)` in `w_B` for `log(2/α)` (`119`).
  - `newMain.tex:456`: places `- μ` inside parentheses in Proposition 5.4 (`prop:lower-bound-2`); `1375, 1401, 1646, 1653` mix radius vs diameter factor `2`, and `1653` writes `klInf^-` for `klInfMulti`.
  - `newMain.tex:513, 515`: `513` omits the `m ≤ μ` branch condition for `KL_inf^-`; `515` writes `z_α` instead of `z_{α/2}` in the Gaussian oracle CI width (`gaussianOracleWidth` uses `z_{1 - α/2} - z_{α/2}`).
  - `newMain.tex:600` vs `593, 595, 1757, 1805`: writes `n = ⌊ρ M⌋` vs `n = ⌈ρ M⌉`; formalized for general schedules `n M / M → ρ` with both corollaries.
  - `newMain.tex:711, 873` (`2 c₁` vs `c₁`), `725, 896` (`μ` vs `μ̂_t` in `E_{t,3}`), `764` (`{N ≥ n}` for `{n ≥ N}`), `1330` (`[μ, ε']` for `[μ, μ + ε']` and `3 n^c / α`), `1444–1445` (`E_{H_1}[Ψ]` for `E_{H_1}[T]`), `1686–1693` (`∑_{i=1}^M x_i`, `α/2` vs `2α/3` / one-sided `α` in `fact:wor-bernstein`, and `n ≤ t ≤ M`), `1708` (`1/(M - i + 1)` vs `(i - 1)/(M - i + 1)` in `μ̃_t`), `1839–1841` (`N` vs `M`), and `2043–2054` (`log(/2α)` and missing `/ 3` in `H / b`).
