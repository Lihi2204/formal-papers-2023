# Risk-limiting Financial Audits via Weighted Sampling without Replacement (`arXiv:2305.06884v1`)

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing the compiled
LaTeX source of Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya
Ramdas, *"Risk-limiting Financial Audits via Weighted Sampling without Replacement"*
(`arXiv:2305.06884v1`, compiled via `arxiv.tex`). Each item pairs a compiling genuine-carrier
counterexample satisfying the paper's standing assumptions with the sharp amended statement proved
under standard Lean axioms inside `namespace Papers.arxiv_2305_06884`.

---

### 1. Betting-Fraction Nonnegativity Range (Section 2, Eq. (5), `tex/main_arxiv.tex`, line 234)

- **Compiled statement**: Following Eq. (5) (`tex/main_arxiv.tex`, line 234),
  the text specifies that $(\lambda_t(m))_{t \in [N]}$ takes values in $[0, 1 / u_t(m)]$, where
  $u_t(m)$ is the largest value in the support of $Z_t - \mu_t(m)$, and notes that this constraint
  ensures $W_t(m) \ge 0$ for every $t \in [N]$.
- **Note**: For $\lambda_t(m) \ge 0$, the wealth multiplier $1 + \lambda_t(m)(Z_t - \mu_t(m))$
  is minimized at the *lower* support endpoint of $Z_t - \mu_t(m)$ rather than the upper endpoint
  $u_t(m)$. Because $Z_t \ge 0$, the sharp lower bound on $Z_t - \mu_t(m)$ is $-\mu_t(m)$ (attained
  whenever an unaudited transaction with $f(i) = 0$ is sampled), which requires
  $\lambda_t(m) \le 1 / \mu_t(m)$ when $\mu_t(m) > 0$. Whenever $0 < u_t(m) < \mu_t(m)$ and
  $\mathbb{P}(Z_t = 0) > 0$, setting $\lambda_t(m) = 1 / u_t(m)$ produces strictly negative wealth
  with positive probability.
- **Counterexample**: `Papers.arxiv_2305_06884.counterexample_bet_le_inv_support_max`
  (`SequentialBettingCS.lean`) constructs a 2-transaction audit population (`M = ![1, 1]`,
  `f = ![0, 1]`, $m^* = 1/2$) with sampling weights $q_1 = (1/3, 2/3)$ on `WoRSpace 2`, where
  $u_1(m^*) = 1/4 > 0$ and $\lambda_1 = 1 / u_1(m^*) = 4$, yielding
  $\mathbb{P}(W_1(m^*) < 0) = 1/3 > 0$.
- **Formalized statement**: `Papers.arxiv_2305_06884.one_add_bet_mul_nonneg_of_le_inv_worRemMean`
  (`SequentialBettingCS.lean`) proves $1 + \lambda_t(m)(Z_t - \mu_t(m)) \ge 0$ under $0 \le \lambda_t(m)$
  and $\mu_t(m) \le 0 \lor \lambda_t(m) \le 1 / \mu_t(m)$, while `isTestMartingale_worWealth`,
  `prop_type_I`, and `bettingCS_isAuditConfidenceSeq` are proved generally for any predictable
  betting strategy with almost-surely nonnegative one-step multipliers (instantiated unconditionally
  by `safeApproxKellyBet`).

---

### 2. Multiplicative Growth Comparison for `prop-MS` (Corollary 1, Section 3, `tex/main_arxiv.tex`, lines 347–354)

- **Compiled statement**: Corollary 1 (`tex/main_arxiv.tex`,
  lines 347–354) assumes $S(i) / f(i) \in [1 - a, 1 + a]$ for all $i \in [N]$ with $a \in [0, 1)$,
  and concludes that under the `prop-MS` sampling strategy $q_t(i) \propto \pi(i) S(i)$,
  $$\mathbb{E}_{I_t \sim q_t}[B_t(\lambda_t, m)] \ge \mathbb{E}_{I_t \sim q_t^*}[B_t(\lambda_t, m)] \left(\frac{1}{1 + a}\right)^2.$$
- **Note**: By the exact variance decomposition
  $\mathbb{E}_{I_t \sim q_t}[B_t(\lambda_t, m)] = \mathbb{E}_{I_t \sim q_t^*}[B_t(\lambda_t, m)] - \lambda_t^2 \mathbb{V}_{I_t \sim q_t}[Z_t]$,
  the oracle expected quadratic growth $\mathbb{E}_{I_t \sim q_t^*}[B_t(\lambda_t, m)] = \lambda_t(\mu_t(m^*) - \mu_t(m)) - \lambda_t^2(\mu_t(m^*) - \mu_t(m))^2$
  vanishes as $m \to m^*$ (and equals $0$ at $m = m^*$), whereas $\mathbb{V}_{I_t \sim q_t}[Z_t]$ is
  independent of $m$ and strictly positive whenever $\lambda_t \ne 0$ and $\pi(i) f(i) / q_t(i)$ is
  non-constant on the remaining transactions. Thus, for $m = m^*$ and for $m \ne m^*$ sufficiently
  close to $m^*$ (even when $\mathbb{E}_{I_t \sim q_t^*}[B_t(\lambda_t, m)] > 0$), the left-hand side
  is strictly smaller than the right-hand side.
- **Counterexample**: `Papers.arxiv_2305_06884.counterexample_corollary_accurate_side_info`
  (`SamplingStrategies.lean`) instantiates the 2-transaction audit population `counterexampleAuditPop2`
  (`M = ![1, 1]`, `f = ![1/2, 1/2]`, $m^* = 1/2$) with $a = 1/2 \in [0, 1)$, accurate side
  information `side = ![1/4, 3/4]` satisfying $S(i)/f(i) \in [1 - a, 1 + a]$, $\lambda = 1/4 > 0$,
  and both $m = 19/40 \ne m^*$ (where the oracle expected quadratic bound is strictly positive) and
  $m = m^* = 1/2$, giving a counterexample to the unguarded multiplicative inequality at both points.
- **Amended statements**: `Papers.arxiv_2305_06884.corollary_accurate_side_info_repaired`
  (`SamplingStrategies.lean`) proves the sharp additive lower bound
  $$\mathbb{E}_{I_t \sim q_t}[B_t(\lambda_t, m)] \ge \mathbb{E}_{I_t \sim q_t^*}[B_t(\lambda_t, m)] - \lambda_t^2 \frac{2a}{1 - a} \mu_t(m^*)^2$$
  from the variance bound $\mathbb{V}_{I_t \sim q_t}[Z_t] \le \frac{2a}{1 - a} \mu_t(m^*)^2$
  (`propMS_secondMoment_le`), and `Papers.arxiv_2305_06884.corollary_accurate_side_info_mul_iff`
  characterizes the exact variance threshold under which the multiplicative $(1 / (1 + a))^2$ bound
  holds.

---

### 3. Threshold Parameterization in Ville's Inequality (Fact 1, Appendix A.2, `tex/appendix.tex`, lines 28–34)

- **Compiled statement**: Fact 1 (`tex/appendix.tex`, lines 28–34) states that
  for a nonnegative supermartingale $\{M_t : t \ge 0\}$ adapted to $\{\mathcal{F}_t : t \ge 0\}$ and
  any $\alpha > 0$,
  $$\mathbb{P}(\exists t \ge 0 : M_t \ge 1 / \alpha) \le \frac{\mathbb{E}[M_0]}{\alpha}.$$
- **Note**: The displayed right-hand side $\mathbb{E}[M_0] / \alpha$ corresponds to the
  threshold event $\{M_t \ge \alpha\}$; for the reciprocal threshold $\{M_t \ge 1 / \alpha\}$, the
  sharp bound is $\alpha \mathbb{E}[M_0]$. When $\alpha > 1$, $\mathbb{E}[M_0] / \alpha < \alpha \mathbb{E}[M_0]$
  and the printed inequality fails on constant positive supermartingales.
- **Counterexample**: `Papers.arxiv_2305_06884.counterexample_fact_ville` (`AuditSetup.lean`)
  evaluates the constant unit supermartingale $M_t \equiv 1$ at $\alpha = 2 > 0$, where
  $\mathbb{P}(\exists t \ge 0 : M_t \ge 1/2) = 1 > 1/2 = \mathbb{E}[M_0] / \alpha$.
- **Amended statements**: `Papers.arxiv_2305_06884.ville_inequality` proves
  $\mathbb{P}(\exists t : M_t \ge 1 / \alpha) \le \alpha \mathbb{E}[M_0]$,
  `Papers.arxiv_2305_06884.ville_inequality_div` proves
  $\mathbb{P}(\exists t : M_t \ge \alpha) \le \mathbb{E}[M_0] / \alpha$, and
  `Papers.arxiv_2305_06884.ville_inequality_of_integral_le_one` / `ville_inequality_Icc` prove
  $\mathbb{P}(\exists t : M_t \ge 1 / \alpha) \le \alpha$ when $\mathbb{E}[M_0] \le 1$ (matching all
  downstream CS proofs in the paper).

---

### 4. Confirmation Probability in Testing-Based RLFA (Appendix C, `tex/appendix.tex`, lines 84–86)

- **Compiled statement**: In Appendix C (`tex/appendix.tex`, lines 84–86), the testing-based RLFA
  procedure defines $\tau(\varepsilon, \delta) \coloneqq \min(\{t \in [N] : \mathcal{C}_t \subseteq (\varepsilon, 1]\} \cup \{N\})$
  and rejects the null assertion $m^* \le \varepsilon$ if $\mathcal{C}_{\tau(\varepsilon, \delta)} \subseteq (\varepsilon, 1]$,
  claiming that for any $(1 - \delta)$-CS satisfying $|\mathcal{C}_t| \to 0$ as $t \to N$, the
  procedure confirms a true assertion $m^* \le \varepsilon$ with probability $1$.
- **Note**: When $\delta > 0$, a valid $(1 - \delta)$-confidence sequence may miscover $m^*$
  with probability up to $\delta$ at intermediate steps $t < N$, allowing $\mathcal{C}_t \subseteq (\varepsilon, 1]$
  even when $m^* \le \varepsilon$ and $|\mathcal{C}_N| = 0$ everywhere. Thus false rejection under
  $m^* \le \varepsilon$ has probability at most $\delta$ (confirmation probability at least $1 - \delta$),
  and probability-1 confirmation requires zero miscoverage ($\delta = 0$, e.g. the deterministic
  logical CS).
- **Counterexample**: `Papers.arxiv_2305_06884.counterexample_testingRLFA_prob_one`
  (`MinibatchAndAltRLFA.lean`) constructs an `N = 2` audit population (`M = ![1, 1]`, `f = ![0, 1]`,
  $m^* = 1/2$) on `WoRSpace 2` with $\varepsilon = 1/2$ and $\delta = 1/3$, where `combinedCS` is a
  valid $(1 - \delta)$-CS with zero width at $t = 2$ on all outcomes, yet `testingRejects` occurs
  with probability $1/3 > 0$ (confirming with probability $2/3 = 1 - \delta$).
- **Amended statements**: `Papers.arxiv_2305_06884.testingConfirm_prob_ge_one_sub_delta`
  (`MinibatchAndAltRLFA.lean`) proves confirmation with probability at least $1 - \delta$ whenever
  $m^* \le \varepsilon$ for any $(1 - \delta)$-CS, and
  `Papers.arxiv_2305_06884.testingConfirm_prob_one_of_zero_miscoverage` recovers probability-1
  confirmation when $\delta = 0$.

---

### 5. Scale Factor $1 / c^2$ in Fan's Exponential Inequality (Lemma 1, Appendix D.2, `tex/appendix.tex`, lines 146–162)

- **Compiled statement**: Lemma 1 (`tex/appendix.tex`, line 150) states that for
  $c > 0$, $\xi \ge -c$, and $\lambda \in [0, 1 / c)$,
  $$1 + \lambda \xi \ge \exp\bigl(\lambda \xi + \xi^2 (\log(1 - c \lambda) + c \lambda)\bigr).$$
- **Note**: The displayed inequality omits the $1 / c^2$ factor dividing $\log(1 - c \lambda) + c \lambda$
  that appears both in the definition $\psi_E^c(\lambda) = (-\log(1 - c \lambda) - c \lambda) / c^2$
  (`tex/appendix.tex`, line 129) and in the final step of the paper's own proof
  $(\log(1 + \lambda \xi) - \lambda \xi) / \xi^2 \ge (\log(1 - c \lambda) + c \lambda) / c^2$
  (`tex/appendix.tex`, line 160). Because $\log(1 - c \lambda) + c \lambda < 0$ for $\lambda \in (0, 1/c)$,
  omitting $1 / c^2$ weakens the negative penalty when $0 < c < 1$ and makes the inequality false at
  $\xi = -c$.
- **Counterexample**: `Papers.arxiv_2305_06884.counterexample_lemma_Fan_unnormalized`
  (`AnalyticFoundations.lean`) exhibits $c = 1/2 > 0$, $\lambda = 1 \in [0, 1/c)$, and
  $\xi = -1/2 \ge -c$, where $1 + \lambda \xi = 1/2 < \exp(-1/4 - \frac{1}{4}\log 2) = \exp(\lambda \xi + \xi^2(\log(1 - c\lambda) + c\lambda))$.
- **Amended statements**: `Papers.arxiv_2305_06884.lemma_Fan` and `lemma_Fan_log_form`
  (`AnalyticFoundations.lean`) prove the $c$-normalized inequality
  $\exp(\lambda \xi - \xi^2 \psi_E^c(\lambda)) \le 1 + \lambda \xi$ for all $c > 0$, $\lambda \in [0, 1/c)$,
  and $\xi \ge -c$ (used in `prop_EBNSM`), while `lemma_Fan_unnormalized_of_one_le` proves that the
  unnormalized display holds whenever $c \ge 1$.

## Source & Attribution

- **Title**: *Risk-limiting Financial Audits via Weighted Sampling without Replacement*
- **Author(s)**: Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, Aaditya Ramdas
- **Copyright**: Copyright © 2023 Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06884 (`arXiv:2305.06884v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, constructions, propositions, lemmas,
theorems, corollaries, and proofs of `arXiv:2305.06884v1` inside `namespace Papers.arxiv_2305_06884`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero unproved conjecture hypotheses. In particular, the time-uniform martingale
boundary-crossing inequality of Howard, Ramdas, McAuliffe, and Sekhon (2021, Eq. (11)), cited in
Appendix B.2, is proved from first principles under standard Lean axioms via dyadic-epoch
martingale stitching in `MartingaleStitching.lean`.

The empirical simulation plots and housing-dataset experiments in Section 5, Appendix F, and
Appendix G state no mathematical claims and are outside the formalization scope. Five mathematical
statement discrepancies identified in `arXiv:2305.06884v1` are documented in `## Formalization Notes`,
each paired with a compiling genuine-carrier counterexample and a sharp amended theorem.

## Module Map

| Module | Paper sections | Main mathematical content |
|:--- |:--- |:--- |
| `AuditSetup.lean` | Sec. 1, Sec. 2.1, App. A.2 | `AuditPopulation`, weights $\pi(i)$, true misstated fraction $m^*$, `setWidth`, stopping-time CS equivalence (Eq. (1)), `auditStoppingTime` (Eq. (2)), `IsRLFA`, Ville's maximal inequality (Fact 1), Kelly growth surrogate & `ApproxKelly` optimization |
| `AnalyticFoundations.lean` | Sec. 4, App. D.1, App. D.2 | Hoeffding CGF `psiH` & finite-support MGF bound; empirical-Bernstein CGF `psiE`, monotonicity of `fanHelperH`, Fan's inequality (Lemma 1), one-step EB MGF bound; classical control-variate variance minimization, denominator minimizers, and OLS $\rho^2 = 1 - \mathrm{MSE}/S_y$ (Remark 5) |
| `SamplingStrategies.lean` | Sec. 3, App. B.1 | Remaining-set distributions `IsRemainingDist`, importance-weighted observations `stepObs`, variance decomposition & zero-variance oracle strategy `oracleDist` (Proposition 2), `propMDist` minimax support range, `propMSDist` with accurate side information (Corollary 1) |
| `SequentialWoR.lean` | Sec. 1, Sec. 2 | Sequential sampling without replacement `IsSequentialWoRSampling` (Definition 1), `remainingIndices`, almost-sure distinctness, conditional expectations, unbiasedness of $Z_t$ (`worObs`) and $\widehat{m}_t$ (`worStepEst`) |
| `WoRSpaceModel.lean` | Sec. 2, Sec. 3 | Canonical finite probability space `WoRSpace N` of injective orderings, adaptive sampling law `worSpaceMeasure` instantiating `IsSequentialWoRSampling`, and concrete `prop-M` measure `benchmarkPropMMeasure` |
| `SequentialBettingCS.lean` | Sec. 2, Sec. 2.1, Sec. 2.2 | Wealth process `worWealth` (Eq. (5)), test-martingale property, Type-I error bound `prop_type_I` (Proposition 1), `bettingCS` & RLFA guarantee (Theorem 1), sequential `safeApproxKellyBet` (`ApproxKelly`), deterministic `logicalCS` & running-intersection `combinedCS` (Eq. (13)) |
| `MartingaleStitching.lean` | App. B.2 | Dyadic-epoch stitching proof of Howard et al. (2021), Eq. (11) (`howardBound`, `martingale_howard_eq11_abs`) for martingales with bounded predictable increments |
| `HoeffdingCS.lean` | App. D.1, App. E | Cumulative WoR estimators `worMeanEst` & `worWeightedMeanEst`, `hoeffdingNSM` (Proposition 4), closed-form `hoeffdingCS` (Appendix D.1), and exact uniform unweighted recovery of Waudby-Smith & Ramdas (2020) (`wsr_hoeffdingCS_eq`) |
| `ControlVariateCS.lean` | Sec. 4, App. B.2 | Control-variate process `worControlVariate` ($U_t$), `worCVWealth`, `controlVariateCS` & RLFA theorem (Theorem 2), predictable `worPredictableOptBeta`, and time-uniform concentration of $\sum_{t=1}^n \beta_t U_t$ (Proposition 3) |
| `EmpiricalBernsteinCS.lean` | App. D.2 | Population mirroring `AuditPopulation.mirror`, empirical-Bernstein NSMs `ebNSM` & `mirroredEbNSM` (Proposition 5), and closed-form `empiricalBernsteinCS` |
| `MinibatchAndAltRLFA.lean` | App. A.3, App. C | Minibatch WoR sampling `IsMinibatchWoRSampling` & averaged betting CS `minibatchCS` (Appendix A.3), testing-based RLFA stopping/power/confirmation (Appendix C), and shifted remaining-fraction CS `shiftedRemainingCS` |

## Selected Headline Declarations

All declarations reside in `namespace Papers.arxiv_2305_06884`:

- **Section 1**: `AuditPopulation`, `IsAuditConfidenceSeq`, `forall_stoppingTime_prob_notMem_le_iff_exists_notMem_le`, `iSup_stoppingTime_prob_notMem_eq_exists_notMem`, `auditStoppingTime`, `IsRLFA`, `isRLFA_stopped_of_isAuditConfidenceSeq`
- **Section 2**: `IsSequentialWoRSampling`, `worWealth`, `isTestMartingale_worWealth`, `prop_type_I`, `bettingCS_isAuditConfidenceSeq`, `bettingCS_isRLFA`, `safeApproxKellyBet`, `isTestMartingale_safeApproxKelly`, `logicalCS_isAuditConfidenceSeq`, `combinedCS_isAuditConfidenceSeq`, `combinedCS_isRLFA_of_empty_horizon`
- **Section 3**: `stepExpectedQuadBound_eq_sub_var`, `oracleDist`, `prop_oracle_strategy`, `propMDist`, `minimax_support_propMDist`, `propMSDist`, `corollary_accurate_side_info_repaired`, `corollary_accurate_side_info_mul_iff`
- **Section 4**: `worControlVariate`, `condExp_worControlVariate_eq_zero`, `controlVariateCS`, `thm_SideCSthm_isAuditConfidenceSeq`, `thm_SideCSthm_isRLFA`, `martingale_howard_eq11_abs`, `prop_control_variates_1`, `prop_control_variates_1_sqrt_log_log`, `cvDenomSum_worOptBeta_le`, `olsCorrelationSq_eq_one_sub_mse_div`
- **Appendices A–E**: `ville_inequality`, `ville_inequality_div`, `isTestMartingale_minibatchWealth`, `minibatchCS_isAuditConfidenceSeq`, `testingRejects_power_of_lt_width`, `testingConfirm_prob_ge_one_sub_delta`, `shiftedRemainingCS_coverage_prob_le`, `prop_hoeffding_nsm`, `hoeffdingCS_isAuditConfidenceSeq`, `wsr_hoeffdingCS_eq`, `lemma_Fan`, `prop_EBNSM`, `empiricalBernsteinCS_isAuditConfidenceSeq`
