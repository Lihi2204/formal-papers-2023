# Formalization of `arXiv:2307.06552v1` (LAGO Trials)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical theory in Ante Bing, Donna Spiegelman, Daniel
Nevo, and Judith J. Lok, *Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing
Trial Failure Through Ongoing Learning* (`arXiv:2307.06552v1`).

All definitions, lemmas, propositions, theorems, and corollaries are formalized inside
`namespace Papers.arxiv_2307_06552`, verified with zero `sorry` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two mathematical issues in Section 6 of `arXiv:2307.06552v1` are documented below with
machine-checked counterexamples and adjusted formulations:

1. **Optimal-intervention confidence set at slack optima** (`main.tex`, lines 375–379):
   $CS(\boldsymbol{x}^{\mathrm{opt}}) = \{\boldsymbol{x} : \theta \in CI_{\mu}(\boldsymbol{x})\}$
   achieves asymptotic coverage $1 - \alpha$ when the constraint binds
   ($\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) = \theta$),
   but has asymptotic coverage $0$ when the lower boundary $L$ strictly exceeds $\theta$
   (`tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`). Replacing $\theta \in
   CI_{\mu}(\boldsymbol{x})$ by $\exists \mu \in CI_{\mu}(\boldsymbol{x}), \theta \le \mu$
   (`lagoOptUpperConfidenceSet`) gives unconditional asymptotic coverage $\ge 1 - \alpha/2$.
2. **Simultaneous confidence band formula typo** (`main.tex`, line 386):
   Applying $g^{-1}$ to the pointwise interval $CI_{g(\mu)}$ rather than the Scheffé band
   $CB_{g(\mu)}$ from eq. (8) strictly under-covers simultaneously on any nondegenerate
   box (`simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`). Using $CB_{\mu} = g^{-1}(CB_{g(\mu)})$
   (`lagoMeanBand`) achieves simultaneous asymptotic coverage $\ge 1 - \alpha$.

### 1. Optimal-Intervention Confidence Set Coverage at Slack Lower-Boundary Optima

- **Source location**: `main.tex`, Section 6, lines 375–379 (`arXiv:2307.06552v1`).
- **Source statement**: The paper defines
  $$CS(\boldsymbol{x}^{\mathrm{opt}}) = \{\boldsymbol{x} : \theta \in CI_{\mu}(\boldsymbol{x})\}$$
  and claims that, by Theorem 2, $CS(\boldsymbol{x}^{\mathrm{opt}})$ contains
  $\boldsymbol{x}^{\mathrm{opt}}$ with asymptotic probability at least $0.95$ (in general,
  $1 - \alpha$).
- **Issue**: Because $CI_{\mu}(\boldsymbol{x})$ is a two-sided confidence interval shrinking around
  the true mean $\mu(\boldsymbol{x}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*)$, the inclusion
  $\theta \in CI_{\mu}(\boldsymbol{x}^{\mathrm{opt}})$ has asymptotic probability $1 - \alpha$
  when the target-outcome constraint binds
  ($\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) = \theta$).
  However, under the optimization problem in eq. (2) (`main.tex`, lines 135–139), if the
  minimum-dosage package $L$ already strictly exceeds the target outcome, i.e.,
  $\mu(L, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) > \theta$, and the cost function is
  strictly increasing (for example, any linear cost with positive unit costs $c_r > 0$), then the
  unique optimal intervention is $\boldsymbol{x}^{\mathrm{opt}} = L$ with strict slack
  $\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) > \theta$. In
  that case, as $n \to \infty$, $CI_{\mu}(\boldsymbol{x}^{\mathrm{opt}})$ shrinks to
  $\{\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*)\}$ and
  excludes $\theta$, so $\mathbb{P}(\boldsymbol{x}^{\mathrm{opt}} \in CS(\boldsymbol{x}^{\mathrm{opt}})) \to 0 < 1 - \alpha$.
- **Machine-checked counterexample**:
  - `Papers.arxiv_2307_06552.isOptimalIntervention_lower_of_gt` (`ConfidenceRegions.lean`) proves
    that whenever $\mu(L, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) > \theta$ and the linear
    cost has $c_r > 0$, $L$ is the unique optimal intervention.
  - `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`
    (`ConfidenceRegions.lean`) proves that under Theorem 2's asymptotic normality and consistent
    variance estimation, any slack optimum with
    $\theta < \mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*)$
    satisfies $\mathbb{P}(\boldsymbol{x}^{\mathrm{opt}} \in CS(\boldsymbol{x}^{\mathrm{opt}})) \to 0$.
- **Adjusted formulations formalized**:
  1. **Binding-constraint condition**:
     `Papers.arxiv_2307_06552.tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq`
     (with corollaries `tendsto_measureReal_mem_lagoOptConfidenceSet_linearCost`,
     `tendsto_measureReal_mem_lagoOptConfidenceSet_cubicCost2D`, and end-to-end
     `lago_optConfidenceSet_asymptoticCoverage_of_binding`) proves exact asymptotic coverage
     $1 - \alpha$ whenever the constraint binds
     ($\mu(\boldsymbol{x}^{\mathrm{opt}}, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) = \theta$,
     guaranteed when $\mu(L, \tilde{\boldsymbol{z}}; \boldsymbol{\beta}^*) \le \theta$ for
     strictly increasing cost).
  2. **Unconditional one-sided confidence set**:
     `Papers.arxiv_2307_06552.lagoOptUpperConfidenceSet`, defined as
     $\{\boldsymbol{x} \in [L, U] : \exists \mu \in CI_{\mu}(\boldsymbol{x}), \theta \le \mu\}$,
     contains `lagoOptConfidenceSet` and achieves unconditional asymptotic coverage at least
     $1 - \alpha / 2 \ge 1 - \alpha$ for every feasible intervention (binding or slack), proved in
     `Papers.arxiv_2307_06552.le_liminf_measureReal_mem_lagoOptUpperConfidenceSet` and
     `Papers.arxiv_2307_06552.lago_optUpperConfidenceSet_asymptoticCoverage`.

### 2. Typo in Simultaneous Mean Confidence Band Formula (`CI_{g(\mu)}` vs. `CB_{g(\mu)}`)

- **Source location**: `main.tex`, Section 6, line 386 (`arXiv:2307.06552v1`).
- **Source statement**: Immediately after defining the Scheffé simultaneous linear-predictor band
  $CB_{g(\mu)}$ using $\sqrt{\chi^2_{0.95, p+q+1}}$ in eq. (8) (lines 382–385), line 386
  writes $CB_{\mu} = g^{-1}(CI_{g(\mu)})$ (using the pointwise univariate confidence interval
  $CI_{g(\mu)}$ with critical value $z_{1 - \alpha/2}$ instead of $CB_{g(\mu)}$) and states that
  this guarantees asymptotic simultaneous $95\%$ coverage over all intervention package
  compositions.
- **Issue**: Transforming the pointwise interval $CI_{g(\mu)}$ rather than the Scheffé band
  $CB_{g(\mu)}$ fails to provide simultaneous $1 - \alpha$ coverage whenever there is at least one
  nondegenerate intervention component ($p \ge 1$ and $L_r < U_r$ for all $r$). Because the
  standardized linear-predictor error varies across multiple non-collinear design vectors
  $(1, \boldsymbol{x}^T, \tilde{\boldsymbol{z}}^T)^T$, the simultaneous event has strictly smaller
  probability than the marginal $1 - \alpha$ coverage at a single $\boldsymbol{x}$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2307_06552.simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha`
  (`ConfidenceBands.lean`) proves that for every $p \ge 1$, every nondegenerate box
  ($\forall r, L_r < U_r$), every strictly monotone inverse link $h$, and every positive-definite
  covariance $\Sigma$, an estimator with exact limiting law
  $\sqrt{n}(\hat{\boldsymbol{\beta}} - \boldsymbol{\beta}^*) \sim \mathcal{N}(0, \Sigma)$ has
  simultaneous coverage strictly below $1 - \alpha$ when using `lagoMeanCI` ($g^{-1}(CI_{g(\mu)})$).
- **Adjusted formulation formalized**:
  `Papers.arxiv_2307_06552.lagoMeanBand` defines $CB_{\mu} = g^{-1}(CB_{g(\mu)})$ using the
  Scheffé band `lagoLinearPredBand` from eq. (8). Theorems
  `Papers.arxiv_2307_06552.le_liminf_measureReal_forall_mem_lagoMeanBand`,
  `Papers.arxiv_2307_06552.le_liminf_measureReal_forall_boxSet_mem_lagoMeanBand`, and
  `Papers.arxiv_2307_06552.lago_meanBand_asymptoticSimultaneousCoverage` prove that
  $CB_{\mu} = g^{-1}(CB_{g(\mu)})$ achieves asymptotic simultaneous coverage at least $1 - \alpha$
  across all $(\boldsymbol{x}, \tilde{\boldsymbol{z}})$.

## Source & Attribution

- **Title**: *Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial Failure Through Ongoing Learning*
- **Author(s)**: Ante Bing, Donna Spiegelman, Daniel Nevo, Judith J. Lok
- **Copyright**: Copyright © 2023 Ante Bing, Donna Spiegelman, Daniel Nevo, Judith J. Lok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06552 (`arXiv:2307.06552v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

This formalization covers **100% of the mathematical definitions, assumptions, lemmas, theorems,
remarks, and inferential results** in `main.tex`
(`arXiv:2307.06552v1`):

- **Section 2 (Setting, notation, assumptions, Remarks 1–2)** and **Section 3 (Estimating
  $\boldsymbol{\beta}$ and optimal intervention package)**: GLM specification with general
  $C^2$ inverse link $h = g^{-1}$ (including log link $h = \exp$ and logit link), box-constrained
  cost minimization (linear and 2D cubic cost functions), closed-form greedy 2D linear solver,
  uniqueness, continuity, plug-in consistency, and independence-working-correlation GEE.
- **Section 4 (Asymptotic Properties of $\hat{\boldsymbol{\beta}}$)**, **Appendix B (General link
  proofs)**, **Appendix C (Log-link proofs)**, and **Appendix D ($K > 2$ stages)** (with
  **Appendix A** providing the appendix overview):
  - **Lemma B.1** & **Lemma D.1**:
    uniform max-norm convergence of center actual interventions.
  - **Theorem 1**: two-stage consistency
    $\hat{\boldsymbol{\beta}} \xrightarrow{P} \boldsymbol{\beta}^*$ for general $C^2$ inverse
    links and the log-link specialization (Appendix C.1).
  - **Theorem 2**: two-stage asymptotic normality
    $\sqrt{n}(\hat{\boldsymbol{\beta}} - \boldsymbol{\beta}^*) \xrightarrow{D} \mathcal{N}(0,
    J(\boldsymbol{\beta}^*)^{-1} V(\boldsymbol{\beta}^*) J(\boldsymbol{\beta}^*)^{-1})$ for
    general $C^2$ inverse links and the log-link specialization (Appendix C.2), together with
    entrywise consistency of the empirical bread $\hat{J}(\hat{\boldsymbol{\beta}})$, meat
    $\hat{V}(\hat{\boldsymbol{\beta}})$, and sandwich covariance estimator.
  - **Theorem 3**: full $K$-stage extension of both consistency and
    asymptotic normality by backward induction on counterfactual error replacement.
- **Section 5 (Hypothesis testing)**: Wald $\chi^2_p$ test for $H_0 : \boldsymbol{\beta}_1^* = 0$
  with asymptotic Type I error $\alpha$, and c-LAGO null consequences ($\mu_0 = \mu_1$,
  covariate-adjusted $\gamma = 0$, cross-stage outcome independence, and two-sample Z-test
  asymptotic level $\alpha$).
- **Section 6 (Confidence sets and confidence bands)**: Pointwise linear-predictor and mean
  confidence intervals, optimal-intervention confidence set under binding constraints, simultaneous
  Scheffé confidence bands using $\chi^2_{p+q+1}$ quantiles, and two formalization notes with
  machine-checked counterexamples and adjusted formulations (see [Formalization Notes](#formalization-notes)).
- **End-to-end wiring & joint non-vacuity**: Complete Assumptions 1–5 corollaries for the Wald
  test, pointwise mean CIs, optimal-intervention confidence sets, and simultaneous Scheffé bands,
  plus a concrete non-degenerate adaptive two-stage LAGO trial witness
  (`exists_nondegenerate_adaptive_lago_trial`).

**Non-theorem empirical sections**: Section 7 (`Simulations`), Section 8 (`Illustrative example:
The BetterBirth Study`), Section 9 (`Discussion`), and Appendix E (`Additional simulation
results`) report Monte Carlo simulation tables and an observational/clinical data analysis with no
additional mathematical theorems and are outside the scope of formal proof.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Setting.lean` | Sec. 2 (Assump. 1) | `ParamIdx`, `designVec`, `glmMean`, `glmScoreFactor`, `outerProd`, `glmObsScore`, `logisticInvLink` |
| `OptimalIntervention.lean` | Sec. 2 (eq. (2), Rems. 1–2), Sec. 3 | `boxSet`, `feasibleSet`, `IsOptimalIntervention`, `linearCost`, `cubicCost2D`, `greedyLinearOpt2D` |
| `EstimatingEquations.lean` | Secs. 3–4, Apps. B–D | `lagoEstEq`, `lagoLimitEq`, `lagoInfoJ`, `lagoMeatV`, `lagoEstJ`, `lagoEstV`, `lagoSandwichCov`, `lagoEstSandwichCov` |
| `Independence.lean` | Sec. 2 (Assumps. 2, 5), Apps. B, D | `CondIndep`, `condIndep_errors_of_condIndep_outcomes`, `iIndepFun_stages_of_condIndep`, `iIndepFun_all_errors`, error-replacement invariance |
| `UniformLLN.lean` | Apps. B, D | CMT in probability, max-norm convergence, compact Lipschitz ULLN, $K$-stage estimating-equation ULLN |
| `Consistency.lean` | Sec. 4 (Thm. 1), Apps. B–D (Lems. B.1, D.1, Thm. 3) | `sup_glm_condition`, `sup_glm_condition_multi`, `lago_consistency_general`, `lago_consistency_fullRank2`, `lago_consistency_logLink`, `lago_consistency_general_multi` |
| `ScoreJacobian.lean` | Sec. 4, App. B.2 | `lagoEstDeriv`, `hasFDerivAt_lagoEstEq`, `exists_rowwise_mvt_lagoEstEq`, `tendsto_measureReal_sSup_lagoEstDeriv_ge` |
| `ScoreCentralLimit.lean` | Sec. 4, Apps. B.2, D | `tendsto_measureReal_scoreDrift_ge`, `tendstoInDistribution_sqrt_smul_lagoEstEq_star` |
| `AsymptoticNormality.lean` | Sec. 4 (Thm. 2), Apps. B.2, C.2, D (Thm. 3) | `tendsto_measureReal_bahadur_lago_multi`, `lago_asymptoticNormality_general_multi`, `lago_asymptoticNormality_general`, `lago_asymptoticNormality`, `lago_asymptoticNormality_logLink` |
| `VarianceConsistency.lean` | Sec. 4, App. B.2 (eqs. for $\hat{J}, \hat{V}$) | `tendsto_measureReal_lagoEstJ_entry`, `tendsto_measureReal_lagoEstV_entry`, `tendsto_measureReal_lagoEstSandwichCov_entry`, `tendsto_measureReal_lagoEstSandwichCov2_entry` |
| `HypothesisTesting.lean` | Sec. 5 | `treatmentSubmatrix`, `lagoWaldStat`, `tendsto_measureReal_lagoWaldStat_gt_quantile`, `iIndepFun_outcomes_of_treatmentCoeff_eq_zero`, `cLagoTwoSampleZ`, `tendsto_measureReal_abs_cLagoTwoSampleZ_gt_quantile` |
| `ConfidenceRegions.lean` | Sec. 6 | `lagoMeanVarEst`, `lagoLinearPredCI`, `lagoMeanCI`, `lagoOptConfidenceSet`, `tendsto_measureReal_mem_lagoOptConfidenceSet_eq_zero_of_slack`, `lagoOptUpperConfidenceSet`, `le_liminf_measureReal_mem_lagoOptUpperConfidenceSet` |
| `ConfidenceBands.lean` | Sec. 6 (eq. (8)) | `lagoLinearPredBand`, `lagoMeanBand`, `abs_inner_le_sqrt_mul_mahalanobisForm`, `le_liminf_measureReal_forall_mem_lagoMeanBand`, `simultaneous_coverage_lagoMeanCI_lt_one_sub_alpha` |
| `TrialInference.lean` | Secs. 2–6 (end-to-end & non-vacuity) | `lago_waldTest_asymptoticLevel`, `lago_meanCI_asymptoticCoverage`, `lago_optConfidenceSet_asymptoticCoverage_of_binding`, `lago_optUpperConfidenceSet_asymptoticCoverage`, `lago_meanBand_asymptoticSimultaneousCoverage`, `exists_nondegenerate_adaptive_lago_trial` |

## Building

```bash
lake build
```
