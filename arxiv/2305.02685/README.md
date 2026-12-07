# Testing for No Effect in Regression Problems: A Permutation Approach (`arXiv:2305.02685v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Michał G. Ciszewski, Jakob Söhl, Ton Leenen, Bart van Trigt, and Geurt Jongbloed,
*"Testing for no effect in regression problems: a permutation approach"* (`arXiv:2305.02685v3`,
`main.tex`). All discrepancy analyses below are backed by
compiling Lean 4 counterexamples and amended theorems proved under standard Lean axioms.

### 1. Conditioning $\sigma$-Algebra and Joint Index Dependence in Propositions 1 and 2 (`Section 2.2`, `main.tex`, lines 284–331)

#### Compiled Statements

- **Proposition 1 (`main.tex`, lines 284–291)**:
  > Let $(X_1,Y_1),...,(X_n,Y_n)$ be an i.i.d. sample of $(X,Y)$. If $Y$ is independent of $(f(X))_{f\in\mathcal{F}}$, then for all $i=1,\dots,n$ the conditional distribution of $\big((f(X_i),Y_{\tau(i)})\big)_{f\in\mathcal{F}}$ given the empirical measure $P_n^X$ of $X_1,...,X_n$ and the empirical measure $P_n^Y$ of $Y_1,...,Y_n$ is the same for all permutations $\tau$ of set $\{1,...,n\}$.

- **Proposition 2 (`main.tex`, lines 317–321)**:
  > Let $(X_1,Y_1),...,(X_n,Y_n)$ be an i.i.d. sample of $(X,Y)$. Assume that $Y$ is independent of $(f(X))_{f\in\mathcal{F}}$. Fix a permutation $\tau$ of $\{1,...,n\}$ and a loss function $L$ defining an empirical risk estimator as in Eq. (4). Then, conditionally on the empirical measure $P_n^X$ of $X_1,...,X_n$ and the empirical measure $P_n^Y$ of $Y_1,...,Y_n$, the distribution of $R^2$ calculated based on data $\{(X_i,Y_{\tau(i)})\}$ using the aforementioned empirical risk estimator does not depend on $\tau$.

#### Note

Two issues prevent Propositions 1 and 2 from holding as literally stated:

1. **Conditioning on $(P_n^X, P_n^Y)$ leaks information outside $\sigma((f(X))_{f \in \mathcal{F}})$**:
   Under $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, the response $Y$ is guaranteed to be independent of $(f(X))_{f \in \mathcal{F}}$, **not** independent of $X$ itself when $\sigma((f(X))_{f \in \mathcal{F}})$ is strictly coarser than $\sigma(X)$. Because $P_n^X$ depends on the full predictors $(X_1, \dots, X_n)$ rather than only on the $\mathcal{F}$-evaluation profiles $\big((f(X_i))_{f \in \mathcal{F}}\big)_{i=1}^n$, conditioning on $(P_n^X, P_n^Y)$ can reveal the correspondence between $f(X_i)$ and $Y_i$.
2. **Marginal vs. joint invariance across $i = 1, \dots, n$**:
   Proposition 1 is stated for each fixed index $i \in \{1, \dots, n\}$ marginally, whereas Proposition 2 depends on the joint distribution across all $i = 1, \dots, n$ simultaneously via the sums $\sum_{i=1}^n (Y_{\tau(i)} - f(X_i))^2$ and $\sum_{i=1}^n L(f(X_i), Y_{\tau(i)})$.

#### Compiling Counterexample (`Papers/arxiv_2305_02685/PermutationCounterexample.lean`)

Let $n = 2$, $\mathcal{X} = \{0, 1\}^2$, and let $(U, W) \sim \mathrm{Unif}(\{0, 1\}^2)$ with $X = (U, U \oplus W)$ and $Y = U \in \{0, 1\}$ (`counterexampleTrial`, `counterexampleTrialLaw`). Take the singleton function class $\mathcal{F} = \{f_0\}$ where $f_0(x_1, x_2) = x_2$ (`counterexamplePredictor`, `counterexampleClass`).

- Under the single-trial law $\nu$, $f_0(X) = U \oplus W$ is independent of $Y = U$, so $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ holds (`counterexample_regressionNullHypothesis`), and $((X_0, Y_0), (X_1, Y_1))$ is i.i.d. (`counterexample_isIIDSample`).
- The conditioning atom $(P_2^X, P_2^Y) = \big(\frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)},\, \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1\big)$ occurs with strictly positive probability $1/8 > 0$ (`counterexample_conditioningAtom_measure_eq`), consisting of the two sample outcomes $\omega_1 = ((0,0), (1,0))$ and $\omega_2 = ((1,0), (0,0))$.
- On this atom, $X_i = (0,0) \implies Y_i = 0$ and $X_i = (1,1) \implies Y_i = 1$. Hence for $\tau = \mathrm{id}$, $(f_0(X_0), Y_0) \in \{(0,0), (1,1)\}$ almost surely, whereas for $\tau = \mathrm{swap}(0, 1)$, $(f_0(X_0), Y_{\tau(0)}) \in \{(0,1), (1,0)\}$ almost surely (`not_literal_prop1_condDistrib_pair`, `not_literal_prop1_condDistrib_family`).
- For the empirical risk minimizer $\hat{f} = f_0 \in \mathcal{F}$ (`counterexamplePredictor_isEmpiricalRiskMinimizer`), on the same positive-probability atom, $R^2 = 1$ when $\tau = \mathrm{id}$ whereas $R^2 = -3$ when $\tau = \mathrm{swap}(0, 1)$ (`not_literal_prop2_condDistrib_rSquared`).

#### Amended Statements (`Papers/arxiv_2305_02685/PermutationInvariance.lean`)

Both propositions hold under either of two natural repairs:

1. **Conditioning on $(P_n^{\mathcal{F}(X)}, P_n^Y)$ under $H_0$**: Replace the predictor empirical measure $P_n^X$ with the $\mathcal{F}$-evaluation empirical measure $P_n^{\mathcal{F}(X)} = \frac{1}{n}\sum_{i=1}^n \delta_{(f(X_i))_{f \in \mathcal{F}}}$. Under $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, the joint law of $\big(P_n^{\mathcal{F}(X)}, P_n^Y, \big((f(X_i), Y_{\tau(i)})\big)_{i, f}\big)$ is invariant under every permutation $\tau \in S_n$ (`repaired_prop1_joint_law_eval`), yielding almost-sure permutation invariance of the conditional probabilities for arbitrary classes (`repaired_prop1_condProb_eval`, `repaired_prop1_condProb_marginal_eval`), conditional distributions for all finite tuples (`repaired_prop1_condDistrib_finTuple`, `repaired_prop1_condDistrib_marginal_finTuple`), countable classes (`repaired_prop1_condDistrib_countable`, `repaired_prop1_condDistrib_marginal_countable`), and $R^2$ (`repaired_prop2_condDistrib_rSquared_eval`, `repaired_prop2_condDistrib_rSquared_of_evalFactor`, `repaired_prop2_condDistrib_rSquared_of_finite_erm`).
2. **Conditioning on $(P_n^X, P_n^Y)$ under $Y \perp X$**: When $Y \perp X$ (which is equivalent to $H_0$ whenever $\sigma((f(X))_{f \in \mathcal{F}}) = \sigma(X)$, see `regressionNullHypothesis_iff_indepFun_of_comap_eq` in `RegressionNull.lean`), the conditional distributions given $(P_n^X, P_n^Y)$ are invariant under all permutations $\tau \in S_n$ (`repaired_prop1_condDistrib_predictor`, `repaired_prop1_condDistrib_marginal_predictor`, `repaired_prop2_condDistrib_rSquared_predictor`).

## Source & Attribution

- **Title**: *Testing for no effect in regression problems: a permutation approach*
- **Author(s)**: Michał G. Ciszewski, Jakob Söhl, Ton Leenen, Bart van Trigt, Geurt Jongbloed
- **Copyright**: Copyright © 2023 Michał G. Ciszewski, Jakob Söhl, Ton Leenen, Bart van Trigt, Geurt Jongbloed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.02685 (`arXiv:2305.02685v3`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of the mathematical theory, regression models, biomechanical application geometry, and analytical simulation comparisons in Ciszewski, Söhl, Leenen, van Trigt, and Jongbloed (`arXiv:2305.02685v3`, `main.tex`), placed entirely inside `namespace Papers.arxiv_2305_02685` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Theoretical results & statement repairs**: Section 2's null hypothesis $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, empirical risk minimization, $R^2$ bounds, repaired conditional permutation invariance propositions, exact and Monte Carlo permutation test level control ($\le \alpha$) under both $Y \perp X$ and $H_0$ with $\mathcal{F}$-evaluation-factorizing estimators, and small-sample exceedance witnesses are formalized with complete proofs. Because Propositions 1 and 2 do not hold as literally stated when conditioning on $(P_n^X, P_n^Y)$ under $H_0$ alone, explicit finite-support counterexamples and amended formulations are provided (see `## Formalization Notes`).
- **Simulation study & application scope**: Section 3.1's 24-channel IMU time-series model (`fig11.jpg`), Fourier feature projection, Velocity-Accuracy (VA) index (Eq. (7)), Serve Tennis Test (STT) target-zone geometry (`fig12.jpg`), and Appendix A's regression classes ($\mathcal{F}_{\mathrm{LR}}$ and $\mathcal{F}_{\mathrm{NN}}$), simulation distributions, rank-correlation vanishing theorems, and equivalence with Pesarin's $T^*_\beta$ statistic are formalized mathematically. Empirical Monte Carlo rejection-rate estimates and athlete sensor recordings reported in the figures are experimental data rather than deductive theorems.

## Module Structure

- [`Papers/arxiv_2305_02685/RegressionNull.lean`](Papers/arxiv_2305_02685/RegressionNull.lean): Section 2.1–2.2 regression model $Y = f(X) + \epsilon$ (`condExp_regression_eq_ae`), model-relative null hypothesis `RegressionNullHypothesis` (Eq. (1)), finite-tuple $\pi$-$\lambda$ characterization (`regressionNullHypothesis_iff_forall_finTuple`), invariance under adjoining constant functions (`regressionNullHypothesis_union_const`), and equivalence with $Y \perp X$ when $\sigma((f(X))_{f \in \mathcal{F}}) = \sigma(X)$.
- [`Papers/arxiv_2305_02685/PermutationInvariance.lean`](Papers/arxiv_2305_02685/PermutationInvariance.lean): Section 2.2 empirical risk (`empiricalRisk`, `IsEmpiricalRiskMinimizer`), sample coefficient of determination `sampleRSquared` (Eq. (5)), upper bound $R^2 \le 1$, nonnegativity $0 \le R^2$ when constants lie in $\mathcal{F}$, negative-$R^2$ witness without constants, and amended versions of Propositions 1 and 2.
- [`Papers/arxiv_2305_02685/PermutationCounterexample.lean`](Papers/arxiv_2305_02685/PermutationCounterexample.lean): Compiling finite-support i.i.d. XOR counterexample refuting literal Propositions 1 and 2 when conditioning on $(P_n^X, P_n^Y)$ under $H_0$ alone (`not_literal_prop1_condDistrib_pair`, `not_literal_prop1_condDistrib_family`, `not_literal_prop2_condDistrib_rSquared`).
- [`Papers/arxiv_2305_02685/PermutationTestProcedure.lean`](Papers/arxiv_2305_02685/PermutationTestProcedure.lean): Section 2.2 permutation test procedure (Steps 1–3), response-permutation group action (`permResponse`), exact and Monte Carlo permutation null distributions and $(1 - \alpha)$ quantiles, quantile–$p$-value equivalences, finite-sample Type-I error bounds ($\le \alpha$) for exact and $+1$-adjusted Monte Carlo tests under both $Y \perp X$ (`measureReal_iid_permRSquared_quantile_reject_le`) and $H_0$ for $\mathcal{F}$-evaluation-factorizing estimators (`measureReal_iid_permRSquared_quantile_reject_le_of_evalFactor`, `measureReal_iid_prod_permRSquared_monteCarloPValue_le_of_evalFactor`), and small-sample permutation exceedance (`exists_smallSample_permRSquared_gt`).
- [`Papers/arxiv_2305_02685/RegressionModels.lean`](Papers/arxiv_2305_02685/RegressionModels.lean): Linear regression classes $\mathcal{F}_{\mathrm{LR}}$ (`linearRegressionClass`, `homogeneousLinearRegressionClass`), least-squares minimizer existence (`exists_linearRegression_empiricalRiskMinimizer`), multi-layer feedforward neural network classes $\mathcal{F}_{\mathrm{NN}}(d_1, \dots, d_k)$ (`feedforwardNetClass`, `feedforwardNetEuclidClass`), coordinate-projection realizability (`coord_mem_feedforwardNetClass_relu`), and negative-$R^2$ witness for bias-free networks.
- [`Papers/arxiv_2305_02685/SimulationAndComparison.lean`](Papers/arxiv_2305_02685/SimulationAndComparison.lean): Appendix A simulation scenarios 1–4, reflection-symmetry vanishing of Pearson, Spearman, and Kendall correlations (`pearsonCorr_eq_zero_of_map_neg_eq`, `spearmanGradeCorr_eq_zero_of_map_neg_eq`, `kendallTauFun_eq_zero_of_map_neg_eq`), genuine nonlinear dependence and $H_0$ failure in Scenarios 2–3, bivariate normal characterization in Scenario 4, and equivalence with Pesarin's linear regression test $T^*_\beta = \sum_{i=1}^n x_i y_i$.
- [`Papers/arxiv_2305_02685/TennisServeApplication.lean`](Papers/arxiv_2305_02685/TennisServeApplication.lean): Section 3.1 24-channel IMU time-series space (`IMUSample`, `IMUTimeSeries`), continuous linear Fourier feature projection (`imuFourierProjection`), Velocity-Accuracy index (`vaIndex`, Eq. (7)), Serve Tennis Test (STT) target-zone partition (`wideServePoints`, `fig12.jpg`), null-hypothesis bridges, all-fault degeneracy (`sampleRSquared_serveVAIndex_all_faults`, showing `TSS(y) = 0`), and mixed fault/valid-serve nondegeneracy (`totalSumSquares_serveVAIndex_pos_of_fault_and_valid`).
- `## Formalization Notes`: Detailed mathematical analysis of the conditioning $\sigma$-algebra discrepancy in Propositions 1 and 2.
