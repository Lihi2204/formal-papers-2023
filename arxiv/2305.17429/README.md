# Performance Bounds for LASSO under Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing

Formalization in Lean 4 of Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, and Ajit Rajwade,
*Performance Bounds for LASSO under Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing* (`arXiv:2305.17429v1`, published in *Signal Processing*, DOI `10.1016/j.sigpro.2023.109233`).

## Source & Attribution

- **Title**: *Performance Bounds for LASSO under Multiplicative Noise: Applications to Pooled RT-PCR Testing*
- **Author(s)**: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade
- **Copyright**: Copyright © 2023 Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17429 (`arXiv:2305.17429v1`); DOI: https://doi.org/10.1016/j.sigpro.2023.109233; Signal Processing 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: staged `arXiv:2305.17429v1` LaTeX source (`main_paper.tex` and `supplemental.tex`, dated May 27, 2023 in `NOTICE`).
- **Compiled TeX scope**: covers all mathematical definitions, deterministic identities, expectation identities, concentration bounds, Lemma 1, Propositions 1–3, Comments 1–4 (including relative-error scale invariance under positive signal rescaling), and end-to-end Lasso and weighted Lasso recovery guarantees in `main_paper.tex` (Sections 1–2, strictly before `\begin{comment}` at line 736) and `supplemental.tex` (Sections 1–3, strictly before `\end{document}` at line 722).
- **Modeling boundary**: both the exact multiplicative log-normal observation model (`Papers.arxiv_2305_17429.rtPcrLogNormalObs`) and its second-order Taylor remainder bound (`Papers.arxiv_2305_17429.abs_rtPcrLogNormalObs_sub_rtPcrLinearizedObs_le`) are formalized, while the high-probability surrogate bounds and recovery guarantees (Propositions 1–3, Lemma 1, and Supplemental Section 3) operate on the linearized observation model (`Papers.arxiv_2305_17429.rtPcrLinearizedObs`), matching the source paper's own modeling reduction (`main_paper.tex:242`). The empirical `cvxpy` simulation experiments and plots (`main_paper.tex` Section 3 `\label{sec:numerical}` and `supplemental.tex` Section 4 `\label{sec:addnl_results}`) are out of scope.

## Module Structure

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2305_17429`.

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| [`Papers.arxiv_2305_17429`](Papers/arxiv_2305_17429/) | Umbrella module re-exporting all formalization components | `main_paper.tex`, `supplemental.tex` |
| [`Model`](Papers/arxiv_2305_17429/Model.lean) | Exact log-normal & linearized RT-PCR models, Taylor bound, surrogate transforms `R` / `R̄` / `W`, noisy gradient decomposition, moment identities $\mathbb{E}[\tilde{A}^\top \tilde{A}] = I_p$ and $\mathbb{E}[\tilde{A}^\top(\tilde{y}-\tilde{A}x^*)] = 0$, threshold `g(θ)`, estimator $\hat{\Lambda}_\theta$, Comments 1, 3 & 4 scaling | `main_paper.tex` Sec. 2.1, 2.3; `supplemental.tex` Secs. 1, 3 |
| [`Counterexamples`](Papers/arxiv_2305_17429/Counterexamples.lean) | Disproofs on genuine RT-PCR designs of unamended Proposition 3, Bernstein tail equality `\label{basicbernstein}`, and non-strict `≥` / strict `<` bounds on `{A x* = 0}` | `main_paper.tex` Prop. 3; `supplemental.tex` `\label{basicbernstein}`, `\label{1ax}` |
| [`GaussianConcentration`](Papers/arxiv_2305_17429/GaussianConcentration.lean) | Exact Gaussian law of `r ⬝ᵥ y`, conditional one-/two-sided Chernoff tails, `goodNoise` quadratic-form event, and observable bounds `\label{eq:ryax}`, `\label{eq:ryaxmod}` | `supplemental.tex` Sec. 3 (`\label{eq:noisemodelR}`–`\label{lemma:ryax}`) |
| [`Concentration`](Papers/arxiv_2305_17429/Concentration.lean) | Measurability helpers, repaired two-sided Bernstein bounds, Bernoulli quantile lower tail, `t₂` cross-Gram bound, `t₁` coordinatewise/supremum bounds, `‖x*‖₁` estimator bound, and `t₂` estimator bound | `supplemental.tex` Sec. 3 (`\label{T2interbound}`–`\label{lemma:T2}`) |
| [`MainResults`](Papers/arxiv_2305_17429/MainResults.lean) | Data-dependent regularization weights `rtPcrLassoWeight` and `rtPcrWLassoWeights`, Lemma 1 (surrogate Bernoulli additive REC), and Propositions 1–2 (high-probability dual feasibility) | `main_paper.tex` Sec. 2.3 |
| [`Recovery`](Papers/arxiv_2305_17429/Recovery.lean) | Repaired Proposition 3 (deterministic Lasso/WLasso oracle bounds), relative-error scaling invariance (Comment 4), and end-to-end Lasso and WLasso recovery guarantees | `main_paper.tex` Sec. 2.4 (`\label{prop3}`, Comment 4) |
| [`Witnesses`](Papers/arxiv_2305_17429/Witnesses.lean) | Compressive intended-domain witnesses (`n = 100 < p = 128` for Propositions 1–2; `n = 5 * 10¹¹ < p = 10¹²`, `σ = 10⁻¹⁶ > 0` for end-to-end Lasso and WLasso recovery) and deterministic `4 × 4` Hadamard witness | Joint satisfiability of `\label{lemma1}`, `\label{prop3}` |

Reusable high-dimensional statistics infrastructure developed alongside this formalization lives in [`PaperLib.Statistics.HighDimensional.WeightedLasso`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/WeightedLasso.lean), [`PaperLib.Statistics.HighDimensional.BernoulliDesign`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/BernoulliDesign.lean), and [`PaperLib.Statistics.HighDimensional.BernoulliMatrixREC`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/BernoulliMatrixREC.lean).

## Formalization Notes

Three compiled statements in `arXiv:2305.17429v1` require minor repairs to hold under all standing assumptions of Section 2.1–2.3 ($x^* \ge 0$ entrywise, $q \in (0, 1)$, $q_a \in (0, 1)$, $\sigma \ge 0$, $\beta > 0$, $\beta_k > 0$). In each case we formalize both a counterexample under the stated hypotheses in [`Counterexamples.lean`](Papers/arxiv_2305_17429/Counterexamples.lean) and the sharp repaired statement with all downstream proofs:

1. **Missing support condition in Proposition 3 (`main_paper.tex:422-439`, `arXiv:2305.17429v1`)**:
   Proposition 3 states the weighted and unweighted Lasso error bounds for *any* subset $S \subseteq \{1, \dots, p\}$ obeying the respective sparsity condition ($\|\beta_S\|_2 \le \beta_{\min}\frac{\kappa_2 - \varepsilon}{\kappa_1 \rho_\gamma}$ or $\sqrt{|S|} \le \frac{\kappa_2 - \varepsilon}{\kappa_1 \rho_\gamma}$), without imposing $\mathrm{supp}(x^*) \subseteq S$. Taking $S = \emptyset$ satisfies both conditions trivially with right-hand side $0$, predicting exact recovery even for $x^* \ne 0$ and $\tilde{y} \ne \tilde{A} x^*$.
   - *Counterexample*: `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis` (`Counterexamples.lean`) constructs the $2 \times 2$ binary matrix $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ at $q = 1/2$ (whose surrogate $\tilde{A}$ has orthonormal columns and satisfies $\mathrm{REC}(1/16, 1/4)$), with $x^* = (10, 0) \ge 0$, $\tilde{y} = \tilde{A}(11, 0)$, $\beta = (2, 2)$, $\gamma = 4$, $\varepsilon = 1/8$, and $S = \emptyset$; the exact minimizer $\hat{x} = (7, 0)$ satisfies $\|x^* - \hat{x}\|_2 = 3 > 0$ while the stated bound is $0$ for every $c > 0$.
   - *Repair*: `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic`, `Papers.arxiv_2305_17429.exists_rtPcr_prop3_deterministic`, `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_recovery_tail`, and `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_recovery_tail` (`Recovery.lean`) include the hypothesis `∀ k ∉ S, xStar k = 0` ($\mathrm{supp}(x^*) \subseteq S$), with explicit constant $c = 1$.

2. **Upper- vs. lower-tail equality in Bernstein's inequality (`supplemental.tex:582`, `\label{basicbernstein}` inside `\label{lemma:bernsteinbernoulli}`, `arXiv:2305.17429v1`)**:
   Equation `\label{basicbernstein}` writes $\mathbb{P}(\sum_{i=1}^n X_i \ge t) = \mathbb{P}(\sum_{i=1}^n X_i \le -t) \le \exp(-\frac{\frac{1}{2}t^2}{\sum_{i=1}^n \mathbb{E}[X_i^2] + \frac{1}{3} M t})$ for general independent zero-mean bounded variables $|X_i| \le M$ and $t > 0$. Both tails satisfy the exponential upper bound, but they need not be equal for asymmetric distributions (in particular centered $\mathrm{Bernoulli}(q)$ with $q \ne 1/2$).
   - *Counterexample*: `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail` (`Counterexamples.lean`) takes $n = 1$ with $X_0(\omega) = \omega - 1/4$ on $(\mathbb{R}, \mathrm{Ber}(1, 0, 1/4))$, where $|X_0| \le 3/4$ a.e. and at $t = 1/2 > 0$, $\mathbb{P}(X_0 \ge 1/2) = 1/4 \ne 0 = \mathbb{P}(X_0 \le -1/2)$.
   - *Repair*: `Papers.arxiv_2305_17429.measureReal_sum_ge_and_le_neg_of_abs_le` (`Concentration.lean`) states both Bernstein upper bounds as a conjunction without asserting tail equality.

3. **Non-strict `≥` and strict `<` inequalities on events intersecting $\{A x^* = 0\}$ (`supplemental.tex:462, 467, 636`, and intermediate bounds `\label{1stbound}`, `\label{t1kmod}` at `supplemental.tex:528`, `arXiv:2305.17429v1`)**:
   On the positive-probability event $\{A x^* = 0\}$ of a finite Bernoulli pooling matrix with $x^* \ne 0$, the linearized observation $y$ also vanishes identically, so both sides of these inequalities equal $0$; thus $0 \ge 0$ holds inside the stated failure event and $0 < 0$ fails inside the complementary good event in `\label{1ax}`.
   - *Counterexample*: `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound` (`Counterexamples.lean`) exhibits a $2 \times 2$ i.i.d. $\mathrm{Ber}(1/2)$ pooling matrix $A$ with independent $\mathcal{N}(0, 10^{-4})$ noise $w$, $q_a = 1/2$, $x^* = (1, 0) \ge 0$, $R = -1$, and $\theta = 5$; Assumption A3 holds, yet $\{A_{0,0} = 0 \wedge A_{1,0} = 0\}$ has probability $1/4$, forcing the non-strict `≥` tail probabilities to be at least $1/4 > 3 e^{-5} > 2 e^{-5}$ and the strict `<` event in `\label{1ax}` to have probability at most $3/4 < 1 - 2 e^{-5}$.
   - *Repair*: `GaussianConcentration.lean` (`rtPcrLinearized_dotProduct_upper_tail`, `rtPcrLinearized_dotProduct_abs_tail`, `rtPcrLinearized_quadForm_tail`, `rtPcrLinearized_ryax_upper_tail`, `rtPcrLinearized_ryax_abs_tail`) and `Concentration.lean` (`rtPcrSurrogate_t1_sup_xStar_tail`, using strict `<` internally for `\label{t1kmod}`, and `rtPcrLinearized_sum_Ax_upper_tail`) use strict `<` on the failure events and non-strict `≤` on the complementary high-probability good events (including `\label{1ax}`); `rtPcrSurrogate_t1_coord_tail` proves `\label{t1kboundmain}` verbatim in good-event `≤` form from the repaired `\label{eq:ryaxmod}`.
