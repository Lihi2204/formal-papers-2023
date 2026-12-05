# Algorithms for Euclidean-regularised Optimal Transport (`arXiv:2307.00321v1`)

Lean 4 formalization of the mathematical definitions, algorithms, and complexity theorems in Dmitry A. Pasechnyuk, Michael Persiianov, Pavel Dvurechensky, and Alexander Gasnikov, *Algorithms for Euclidean-regularised Optimal Transport* (`arXiv:2307.00321v1`).

## Formalization Notes

The notes below record mathematical and algorithmic discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2307.00321v1`) during formalization, together with the amended statements and compiling counterexamples in `Papers/arxiv_2307_00321/`. Theorem numbers follow the compiled LNCS numbering (`Theorem 3.1`–`Theorem 3.8`).

### 1. Lemma 1 (Section 3.2): Dual Coordinate Oscillation Bound $R$

- **Compiled statement**: Lemma 1 defines
  $$R = \|C\|_\infty + \frac{\gamma}{\min\{n, m\}} \left(1 - \max_{i,j}\{a_i, b_j\}\right)$$
  and claims in its proof that after updating $\mu$ one has $\mu_j \ge -\|C\|_\infty - \frac{1}{n}(\mathbf{1}_n^\top \lambda + \gamma)$ and $\mu_j \le -\frac{1}{n}(\mathbf{1}_n^\top \lambda + \gamma b_j)$ for all $j = 1, \dots, m$.
- **Note**: In the optimality equation $\sum_{i=1}^n [-c_{ij} - \lambda_i - \mu_j]_+ = \gamma b_j$, only the $k \in \{1, \dots, n\}$ active positive terms contribute to the sum, so $\mu_j = -\frac{1}{k}\left(\gamma b_j + \sum_{i=1}^k (C_j + \lambda)_{(i)}\right)$ averages over $k$ terms rather than $n$. Dividing by $n$ instead of $k$ underestimates the upper bound when $b_j > 0$ and $k < n$.
- **Counterexample**: For $n = m = 2$, $C = 0$, $\gamma = 1$, $a = (1, 0)$, and $b = (1/2, 1/2)$, the paper's formula evaluates to $R = 0$, whereas after one row update from $(\lambda_0, \mu_0) = (0, 0)$ we have $\lambda_1 = (-1/2, 0)$ and $\lambda_1(1) - \lambda_1(0) = 1/2 > 0$. Formalized in `Papers.arxiv_2307_00321.lem_radius_paper_counterexample` (`Papers/arxiv_2307_00321/SinkhornConvergence.lean`).
- **Formalization**: Using $R = \|C\|_\infty + \gamma$ yields the valid uniform oscillation bound $\max_i \lambda_i - \min_i \lambda_i \le R$, $\max_j \mu_j - \min_j \mu_j \le R$, and $|\lambda_i + \mu_j| \le 2R$ across all iterations (`Papers.arxiv_2307_00321.sinkhornIter_span_le`).

### 2. Theorems 3.1 and 3.2 (Section 3.2): Single-Step Dual Ascent Constant and $(n + m)^{3/2} \to (n + m)^2$ Complexity Shift

- **Compiled statement**: In the proof of Theorem 3.1, `main.tex` writes
  $$\varphi(\lambda_+, \mu_+) - \varphi(\lambda, \mu) \ge \delta^\top(a - X\mathbf{1}_m) \ge \frac{\gamma}{n}\|a - X\mathbf{1}_m\|_2^2$$
  on a $\lambda$-update step (and applies the same bound with denominator $n$ on $\mu$-update steps), and then uses Equation (6) without a $1/(n + m)$ conversion factor between the $\ell_1$ stopping tolerance and the squared $\ell_2$ marginal residual to claim $2 + \frac{8\max\{n, m\}^{3/2} R}{\gamma \varepsilon}$ iterations in Theorem 3.1 and $\mathcal{O}\left(\frac{(n + m)^{3/2}\|C\|_\infty^2}{\varepsilon^2}\right)$ iterations in Theorem 3.2.
- **Note**: On a $\lambda$-update step, exact coordinate maximization of the $\frac{m}{\gamma}$-smooth coordinate function gives dual ascent at least $\frac{\gamma}{2n}\|X\mathbf{1}_m - a\|_2^2$ (with factor $1/2$), and on a $\mu$-update step the denominator is $m$ rather than $n$. Furthermore, converting the $\ell_1$ stopping criterion $\|X\mathbf{1}_m - a\|_1 + \|X^\top\mathbf{1}_n - b\|_1 > \varepsilon$ to a squared $\ell_2$ lower bound via Cauchy–Schwarz introduces an additional $1/(n + m)$ factor in Equation (6).
- **Counterexample**: For $n = m = 2$, $C = 0$, $\gamma = 1$, $a = (1/2, 1/2)$, and $b = (1, 0)$ at $(\lambda_0, \mu_0) = (0, 0)$, we have $X_0 = 0$, so $\frac{\gamma}{n}\|X_0\mathbf{1}_2 - a\|_2^2 = 1/4$, whereas $\lambda_1 = (-1/4, -1/4)$ gives $\varphi(\lambda_1, 0) - \varphi(0, 0) = 1/8 < 1/4$. Formalized in `Papers.arxiv_2307_00321.thm_sinkhorn_it_step_counterexample` (`Papers/arxiv_2307_00321/SinkhornConvergence.lean`).
- **Formalization**: Using the true per-step lower bounds $\frac{\gamma}{2n}\|X\mathbf{1}_m - a\|_2^2$ (even steps) and $\frac{\gamma}{2m}\|X^\top\mathbf{1}_n - b\|_2^2$ (odd steps) together with the Cauchy–Schwarz conversion proves `Papers.arxiv_2307_00321.sinkhorn_iteration_complexity` (Theorem 3.1) with sufficient iteration count $2 + \frac{24(n + m)^2 R}{\gamma \varepsilon}$, and `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_sinkhorn` (Theorem 3.2) with $2 + \frac{768(n + m)^2(\|C\|_\infty + \varepsilon)^2}{\varepsilon^2} \le K$. Both repaired bounds shift the dimension dependence from $(n + m)^{3/2}$ (or $\max\{n, m\}^{3/2}$) to $(n + m)^2$.

### 3. Theorems 3.2, 3.4, 3.6, and 3.8: Degenerate $\|C\|_\infty = 0$ Scaling

- **Compiled statement**: In Algorithm 2 and Theorems 3.2, 3.4, 3.6, and 3.8, `main.tex` sets the inner marginal accuracy proportional to $\varepsilon / \|C\|_\infty$ and writes iteration bounds proportional to $\|C\|_\infty^2 / \varepsilon^2$ or $\|C\|_\infty / \varepsilon$.
- **Note**: When $C = 0$ ($\|C\|_\infty = 0$), $\varepsilon / \|C\|_\infty$ divides by zero and the stated iteration counts evaluate to $0$, whereas at least $1$ iteration is needed to reach a feasible plan when $(0, 0)$ is not already optimal.
- **Formalization**: Replacing $\|C\|_\infty$ in the numerator by $\|C\|_\infty + \varepsilon$ (and requiring $1 \le K$) preserves the exact asymptotic rates whenever $\|C\|_\infty > 0$ while holding unconditionally for all entrywise nonnegative cost matrices $C \ge 0$.

### 4. Algorithm 3 and Theorems 3.3–3.4 (Section 3.3)

- **Compiled statement**: Algorithm 3 in `main.tex` writes:
  1. $L_{k+1}\alpha_{k+1}^2 - \alpha_{k+1} + \beta_k = 0$;
  2. $\lambda'_{k+1} = \lambda_k + \alpha_{k+1}\nabla_\lambda\varphi(\widetilde{\lambda}_k, \widetilde{\mu}_k)$ and $\mu'_{k+1} = \mu_k + \alpha_{k+1}\nabla_\mu\varphi(\widetilde{\lambda}_k, \widetilde{\mu}_k)$;
  3. $+ \frac{L_{k+1}}{2}(\|\lambda_{k+1} - \widetilde{\lambda}_k\|_2^2 + \|\mu_{k+1} - \widetilde{\mu}_k\|_2^2)$ in the line-search inequality;
  4. $X_{k+1} = X_k + \frac{\alpha_{k+1}}{\beta_{k+1}}(X(\lambda_{k+1}, \mu_{k+1}) - X_k)$;
  5. $\|X_k - X^*_{\mathrm{reg.}}\|_2 \le \frac{16(n+m)R}{\gamma k}$ in the Theorem 3.4 derivation.
- **Discrepancy & Repair**: Relative to Dvurechensky et al. (2018, Algorithm 3), (1) the step-size quadratic is $L_{k+1}\alpha_{k+1}^2 - \alpha_{k+1} - \beta_k = 0$ (with $+ \beta_k$ and $\beta_0 = 0$, the discriminant $1 - 4 L_{k+1}\beta_k$ turns negative once $4 L_{k+1}\beta_k > 1$); (2) the mirror/gradient accumulator updates from $(\lambda'_k, \mu'_k)$ rather than $(\lambda_k, \mu_k)$; (3) concavity of $\varphi$ requires $- \frac{L_{k+1}}{2}$ in the descent test; (4) the primal average uses $X(\widetilde{\lambda}_k, \widetilde{\mu}_k)$; and (5) Theorem 3.3 gives $\|X_k - X^*_{\mathrm{reg.}}\|_2 \le \frac{8\sqrt{n+m}\,R_2}{\gamma k}$ (using the $\ell_2$ dual radius $R_2$ consistently) rather than $\frac{16(n+m)R}{\gamma k}$, and the $\le_2$ step in the Theorem 3.4 derivation omits a $\sqrt{n + m}$ factor.
- **Additional assumptions & single-branch bound**: To keep the adaptive backtracking Lipschitz sequence bounded ($L_k \le \frac{2(n+m)}{\gamma}$), Theorems 3.3 and 3.4 (`apdagd_convergence`, `apdagd_convergence_bounded`, `isEpsOTOptimal_approxOT_apdagd`) assume $0 < L_0 \le \frac{2(n + m)}{\gamma}$ (with $\gamma = \varepsilon / 3$ in Theorem 3.4). Theorem 3.4 closes directly via the $1/k^2$ marginal-residual branch with $K \ge \frac{17(n + m)(\|C\|_\infty + \varepsilon)}{\varepsilon}$, matching the small-$\varepsilon$ branch $\mathcal{O}\left(\frac{(n+m)\|C\|_\infty}{\varepsilon}\right)$ of the paper's $\min$ bound while omitting the large-$\varepsilon$ $\frac{(n+m)^{3/2}\|C\|_\infty^2}{\varepsilon^2}$ branch. Formalized in `Papers/arxiv_2307_00321/AcceleratedGradient.lean`.

### 5. Algorithm 5 and Theorems 3.5–3.6 (Section 3.4)

- **Compiled statement**: Algorithm 5 in `main.tex` writes:
  1. $\alpha_{k+1} = \frac{1}{L_{k+1}} + \sqrt{\frac{1}{4 L_{k+1}^2} + \frac{\alpha_k L_k}{L_{k+1}}}$;
  2. $(\widetilde{\lambda}_{k+1}, \widetilde{\mu}_{k+1})$ in the gradient comparison and line-search test;
  3. $\mu_{k+1} = \mu_k$ when updating $\lambda$ and $\lambda_{k+1} = \lambda_k$ when updating $\mu$.
- **Discrepancy & Repair**: Relative to Guminov et al. (2021, Algorithm 2), (1) the step-size equation is $L_{k+1}\alpha_{k+1}^2 - \alpha_{k+1} - \beta_k = 0$ with $\beta_k = \alpha_k^2 L_k$, giving $\alpha_{k+1} = \frac{1}{2 L_{k+1}} + \sqrt{\frac{1}{4 L_{k+1}^2} + \frac{\beta_k}{L_{k+1}}}$; (2) the query point is the current extrapolated point $(\widetilde{\lambda}_k, \widetilde{\mu}_k)$; and (3) the complementary block is anchored at the extrapolated coordinate ($\mu_{k+1} = \widetilde{\mu}_k$ or $\lambda_{k+1} = \widetilde{\lambda}_k$) so that block maximization dominates the coordinate gradient step from $(\widetilde{\lambda}_k, \widetilde{\mu}_k)$.
- **Block constants, $L_0$ bound, and single-branch bound**: For $b = 2$ blocks, the block-selection factor doubles the effective smoothness bound in the alternating descent test to $L_k \le \frac{4(n + m)}{\gamma}$. Accordingly, Theorems 3.5 and 3.6 (`aam_convergence`, `aam_convergence_bounded`, `isEpsOTOptimal_approxOT_aam`) assume $0 < L_0 \le \frac{4(n + m)}{\gamma}$ (with $\gamma = \varepsilon / 3$ in Theorem 3.6), and Theorem 3.5 proves the explicit $b = 2$ constants $32$ in the duality-gap and marginal-feasibility bounds ($f(X_k) - \varphi(\lambda_k, \mu_k) \le \frac{32(n+m)R_2^2}{\gamma k^2}$, $\|A[X_k] - B\|_2 \le \frac{32(n+m)R_2}{\gamma k^2}$) and $12$ in the primal-distance bound ($\|X_k - X^*\|_2 \le \frac{12\sqrt{n+m}\,R_2}{\gamma k}$), rather than the $16$, $16$, $8$ copied from Theorem 3.3 in `main.tex`. As in Theorem 3.4, Theorem 3.6 closes via the $1/k^2$ residual branch with $K \ge \frac{24(n + m)(\|C\|_\infty + \varepsilon)}{\varepsilon}$, matching the small-$\varepsilon$ branch of the paper's $\min$ bound. Formalized in `Papers/arxiv_2307_00321/AlternatingMinimization.lean`.

### 6. Algorithm 6 (Section 3.5)

- **Compiled statement**: Algorithm 6 in `main.tex` sets $A_0 = a_0 = 1/(2\sqrt{n+m})$, $q_{-1} = a_0 C$, computes $X_{k+1}$ from $q_{k-1}$ before updating $q_k$, sets $A_{k+1} = A_k + a_k$, and scales the dual coordinate updates by $2\gamma a_k$.
- **Discrepancy & Repair**: Relative to Song et al. (2022, Algorithm 1), dual-averaging telescoping requires $a_0 = 0$, $A_0 = 0$, $q_{-1} = 0$, updating $q_k = q_{k-1} + a_{k+1}(z_k + C) + 2 a_k(z_k - z_{k-1})$ and $A_{k+1} = A_k + a_{k+1}$ before computing $X_{k+1} = [\alpha X_0 - q_k]_+ / (\alpha + \gamma A_{k+1})$, and scaling the dual coordinate gradient steps by $2\alpha a_{k+1}$ rather than $2\gamma a_k$. Formalized in `Papers/arxiv_2307_00321/VarianceReduction.lean` (`clvrStep`, `clvr_convergence`, `clvr_expected_eps_optimal`, `clvr_expected_eps_optimal_min`).

## Source & Attribution

- **Title**: *Algorithms for Euclidean-regularised Optimal Transport*
- **Author(s)**: Dmitry A. Pasechnyuk, Michael Persiianov, Pavel Dvurechensky, Alexander Gasnikov
- **Copyright**: Copyright © 2023 Dmitry A. Pasechnyuk, Michael Persiianov, Pavel Dvurechensky, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00321 (`arXiv:2307.00321v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, proposition, and counterexample in `Papers/arxiv_2307_00321/` is proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, including direct proofs of the cited primal-dual convergence theorems (Dvurechensky et al. 2018 Theorem 3, Guminov et al. 2021 Theorem 3 for $b = 2$, and Song et al. 2022 Corollary 1 for $b = 2$).
- Section 4 (Numerical experiments, Figures 1–3) reports empirical MNIST benchmark plots and is outside the mathematical theorem scope.
- Discrepancies identified in `main.tex` (`arXiv:2307.00321v1`) are documented with repairs and compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2307_00321.lean`](Papers/arxiv_2307_00321/): root module re-exporting all submodules below.
- [`Papers/arxiv_2307_00321/Common.lean`](Papers/arxiv_2307_00321/Common.lean): probability simplex vectors (`isSimplexVec`), transport polytope (`Matrix.transportPolytope`), unregularised and Euclidean-regularised optimal transport (`IsOTOptimal`, `IsEpsOTOptimal`, `regObj`, `regOptPlan`), Lagrangian saddle-point duality (`lagrangian`, `primalFromDual`, `dualObj`, `weak_duality`, `exists_optimal_dual_bounded`), smoothness `(n + m) / γ` of the negative dual (`hasLipschitzGrad_negDualFun`), and marginal operator norm `‖A‖_{2,2} = √(n + m)` (`opNorm_margOp_eq`).
- [`Papers/arxiv_2307_00321/Rounding.lean`](Papers/arxiv_2307_00321/Rounding.lean): Altschuler–Niles-Weed–Rigollet (2017) Algorithm 2 transport-polytope projection (`roundPlan`) and Lemma 7 $\ell_1$ / transport-cost stability bounds (`roundPlan_mem_transportPolytope`, `l1_sub_roundPlan_le`, `otCost_roundPlan_sub_le`).
- [`Papers/arxiv_2307_00321/BreakpointSelect.lean`](Papers/arxiv_2307_00321/BreakpointSelect.lean): exact 1D piecewise-linear breakpoint root solver (`orderStatRoot`) and operation-counted linear-time median-of-medians algorithm (`fastOrderStatRoot`, `fastOrderStatRoot_val_eq`, `cost_fastOrderStatRoot`).
- [`Papers/arxiv_2307_00321/SinkhornOps.lean`](Papers/arxiv_2307_00321/SinkhornOps.lean): first-order optimality conditions (`rowPosSum`, `colPosSum`), closed-form coordinate maximizers (`sinkhornUpdateLam`, `sinkhornUpdateMu`), Euclidean Sinkhorn--Knopp (`sinkhornIter`, `sinkhornRun`), and Proposition 1 $\mathcal{O}((n + m)^2)$ arithmetic operation count per iteration (`fastSinkhornStep`, `cost_fastSinkhornStep`).
- [`Papers/arxiv_2307_00321/SinkhornConvergence.lean`](Papers/arxiv_2307_00321/SinkhornConvergence.lean): dual oscillation bound (`sinkhornIter_span_le`, Lemma 1), suboptimality estimate (`sinkhorn_dual_subopt_le`, Lemma 2), Sinkhorn iteration complexity (`sinkhorn_iteration_complexity`, Theorem 3.1), rounded Sinkhorn OT (`approxOT_sinkhorn`, `isEpsOTOptimal_approxOT_sinkhorn`, Algorithm 2 and Theorem 3.2), and `Fin 2` counterexamples (`lem_radius_paper_counterexample`, `thm_sinkhorn_it_step_counterexample`).
- [`Papers/arxiv_2307_00321/AcceleratedGradient.lean`](Papers/arxiv_2307_00321/AcceleratedGradient.lean): Adaptive Primal-Dual Accelerated Gradient Descent (`apdagdIter`, Algorithm 3), direct proof of Theorem 3.3 (`apdagd_convergence`, `apdagd_convergence_bounded`), and rounded approximate OT (`approxOT_apdagd`, `isEpsOTOptimal_approxOT_apdagd`, Algorithm 4 and Theorem 3.4).
- [`Papers/arxiv_2307_00321/AlternatingMinimization.lean`](Papers/arxiv_2307_00321/AlternatingMinimization.lean): Primal-Dual Accelerated Alternating Minimisation (`aamIter`, Algorithm 5), direct proof of Theorem 3.5 (`aam_convergence`, `aam_convergence_bounded`), and rounded approximate OT (`approxOT_aam`, `isEpsOTOptimal_approxOT_aam`, Algorithm 4 and Theorem 3.6).
- [`Papers/arxiv_2307_00321/VarianceReduction.lean`](Papers/arxiv_2307_00321/VarianceReduction.lean): Coordinate Linear Variance Reduction (`clvrIter`, `clvrAvgPlan`, Algorithm 6), direct proof of Theorem 3.7 (`clvr_convergence_general`, `clvr_convergence`), and expected $\varepsilon$-optimal transport (`approxOT_clvr`, `clvr_expected_eps_optimal`, `clvr_expected_eps_optimal_min`, Theorem 3.8).

## Main Formalized Results

| Source Reference (`main.tex`) | Formalized Lean 4 Declaration(s) (`namespace Papers.arxiv_2307_00321`) |
|:--- |:--- |
| Equations (1)–(2) | `IsOTOptimal`, `IsEpsOTOptimal`, `exists_isOTOptimal`, `regObj`, `regOptPlan`, `otCost_regOptPlan_sub_le` |
| Equation (3), Saddle-point duality | `lagrangian`, `primalFromDual`, `dualObj`, `weak_duality`, `exists_optimal_dual_bounded`, `hasLipschitzGrad_negDualFun` |
| Equations (4)–(5), Algorithm 1 | `rowPosSum`, `colPosSum`, `sinkhornUpdateLam`, `sinkhornUpdateMu`, `sinkhornIter`, `sinkhornRun` |
| Proposition 1 | `fastSinkhornStep`, `fastSinkhornStep_dual_eq`, `cost_fastSinkhornStep` |
| Lemma 1 | `sinkhornIter_span_le` (repaired $R = \|C\|_\infty + \gamma$), `lem_radius_paper_counterexample` |
| Lemma 2 | `sinkhorn_dual_subopt_le` |
| Theorem 3.1 | `sinkhorn_iteration_complexity`, `thm_sinkhorn_it_step_counterexample` |
| Algorithm 2, Theorem 3.2 | `approxOT_sinkhorn`, `approxOT_sinkhorn_mem_transportPolytope`, `isEpsOTOptimal_approxOT_sinkhorn` |
| Equation (10), Algorithm 3, Theorem 3.3 | `opNorm_margOp_eq`, `apdagdIter`, `apdagd_convergence`, `apdagd_convergence_bounded` |
| Algorithm 4, Theorem 3.4 | `approxOT_apdagd`, `approxOT_apdagd_mem_transportPolytope`, `isEpsOTOptimal_approxOT_apdagd` |
| Algorithm 5, Theorem 3.5, Theorem 3.6 | `aamIter`, `aam_convergence`, `aam_convergence_bounded`, `approxOT_aam`, `isEpsOTOptimal_approxOT_aam` |
| Algorithm 6, Theorem 3.7, Theorem 3.8 | `clvrIter`, `clvrAvgPlan`, `clvr_convergence`, `approxOT_clvr`, `clvr_expected_eps_optimal_min` |
