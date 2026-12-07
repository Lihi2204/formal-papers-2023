# Formalization of `arXiv:2310.04954v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`, submitted 2023-10-07), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion"* (`ICASSP2024_2.tex`, `arXiv:2310.04954v1`, submitted 2023-10-07), together with compiling Lean counterexamples and amended statements.

---

### 1. Theorem 1 and Equation (8): Domain of the Piecewise Proximity Formula on $|x| \le \lambda$

- **Source location**: `ICASSP2024_2.tex` (`arXiv:2310.04954v1`), Section 3.1, Theorem 1 and Equations (6)–(8) (lines 192–210).
- **Note**: Within Theorem 1, Equation (6) defines $\phi_{h,\lambda}(x) = x^2 / 2$ for $|x| \le \lambda$ and $\phi_{h,\lambda}(x) = a \cdot h(|x|) + b$ for $|x| > \lambda$, where $a, b$ make $\phi_{h,\lambda} \in C^1(\mathbb{R})$ and $g(x) = x^2 / 2 - \phi_{h,\lambda}(x)$ proper, lower semi-continuous, and convex. Equation (8) asserts globally on $\mathbb{R}$ that
  $$P_{\varphi_{h,\lambda}}(x) = \nabla g = \max\left\{0, |x| - a \cdot h'(|x|)\right\} \cdot \mathrm{sign}(x).$$
  Because $\phi_{h,\lambda}(x)$ does not depend on $h$ inside $[-\lambda, \lambda]$, one always has $g'(x) = 0$ for $|x| \le \lambda$, whereas $\max\{0, |x| - a \cdot h'(|x|)\} \cdot \mathrm{sign}(x)$ vanishes on $(-\lambda, \lambda) \setminus \{0\}$ if and only if $t \le a \cdot h'(t)$ for all $t \in (0, \lambda]$. (For the three specific instances HOW, HOC, and HOG in Table 1, this inequality holds on $(0, \lambda]$.) In addition, the supremum defining $\varphi_{h,\lambda}(y)$ in Equation (7) is an extended-real supremum (`EReal`) that is attained as a finite maximum whenever $x \mapsto \phi_{h,\lambda}(x) - \frac{1}{2}(x-y)^2$ is bounded above and coercive (as holds for HOW, HOC, and HOG), whereas for $h(t) = t^2/2$, $a = 1$, $b = 0$ it takes $+\infty$ off $y = 0$.
- **Lean counterexample**: `Papers.arxiv_2310_04954.theorem1_eq8_counterexample` in `Papers/arxiv_2310_04954/FrameworkSharpness.lean`, using the smooth cubic profile $h(t) = (t - 1) + \frac{1}{2}(t - 1)^2 - \frac{1}{3}(t - 1)^3$ (`cubicCounterexampleH`) with $\lambda = 1$, $a = 1$, $b = 1/2$: $\phi_{h,1} \in C^1(\mathbb{R})$, $g$ is convex on $\mathbb{R}$, and all Legendre conjugate suprema are finite (`BddAbove`), yet $g'(1/2) = 0$ while $\max\{0, |1/2| - h'(|1/2|)\} \cdot \mathrm{sign}(1/2) = 1/4 \ne 0$.
- **Amended formalization**: `theorem1_moreau_duality` and `theorem1_moreau_duality_real` (Equation (7)), `theorem1_threshold_zero` ($g'(x) = 0$ for $|x| \le \lambda$), `theorem1_isSparsityInducingReg`, `theorem1_prox_gt` (Equation (8) for $|x| > \lambda$), and `theorem1_prox_formula_of_dom` (global Equation (8) under the additional hypothesis $\forall t \in (0, \lambda],\, t \le a \cdot h'(t)$) in `Papers/arxiv_2310_04954/Framework.lean`.

---

### 2. Proposition 1(iii): Monotonicity Needed for Two-Sided Bias Magnitude Bound

- **Source location**: `ICASSP2024_2.tex` (`arXiv:2310.04954v1`), Section 3.1, Proposition 1(iii) (lines 222–228).
- **Note**: Proposition 1(iii) states that if $\phi_{h,\lambda}(x)$ is strictly concave for $x > \lambda$, the resulting proximity operator produces strictly less shrinkage bias than the $\ell_1$-norm proximity operator (whose bias magnitude is $|x - P_{\ell_1, \lambda}(x)| = \lambda$ for $|x| \ge \lambda$). Strict concavity on $(\lambda, \infty)$ together with $\phi_{h,\lambda} \in C^1(\mathbb{R})$ makes $\phi'_{h,\lambda}$ strictly decreasing from $\phi'_{h,\lambda}(\lambda) = \lambda$, giving the one-sided inequality $x - g'(x) = \phi'_{h,\lambda}(x) < \lambda$ for $x > \lambda$. However, if $\phi_{h,\lambda}$ decreases on $(\lambda, \infty)$ so that $\phi'_{h,\lambda}(x) < 0$, then $g'(x) = x - \phi'_{h,\lambda}(x) > x$ and the bias magnitude $|x - g'(x)| = -\phi'_{h,\lambda}(x)$ can exceed $\lambda$. When $\phi_{h,\lambda}$ is non-decreasing on $(\lambda, \infty)$ (which holds for HOW, HOC, and HOG), $0 \le \phi'_{h,\lambda}(x) < \lambda$ and hence $|x - g'(x)| < \lambda$ for all $|x| > \lambda$.
- **Lean counterexample**: `Papers.arxiv_2310_04954.proposition1_iii_counterexample` in `Papers/arxiv_2310_04954/FrameworkSharpness.lean`, using $h(t) = (t - 1) - (t - 1)^2$ (`quadCounterexampleH`) with $\lambda = 1$, $a = 1$, $b = 1/2$: $\phi_{h,1} \in C^1(\mathbb{R})$, $g$ is convex on $\mathbb{R}$, $\phi_{h,1}$ is strictly concave on $(1, \infty)$, and all Legendre conjugate suprema are finite (`BddAbove`), yet at $x = 3$ we have $g'(3) = 6$, so $3 - g'(3) = -3 < 0$ and $|3 - g'(3)| = 3 > 1$.
- **Amended formalization**: `proposition1_iii_bias_lt` (unconditional upper bound $x - g'(x) < \lambda$ for $x > \lambda$) and `proposition1_iii_less_bias` (two-sided strict bias reduction $0 < x - g'(x) < \lambda$ for $x > \lambda$ and $|x - g'(x)| < \lambda$ for $|x| > \lambda$ under `MonotoneOn (phiLoss h lam a b) (Set.Ioi lam)`) in `Papers/arxiv_2310_04954/Framework.lean`.

---

### 3. Proposition 2 and Algorithm 1: Unbounded Dual Multipliers Under Fixed Shape Parameters

- **Source location**: `ICASSP2024_2.tex` (`arXiv:2310.04954v1`), Section 3.2, Equations (11)–(16) (augmented Lagrangian and ADMM subproblems), Algorithm 1, and Proposition 2 (lines 310–381).
- **Note**: In Equations (13)–(14) and Algorithm 1, the $\mathbf{M}$-update applies the proximity operator $P_{\varphi_{\cdot, \lambda_k}}$ with threshold $\lambda_k = 1/\rho^k$ while updating the penalty parameter geometrically via $\rho^{k+1} = \mu \rho^k$ with $\mu = 1.05 > 1$ (so $\rho^k \to +\infty$ and $\lambda_k = 1/\rho^k \to 0$). Proposition 2 asserts that the generated sequences $\{\mathbf{M}^k, \mathbf{E}^k, \mathbf{\Lambda}^k\}$ are bounded and satisfy $\lim_{k\to\infty}\|\mathbf{M}^{k+1}-\mathbf{M}^k\|_F^2 = 0$ and $\lim_{k\to\infty}\|\mathbf{X}-\mathbf{M}^{k+1}-\mathbf{E}^{k+1}\|_F^2 = 0$. When the regularizer shape parameter ($\sigma > 0$ for HOW, $\gamma > 0$ for HOC, or $\tau > 0$ for HOG) is held fixed across iterations as $\lambda_k = 1/\rho^k \to 0$, the singular-value shrinkage gap $s - P_{\varphi_{\cdot, 1/\rho^k}}(s)$ at a positive singular value $s > 0$ converges to a strictly positive constant rather than $O(1/\rho^k)$ (and the Proposition 1(iii) condition $\sigma \le \sqrt{2}/\rho^k$ eventually fails). Because $\mathbf{\Lambda}^{k+1} = \mathbf{\Lambda}^k + \rho^k(\mathbf{X} - \mathbf{M}^{k+1} - \mathbf{E}^{k+1})$ multiplies the residual by $\rho^k \to +\infty$, $\|\mathbf{\Lambda}^k\|_F$ diverges geometrically and $\|\mathbf{X} - \mathbf{M}^{k+1} - \mathbf{E}^{k+1}\|_F^2$ fails to converge to $0$.
- **Lean counterexample**: `Papers.arxiv_2310_04954.proposition2_counterexample_unbounded_and_nonconvergent` in `Papers/arxiv_2310_04954/ADMMDivergence.lean`, on the rank-1 incomplete $2 \times 2$ matrix $\mathbf{X}_0 = \mathrm{diag}(1, 0)$ with mask $\Omega_0 = \{p \mid p \ne (1, 1)\}$ ($\mathbf{X}_{0,\Omega_0^c} = 0$), $\rho^0 = 1$, $\mu = 21/20 = 1.05$, and fixed-scale HOW proximity operator (`howProx 1`): proves $\|\mathbf{\Lambda}^{k+1}\|_F \ge e^{-4}(21/20)^k$ for all $k$ (so $\{\mathbf{\Lambda}^k\}$ is unbounded) and $\neg(\|\mathbf{X}_0 - \mathbf{M}^{k+1} - \mathbf{E}^{k+1}\|_F^2 \to 0)$.
- **Amended formalization**: `proposition2_repaired_of_shrinkage_bound`, `frobenius_sub_gsvtUpdate_le_of_prox_bound`, and unconditional Algorithm 1 convergence theorems `proposition2_mcHow_converges`, `proposition2_mcHoc_converges`, and `proposition2_mcHog_converges` across arbitrary incomplete $m \times n$ matrices (demonstrated concretely on a rank-1 incomplete $3 \times 2$ matrix in `admm_rank_one_witness_fin_three_two`) in `Papers/arxiv_2310_04954/ADMMConvergence.lean`, proving boundedness of $\{\mathbf{M}^k\}$, $\{\mathbf{E}^k\}$, $\{\mathbf{\Lambda}^k\}$ and both convergence limits $\lim_{k\to\infty}\|\mathbf{M}^{k+1}-\mathbf{M}^k\|_F^2 = 0$ and $\lim_{k\to\infty}\|\mathbf{X}-\mathbf{M}^{k+1}-\mathbf{E}^{k+1}\|_F^2 = 0$ under proportional shape schedules ($\sigma_k = \alpha / \rho^k$, $\gamma_k = \beta / \rho^k$, $\tau_k = \kappa / \rho^k$).

## Source & Attribution

- **Title**: *A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion*
- **Author(s)**: Zhi-Yong Wang, Hing Cheung So
- **Copyright**: Copyright © 2023 Zhi-Yong Wang, Hing Cheung So (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04954 (`arXiv:2310.04954`, `arXiv:2310.04954v1`); arXiv math.OC (2023), submitted 2023-10-07
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, theorems, propositions, closed-form regularizer instantiations, and ADMM subproblem and convergence results in `ICASSP2024_2.tex` (`arXiv:2310.04954v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific declarations placed inside `namespace Papers.arxiv_2310_04954`:

1. **Moreau Envelopes, Proximity Operators, and LRMC Formulations (`MoreauProximity`, `LRMCFormulations`, Section 2)**:
   - Moreau envelopes (`moreauEnv`, `moreauEnvReal`), proximity minimizers (`IsProxMinimizer`, `IsProxMinimizerReal`), and canonical rescaling bridges to `TauCeti.moreauYosida`, `TauCeti.moreauYosidaResolvent`, and `TauCeti.moreauEnvelope` (`moreauEnv_eq_mul_moreauYosida`, `isProxMinimizer_iff_mem_moreauYosidaResolvent`, `moreauEnvReal_eq_mul_moreauEnvelope`).
   - Closed-form $\ell_1$ soft-thresholding (`Real.softThreshold`, `softThreshold_eq_sign_mul_max`) and proof that it is the unique global minimizer of the $\ell_1$ Moreau subproblem (`isProxMinimizerReal_abs_iff`).
   - Formal definitions of sparsity-inducing operators and regularizers (`IsSparsityInducing`, `IsSparsityInducingReg`), verification for $\ell_1$ (`abs_isSparsityInducingReg`), and proofs that standard half-quadratic Welsch, Cauchy, and Geman–McClure losses without a quadratic core fail the threshold property both at the proximity-operator level and at the Legendre–Fenchel regularizer level (`not_isSparsityInducing_deriv_sub_welschLoss`, `not_isSparsityInducingReg_welschLoss`, `not_isSparsityInducing_deriv_sub_cauchyLoss`, `not_isSparsityInducingReg_cauchyLoss`, `not_isSparsityInducing_deriv_sub_gmcLoss`, `not_isSparsityInducingReg_gmcLoss`).
   - Observation mask projection (`maskProj`) and nuclear/spectral/weighted nuclear-norm low-rank matrix completion problems (`IsNuclearLRMCMinimizer`, `IsPhiLRMCMinimizer`, `spectralSum_eq_sum_rank`, `weightedNuclearNorm`).

2. **SIR Generation Framework (`Framework`, `FrameworkSharpness`, Section 3.1)**:
   - Piecewise quadratic-tail loss `phiLoss`, half-quadratic residual `phiGen`, and Legendre–Fenchel generated regularizer `phiReg` / `phiRegReal`.
   - **Theorem 1** (Equations (6)–(8)): Moreau–Fenchel duality (`theorem1_moreau_duality`, `theorem1_moreau_duality_real`), threshold vanishing on $[-\lambda, \lambda]$ (`theorem1_threshold_zero`), sparsity-inducing property (`theorem1_isSparsityInducingReg`), outer-tail proximity formula (`theorem1_prox_gt`), and global closed-form proximity formula (`theorem1_prox_formula_of_dom`).
   - **Proposition 1**: convexity of the Moreau envelope subproblem even when the generated regularizer is nonconvex (`proposition1_i_convex_moreau_epigraph`, `proposition1_i_convex_moreauReal`), monotonicity of the proximity operator (`proposition1_ii_monotone_prox`), and strict shrinkage-bias reduction compared to $\ell_1$ soft-thresholding (`proposition1_iii_bias_lt`, `proposition1_iii_less_bias`).
   - Compiling counterexamples (`theorem1_eq8_counterexample`, `proposition1_iii_counterexample`) documenting the exact domain and monotonicity hypotheses in Theorem 1 (Equation (8)) and Proposition 1(iii).

3. **Concrete Regularizer Instantiations (`PiecewiseTail`, `InstancesHOW`, `InstancesHOC`, `InstancesHOG`, Section 3.1 Table 1 & Figure 1)**:
   - **HOW** (`howLoss`, `howReg`, `howProx`), **HOC** (`hocLoss`, `hocReg`, `hocProx`), and **HOG** (`hogLoss`, `hogReg`, `hogProx`): $C^1$ smoothness, convexity of half-quadratic residuals, finite attained conjugate maxima, exact Moreau duality and closed-form proximity operators, threshold sparsity, nonconvexity witnesses (`not_convexOn_howReg`, `not_convexOn_hocReg`, `not_convexOn_hogReg`), sharp parameter characterizations for strict concavity on $(\lambda, \infty)$ ($\sigma \le \sqrt{2}\lambda$, $\gamma \le \lambda$, $\tau \le \sqrt{3}\lambda/2$), and the Figure 1 boundary parameter witness (`fig1_boundary_parameters_witness`).

4. **ADMM Matrix Completion & Convergence (`ADMMSubproblems`, `ADMMDivergence`, `ADMMConvergence`, Sections 3.2 & 4)**:
   - Equivalence of constrained and split LRMC formulations (`isPhiLRMCMinimizer_iff_isSplitLRMCMinimizer`) and augmented Lagrangians (`augLagrangian'`, `augLagrangian`, Equations (11)–(12)).
   - Global optimality of Generalized Singular Value Thresholding (GSVT) for the $\mathbf{M}$-subproblem (Equations (13)–(14)) via the singular-value Hoffman–Wielandt inequality (`gsvtUpdate`, `isMinOn_mSubproblem_of_gsvt`, `isMinOn_augLagrangian_M_of_gsvt`, `isMinOn_augLagrangian_M_of_phiLoss`, `isMinOn_augLagrangian_M_how`, `isMinOn_augLagrangian_M_hoc`, `isMinOn_augLagrangian_M_hog`), and closed-form optimality for the $\mathbf{E}$-subproblem (Equations (15)–(16), `eUpdate`, `isMinOn_eSubproblem_of_maskProj_compl_zero`, `isMinOn_augLagrangian_E`).
   - Formalization of Algorithm 1 (`AdmmIterState`, `admmStep`, `runAdmm`, `mcHowRun`, `mcHocRun`, `mcHogRun`, `admmStopCond`, `admmStopIndex`, `admmOutput`), counterexample to unguarded Proposition 2 showing unboundedness of dual multipliers and non-vanishing primal residual when $\rho^k = \mu^k \rho^0$ ($\mu > 1$) with fixed regularizer shape parameters (`proposition2_counterexample_unbounded_and_nonconvergent`), repaired boundedness and convergence theorems (`proposition2_repaired_of_shrinkage_bound`, `frobenius_sub_gsvtUpdate_le_of_prox_bound`, `proposition2_mcHow_converges`, `proposition2_mcHoc_converges`, `proposition2_mcHog_converges`, `admm_rank_one_witness_fin_three_two`), and recovery RMSE (`rmse`, `rmse_eq_sampleRMSE`).
   - Empirical Monte Carlo phase-transition simulations and CPU runtime benchmarks in Section 4 are numerical experiments and are not formalized beyond the `rmse` metric definition.

## Module Structure

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2310_04954` | All | Top-level entry point re-exporting all paper modules |
| `Papers.arxiv_2310_04954.MoreauProximity` | Section 2.1 | Moreau envelopes, soft-thresholding, sparsity-inducing regularizers |
| `Papers.arxiv_2310_04954.LRMCFormulations` | Sections 2.1–2.2 | Non-SIR HQ losses (Welsch, Cauchy, GMC), mask projection, LRMC problems |
| `Papers.arxiv_2310_04954.Framework` | Section 3.1 | Piecewise loss, Legendre–Fenchel SIR generator, Theorem 1, Proposition 1 |
| `Papers.arxiv_2310_04954.FrameworkSharpness` | Section 3.1 | Sharpness counterexamples for Theorem 1 (Eq. (8)) and Proposition 1(iii) |
| `Papers.arxiv_2310_04954.PiecewiseTail` | Section 3.1 | Shared piecewise quadratic-tail regularity, duality, and bias calculus |
| `Papers.arxiv_2310_04954.InstancesHOW` | Section 3.1 | Hybrid Ordinary–Welsch (HOW) regularizer and strict-concavity threshold |
| `Papers.arxiv_2310_04954.InstancesHOC` | Section 3.1 | Hybrid Ordinary–Cauchy (HOC) regularizer and strict-concavity threshold |
| `Papers.arxiv_2310_04954.InstancesHOG` | Section 3.1 | Hybrid Ordinary–GMC (HOG) regularizer and Figure 1 boundary witness |
| `Papers.arxiv_2310_04954.ADMMSubproblems` | Section 3.2 | Variable splitting, augmented Lagrangians, GSVT and $E$ subproblems, Algorithm 1 |
| `Papers.arxiv_2310_04954.ADMMDivergence` | Section 3.2 | Counterexample to unguarded Proposition 2 under fixed shape parameters |
| `Papers.arxiv_2310_04954.ADMMConvergence` | Sections 3.2 & 4 | Amended Proposition 2 convergence, $3 \times 2$ rank-1 witness, and RMSE |

See `## Formalization Notes` for detailed formalization notes on statement discrepancies in the source preprint.
