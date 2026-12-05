# Chance-Constrained Robust Portfolio Optimization under Normal and Exponential Perturbations

Lean 4 formalization of Pulak Swain and Akshay Kumar Ojha, *Chance Constrained Robust Portfolio Optimization when the Perturbations Follow Normal and Exponential Distributions* (`arXiv:2311.04577v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `template.tex` (`arXiv:2311.04577v1`).

### 1. Domain Conditions and Return-Gap Regime in Subsection 3.2 (Theorems 2 and 3, lines 498–553)

- **Source location**: `template.tex`, Subsection 3.2, Theorem 2 (lines 498–506), eqs. (17)–(19) (lines 515–542), and Theorem 3 (lines 544–553).
- **Note**:
  1. **Positivity and distinct-rate conditions**: Theorems 2 and 3 state the partial-fraction density and integrated CDF formulas for $Y = \sum_{j=1}^n a_{ij} x_j$ (respectively $Y = \sum_{j=1}^n (\mu_j^{(j)} x_j)\zeta_j$) without explicitly stating that the scaling weights are strictly positive ($x_k > 0$, respectively $\mu_k^{(k)} x_k > 0$) and that the effective exponential rates are pairwise distinct ($x_k \lambda_{il} - x_l \lambda_{ik} \neq 0$, respectively $\mu_k^{(k)} x_k \lambda_l - \mu_l^{(l)} x_l \lambda_k \neq 0$, for $k \neq l$). Without positivity, scaled variables are not supported on $(0, \infty)$ (or degenerate at $0$); without distinct rates, the product denominators vanish.
  2. **Nonnegative return-gap regime $\sum_{j=1}^n \mu_j^{(0)} x_j \le \tau$**: In eq. (17) (line 517) and Theorem 3 (line 549), the CDF $F_Y(\tau - \sum_{j=1}^n \mu_j^{(0)} x_j)$ is replaced by $\int_0^{\tau - \sum_{j=1}^n \mu_j^{(0)} x_j} g(y)\,dy$ using the positive-half-line expression for $g(y)$. Because $g(y) = 0$ for $y \le 0$, this integral formula equals $F_Y(\tau - \sum_{j=1}^n \mu_j^{(0)} x_j)$ only when $\sum_{j=1}^n \mu_j^{(0)} x_j \le \tau$. When $\tau < \sum_{j=1}^n \mu_j^{(0)} x_j$ (so the nominal portfolio return already exceeds the target $\tau$), $Y > 0$ almost surely implies $\mathbb{P}([\mu(\zeta)]^\top x \ge \tau) = 1 \ge \beta$ and $F_Y(\tau - \sum_{j=1}^n \mu_j^{(0)} x_j) = 0 \le 1 - \beta$, whereas evaluating the analytic expression in eq. (18) at a negative upper limit can exceed $1 - \beta$.
- **Compiling Lean counterexample**: `Papers.«arxiv-2311.04577».expRobustCounterpartLHS_counterexample_of_neg_gap` in `Papers/arxiv-2311.04577/ExponentialCounterpart.lean` constructs an explicit $\mathrm{Fin}\,2$ portfolio with $\mu^{(0)} = (10, 10)^\top$, $d = (2, 1)^\top$, $\lambda = (1, 1)^\top$, $x = (1/2, 1/2)^\top$, $\tau = 8$, and $\beta = 19/20 = 0.95$ satisfying all standing assumptions, positive weights, and pairwise distinct effective rates ($1 \neq 2$), where the chance constraint holds with probability $1 \ge 0.95$ while `expRobustCounterpartLHS` equals $(e^2 - 1)^2 > 40 > 0.05 = 1 - \beta$.
- **Amended formalization**:
  - `Papers.«arxiv-2311.04577».hasPDF_weighted_exp_sum_biswal` proves Theorem 2 under explicit positivity and pairwise distinct-rate hypotheses.
  - `Papers.«arxiv-2311.04577».expChanceConstraint_iff_nonlinear` and `Papers.«arxiv-2311.04577».isExpRobustCounterpartOptimal_iff_isChancePortfolioOptimal` prove Theorem 3 on the regime $\mu^{(0)} \cdot x \le \tau$ (together with positivity and distinct-rate conditions), while `Papers.«arxiv-2311.04577».expChanceConstraint_iff_nonlinear_piecewise` establishes the unconditional piecewise equivalence for all $\tau \in \mathbb{R}$.

### 2. Tables 2–4 vs. Dissimilarity Matrix `D` (Subsection 4.4, lines 611–857)

- **Source location**: `template.tex`, Subsection 4.4, Table 2 (line 613), Table 3 (line 724), Table 4 (line 791), and matrix $D$ (lines 843–856).
- **Formalization note**: The printed dissimilarity entries $D_{12} = 0.8298$, $D_{13} = 0.5621$, and $D_{23} = 0.5195$ in lines 843–856 do not match the Euclidean distances of the 4-decimal-place risk vectors tabulated in Tables 2–4 (whose exact squared Euclidean distances are $0.60536128$, $0.31587083$, and $0.27967645$, corresponding to square roots $\approx 0.7780$, $0.5620$, and $0.5288$). Note that rounding 11 coordinates to 4 decimal places can shift the Euclidean norm by at most $2\sqrt{11}\times 5\times 10^{-5} \approx 0.00033$, so the $0.0518$ discrepancy in $D_{12}$ and the $0.0093$ discrepancy in $D_{23}$ are not explained by 4-decimal rounding of the tabulated values. `Papers.«arxiv-2311.04577».niftyDissimilarityMatrix_sq_entries` records the exact rational squared distances of the tabulated values.

### 3. Notation and Independence Conventions (Section 1 and Subsection 3.1)

- **Dummy summation index in Section 1 (line 122)**: `template.tex` writes $\mu_i = \frac{1}{T}\sum_{i=1}^T r_{it}$ with the summation index $i$ colliding with the asset index $i$; `sampleMeanReturn` in `Defs.lean` uses a distinct time index $t : \tau$.
- **Independence in Subsection 3.1 (lines 326, 340, 440)**: The source text describes $\zeta_j$ as "independent and identically distributed normal random variables, with mean $m_j$ and standard deviation $s_j$". Because $m_j$ and $s_j$ depend on $j$, only mutual independence (`iIndepFun`) is mathematically intended and used in `NormalCounterpart.lean`.

## Source & Attribution

- **Title**: *Chance Constrained Robust Portfolio Optimization when the Perturbations Follow Normal and Exponential Distributions*
- **Author(s)**: Pulak Swain, Akshay Kumar Ojha
- **Copyright**: Copyright © 2023 Pulak Swain, Akshay Kumar Ojha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04577 (`arXiv:2311.04577v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**:
  - **Section 1 & Section 2 (`Defs.lean`)**: Markowitz sample mean and covariance returns, portfolio expected return and quadratic variance form, affine perturbation parameterizations and the equivalence of normalized box and unnormalized interval uncertainty sets, robust feasibility, robust objective value, robust counterpart feasible set, and robust optimality (Definitions 1–4), measure-theoretic probability chance constraints, and the nominal and chance-constrained portfolio problems (eqs. (0)–(7)).
  - **Section 3.1 (`NormalCounterpart.lean`)**: Moment-generating function and Gaussian distribution of weighted sums of independent normal random variables (Lemma 1), deterministic second-order cone (SOCP) reformulation via the Gauss error function and inverse error function covering both positive-variance and degenerate zero-variance portfolios (Theorem 1), and reduction to the nominal Markowitz problem when perturbation means vanish and confidence level is $\beta = 0.5$ (Corollary 1).
  - **Section 3.2 (`ExponentialCounterpart.lean`)**: Biswal–Biswal–Li density formula for positively weighted sums of independent exponential random variables with pairwise distinct effective rates (Theorem 2), closed-form hypoexponential CDF and nonlinear deterministic robust counterpart (Theorem 3, both on the nonnegative return-gap regime $\mu^{(0)} \cdot x \le \tau$ and unconditionally in piecewise form), plus an explicit $\mathrm{Fin}\,2$ counterexample on the negative return-gap regime (see `## Formalization Notes`).
  - **Section 4 (`NiftyExample.lean`)**: Three-sector Indian stock market instantiation (Nifty Bank, Nifty Infra, Nifty IT), symmetry and strict positive definiteness of the empirical covariance matrix, explicit nominal, normal SOCP, and exponential nonlinear constraints (eqs. (20)–(23)), joint intended-domain non-vacuity witnesses for Theorems 1 and 3, and metric properties plus exact squared Euclidean dissimilarities on the reported optimal risk profiles (Tables 1–4; external MATLAB numerical solver tables are not re-executed numerically).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2 (eqs. (0)–(7), Definitions 1–4) | `Papers/arxiv-2311.04577/Defs.lean` | `sampleMeanReturn`, `sampleCovReturn`, `portfolioVariance`, `affineBoxUncertaintySet_eq_affineIntervalUncertaintySet`, `IsRobustFeasible`, `robustValue`, `IsRobustOptimal`, `IsChanceConstraintFeasible`, `nominalPortfolioFeasibleSet`, `chancePortfolioFeasibleSet`, `chancePortfolio_event_iff_tail_le` |
| Section 3.1 (Lemma 1, Theorem 1, Corollary 1) | `Papers/arxiv-2311.04577/NormalCounterpart.lean` | `mgf_weighted_normal_sum`, `hasLaw_weighted_normal_sum`, `normalChanceConstraint_iff_socp`, `normalRobustCounterpartFeasibleSet_eq_chancePortfolioFeasibleSet`, `isNormalRobustCounterpartOptimal_iff_isChancePortfolioOptimal`, `isNormalRobustCounterpartOptimal_iff_nominal_of_zero_mean_half` |
| Section 3.2 (Theorem 2, Theorem 3) | `Papers/arxiv-2311.04577/ExponentialCounterpart.lean` | `biswalHypoexponentialPDF`, `hypoexponentialPDFReal_eq_biswalHypoexponentialPDF`, `hasPDF_weighted_exp_sum_biswal`, `cdf_weighted_exp_sum_eq_expRobustCounterpartLHS`, `expChanceConstraint_iff_nonlinear`, `expChanceConstraint_iff_nonlinear_piecewise`, `isExpRobustCounterpartOptimal_iff_isChancePortfolioOptimal`, `expRobustCounterpartLHS_counterexample_of_neg_gap` |
| Section 4 (Tables 1–4, eqs. (20)–(23), Matrix $D$) | `Papers/arxiv-2311.04577/NiftyExample.lean` | `niftyNominalReturn`, `niftyCovMatrix`, `niftyCovMatrix_posDef`, `niftyNormalSOCPConstraint_iff`, `niftyExpConstraint_iff`, `exists_niftyNormalFeasible`, `exists_niftyExpFeasible`, `euclideanDissimilarityMatrix`, `niftyDissimilarityMatrix_sq_entries` |
| Root export | `Papers/arxiv-2311.04577.lean` | Re-exports all declarations in `namespace Papers.«arxiv-2311.04577»` |
