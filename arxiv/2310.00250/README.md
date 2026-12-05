# The Oracle Property of the Generalized Outcome-Adaptive Lasso

Lean 4 formalization of **Theorem 1** and all supporting statistical theory from Ismaila Baldé, *"The oracle property of the generalized outcome adaptive lasso"* (`arXiv:2310.00250v1`). All declarations and proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The oracle property of the generalized outcome adaptive lasso*
- **Author(s)**: Ismaila Baldé
- **Copyright**: Copyright © 2023 Ismaila Baldé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00250 (`arXiv:2310.00250v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

- **Formalized scope**:
  - **Propensity score model & covariate taxonomy** (Section 1): logistic propensity model $\mathrm{logit}\{P(A = 1 \mid \mathbf{X})\} = \sum_{j=1}^p \alpha_j X_j$, the four-way partition into confounders $\mathcal{C}$, pure outcome predictors $\mathcal{P}$, pure treatment predictors $\mathcal{I}$, and spurious covariates $\mathcal{S}$, active outcome set $\mathcal{A} = \mathcal{C} \cup \mathcal{P} = \{0, \dots, p_0 - 1\}$, inactive set $\mathcal{A}^c = \mathcal{I} \cup \mathcal{S} = \{p_0, \dots, p - 1\}$, and analytic derivative and quadratic Taylor remainder bounds for the logistic cumulant $\phi(t) = \log(1 + e^t)$.
  - **GOAL penalized objective & Fisher information** (Sections 1–2): empirical negative log-likelihood $\ell_n(\alpha; A, \mathbf{X})$, first-stage outcome OLS adaptive weights $\hat{w}_j = |\hat{\beta}_j^{\mathrm{ols}}|^{-\gamma}$, the $\ell_1 + \ell_2$ penalized GOAL objective, strong convexity ($\lambda_2 > 0$) and existence of global minimizers, deterministic inactive-coordinate domination, block decomposition of the Fisher information matrix $\mathbf{F}(\alpha^*)$, and the binary Bartlett identity $\Sigma_{\mathcal{A}} = \mathbf{F}_{11}$.
  - **Active-subspace local expansion & asymptotic normality** (Section 2, Theorem 1 Part 2): rescaled objective $\mathcal{G}_n(b)$, five-term decomposition $\widehat{\mathcal{W}}_n(b) = R_1^{(n)}(b) + R_2^{(n)}(b) + R_3^{(n)}(b) + R_4^{(n)}(b) + R_5^{(n)}(b)$, uniform quadratic approximation on closed balls, score central limit theorem, and Hjort–Pollard convex argmin convergence $\sqrt{n}(\hat{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}}) \xrightarrow{d} \mathcal{N}(0, \mathbf{F}_{11}^{-1})$.
  - **Variable selection consistency & complete oracle property** (Section 2, Theorem 1): high-probability inactive penalty domination under Condition (C.3) ($\gamma > 1$, $\lambda_{1,n} n^{\gamma/2 - 1} \to \infty$), consistency in variable selection $\lim_{n \to \infty} P\{\forall j \in \mathcal{I} \cup \mathcal{S},\; \hat{\alpha}_{n,j} = 0\} = 1$, combined Theorem 1 oracle property (`theorem_oracle_property_goal`), measurable unique minimizer selection (`exists_measurable_unique_isGoalMinimizer`), and an explicit two-covariate Gaussian–logistic non-vacuity witness (`exists_goal_oracle_property_witness`).
- **Scope boundary**: Section 3 (, Table 1 and Figure 1) presents empirical Monte Carlo simulation results rather than mathematical theorems and is not formalized.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2310_00250.lean`](Papers/arxiv_2310_00250/) | Top-level module re-exporting all formalization components. |
| [`Papers/arxiv_2310_00250/Defs.lean`](Papers/arxiv_2310_00250/Defs.lean) | Covariate sets $\mathcal{C}, \mathcal{P}, \mathcal{I}, \mathcal{S}, \mathcal{A}, \mathcal{A}^c$, active-subspace projections/embeddings, logistic cumulant $\phi(t) = \log(1 + e^t)$, logit link, and quadratic Taylor remainder bounds. |
| [`Papers/arxiv_2310_00250/Objective.lean`](Papers/arxiv_2310_00250/Objective.lean) | Propensity negative log-likelihood, outcome OLS adaptive weights, GOAL objective, convexity, minimizer existence, inactive domination, and Fisher information / Bartlett identity. |
| [`Papers/arxiv_2310_00250/AsymptoticNormality.lean`](Papers/arxiv_2310_00250/AsymptoticNormality.lean) | Local expansion $\mathcal{G}_n(b)$, five-term decomposition $\widehat{\mathcal{W}}_n(b) = R_1^{(n)} + \dots + R_5^{(n)}$, uniform closed-ball quadratic envelope, and active-subspace asymptotic normality. |
| [`Papers/arxiv_2310_00250/OracleProperty.lean`](Papers/arxiv_2310_00250/OracleProperty.lean) | High-probability inactive penalty domination, variable selection consistency, full Theorem 1 oracle property (`theorem_oracle_property_goal`), measurable unique minimizer selection, and joint non-vacuity witness. |

Reusable statistical foundations supporting this formalization are developed under standard Lean axioms in [`PaperLib/Statistics/Asymptotic/ConvexArgmin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Asymptotic/ConvexArgmin.lean) (Hjort–Pollard convex argmin perturbation) and [`PaperLib/Statistics/LinearModel/AsymptoticOLS.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/LinearModel/AsymptoticOLS.lean) (random-design OLS consistency, Huber–White asymptotic normality, and adaptive weight asymptotics).

## Formalization Notes

Reference: Ismaila Baldé, *"The oracle property of the generalized outcome adaptive lasso"*, `arXiv:2310.00250v1` (`main.tex`).

### 1. Active-Set Propensity Coefficient Assumption in Proof of Theorem 1

- **Location**: `main.tex`, Section 2, proof of Theorem 1, line 229.
- **Discrepancy**: In analyzing the adaptive $\ell_1$ perturbation term $R_4^{(n)}(b)$ for active covariates $j \in \mathcal{A} = \mathcal{C} \cup \mathcal{P}$, the proof states:
  > *"If a covariate $X_j$ is a confounder ($j \in \mathcal{C}$) or a pure predictor of the outcome ($j \in \mathcal{P}$), this is $\alpha_j^* \neq 0$ since $j \in \mathcal{A} = \mathcal{C} \cup \mathcal{P}$."*
  By definition (Section 1, line 117), pure predictors of the outcome ($j \in \mathcal{P}$) affect the outcome $Y$ ($\beta_j^* \neq 0$) without entering the true propensity score model, so they satisfy $\alpha_j^* = 0$ rather than $\alpha_j^* \neq 0$.
- **Witness & Sharp Repair**:
  - **Witness**: In [`Papers/arxiv_2310_00250/OracleProperty.lean`](Papers/arxiv_2310_00250/OracleProperty.lean), `Papers.arxiv_2310_00250.exists_goal_oracle_property_witness` constructs a two-covariate Gaussian–logistic model satisfying all standing assumptions of Theorem 1 in which covariate $j = 0 \in \mathcal{P} \subseteq \mathcal{A}$ has true propensity parameter $\alpha_0^* = 0$ and outcome parameter $\beta_0^* = 1 \neq 0$, refuting the intermediate claim $\alpha_j^* \neq 0$ for all $j \in \mathcal{A}$ while confirming all conclusions of Theorem 1.
  - **Repair**: The statement of Theorem 1 remains completely valid without assuming $\alpha_j^* \neq 0$ on $\mathcal{P}$. In [`Papers/arxiv_2310_00250/AsymptoticNormality.lean`](Papers/arxiv_2310_00250/AsymptoticNormality.lean) (`abs_goalLocalExcess_sub_halfQuad_le`), $R_4^{(n)}(b)$ is bounded uniformly via the reverse triangle inequality
    $$\bigl|\,|\alpha_j^* + b_j / \sqrt{n}| - |\alpha_j^*|\,\bigr| \le \frac{|b_j|}{\sqrt{n}},$$
    which yields $|R_4^{(n)}(b)| \le (\lambda_{1,n} / \sqrt{n}) R \sum_{j \in \mathcal{A}} |\hat{w}_{n,j}| \to 0$ whether $\alpha_j^* \neq 0$ or $\alpha_j^* = 0$.
