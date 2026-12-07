# Data-Driven Covariance Steering Control Design (`arXiv:2303.17675v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Pilipovsky and Panagiotis Tsiotras, *Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Five minor typographic, necessity/sufficiency, or relaxation-scope discrepancies in `arXiv:2303.17675v1` are documented with amended statements and compiling Lean counterexamples in `## Formalization Notes`.

All citations below refer to the compiled LaTeX source `DataDrivenLouisville.tex` of Joshua Pilipovsky and Panagiotis Tsiotras, *Data-Driven Covariance Steering Control Design* (`arXiv:2303.17675v1`).

### 1. Necessity vs. Sufficiency of Experiment Length Bound in Remark 3

- **Source location**: `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Section IV, Remark 3, line 249.
- **Note**: Remark 3 writes that "to ensure that the input $u_k \in \mathbb{R}^m$ is persistently exciting of order $n + 1$ to satisfy Willems' Fundamental Lemma, it is sufficient to check that $T \geq (m + 1)n + m$." By Corollary 1 with $\ell = n + 1$, the horizon condition $T \geq (m + 1)n + m$ is **necessary**, not **sufficient**: a signal of length $T \geq (m + 1)n + m$ (for instance, the identically zero input $u_k \equiv 0$) need not have full-row-rank Hankel matrix.
- **Formalization & counterexample**: The necessary condition is formalized in `Papers.arxiv_2303_17675.corollary1_persistence_length_ge` and `Papers.arxiv_2303_17675.willems_fundamental_lemma_for_spec`, and the counterexample ($u \equiv 0$, $T = 5 \geq (1 + 1)\cdot 2 + 1$ on the controllable double integrator) is witnessed in `Papers.arxiv_2303_17675.counterexample_remark3_length_not_sufficient` (`Papers/arxiv_2303_17675/DirectCovarianceSteering.lean`).

### 2. Missing Right-Factor Transpose in Equation (16)

- **Source location**: `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Section IV-A, eq. (16), line 297.
- **Note**: Substituting $S_k = G_k \Sigma_k \in \mathbb{R}^{T \times n}$ into $\Sigma_{k+1} = X_{1,T} G_k \Sigma_k G_k^\top X_{1,T}^\top$ yields
  $$\Sigma_{k+1} = X_{1,T} S_k \Sigma_k^{-1} S_k^\top X_{1,T}^\top,$$
  as written in eq. (17) and eq. (18b), whereas eq. (16) omits the transpose on the second $S_k$ factor and writes $\Sigma_{k+1} = X_{1,T} S_k \Sigma_k^{-1} S_k X_{1,T}^\top$. Because $S_k \in \mathbb{R}^{T \times n}$ is rectangular whenever $T \neq n$ and need not be symmetric even when $T = n$, the product $S_k \Sigma_k^{-1} S_k$ is undefined for $T \neq n$ and disagrees with $S_k \Sigma_k^{-1} S_k^\top$ when $T = n$ and $S_k^\top \neq S_k$.
- **Formalization & counterexample**: Formalized with the corrected transpose in `Papers.arxiv_2303_17675.covDynamics_eq_data_S` (`Papers/arxiv_2303_17675/DirectCovarianceSteering.lean`), with a $2 \times 2$ controllable LTI counterexample witnessed in `Papers.arxiv_2303_17675.counterexample_eq16_missing_transpose`.

### 3. Vertical Block Partition Notation in Equation (23)

- **Source location**: `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Section IV-B, eq. (23), lines 388–399.
- **Note**: The text specifies $F_\mu \in \mathbb{R}^{n \times n}$, $F_v \in \mathbb{R}^{n \times m}$, and $F := X_{1,T} W_0^\dagger \in \mathbb{R}^{n \times (m + n)}$, matching $\mu_{k+1} = F \begin{bmatrix} v_k \\ \mu_k \end{bmatrix} = F_v v_k + F_\mu \mu_k$ in eq. (20) and eq. (22b). However, eq. (23) typesets the block decomposition of $F$ as a vertical column $\begin{bmatrix} F_v \\ F_\mu \end{bmatrix}$ rather than the horizontal row partition $[F_v \ \ F_\mu]$. For $m \neq n$ (including $n = 2, m = 1$ in Section VI), $F_v$ and $F_\mu$ have different column dimensions so vertical stacking is non-conformable, and for $m = n$ a vertical stack has shape $2n \times n$ rather than $n \times 2n$.
- **Formalization & counterexample**: Formalized using the horizontal block partition `Matrix.fromCols (sysIdCtrlMat u x T) (sysIdStateMat u x T)` in `Papers.arxiv_2303_17675.sysIdMatrix_eq_fromCols` (`Papers/arxiv_2303_17675/IndirectMeanSteering.lean`), with dimensional mismatch witnessed on controllable systems in `Papers.arxiv_2303_17675.counterexample_eq23_vertical_partition`.

### 4. Exactness Scope of Certainty-Equivalence Direct SDP vs. Bi-Level Indirect SDP

- **Source location**: `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Section V-A, lines 427–450.
- **Note**: Section V-A states that adding the orthogonality constraint $\Pi_{W_0} S_k = 0$ to the relaxed direct SDP (18) yields an optimization problem equivalent to the bi-level indirect covariance steering SDP (25). On unrelaxed trajectories where the Schur-complement inequality is tight ($Y_k = S_k \Sigma_k^{-1} S_k^\top$), the two formulations are indeed equivalent (`Papers.arxiv_2303_17675.unrelaxedCeDirect_iff_problem2bFeasible` and `ceUnrelaxedOptVal_eq_problem2bOptVal`). In the Schur-relaxed problems with slack $Y_k \succeq S_k \Sigma_k^{-1} S_k^\top$, every CE direct SDP feasible triple embeds into a bi-level indirect SDP feasible triple with equal cost (`Papers.arxiv_2303_17675.biLevelIndirectCovOptVal_le_ceDirectCovSdpOptVal`), but the strict equality constraint $X_{1,T} Y_k X_{1,T}^\top = \Sigma_{k+1}$ in the direct SDP restricts the slack $Y_k$ more tightly than the inequality $\Sigma_{k+1} \succeq \hat{A} \Sigma_k \hat{A}^\top + \dots$ in the indirect SDP, so the minimum cost of the CE direct SDP can strictly exceed that of the bi-level indirect SDP.
- **Formalization & counterexample**: Both the exact unrelaxed equivalence and the relaxed one-sided inequality are formalized in `Papers/arxiv_2303_17675/CertaintyEquivalenceAndRegularization.lean`, with a controllable $1$-dimensional LTI witness ($\bar{J}_{\Sigma,\mathrm{bilevel}}^* = 1 < 5 = \bar{J}_{\Sigma,\mathrm{CE}}^*$) proved in `Papers.arxiv_2303_17675.counterexample_sectionVA_ceDirect_strictly_gt_biLevel`.

### 5. Missing Right-Factor Transpose in Equation (B.1b)

- **Source location**: `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Appendix B, eq. (B.1b), line 646.
- **Note**: Restating Problem 2b from eq. (6b), eq. (B.1b) omits the transpose on the right closed-loop matrix factor, writing $\Sigma_{k+1} = (A + B K_k)\Sigma_k(A + B K_k)$ instead of $\Sigma_{k+1} = (A + B K_k)\Sigma_k(A + B K_k)^\top$. Whenever $A + B K_k$ is not symmetric, $(A + B K_k)\Sigma_k(A + B K_k)$ need not be symmetric or positive definite and differs from the true propagated covariance.
- **Formalization & counterexample**: Formalized with the corrected transpose in `Papers/arxiv_2303_17675/ModelBasedCovarianceSteering.lean`, with a controllable double-integrator counterexample witnessed in `Papers.arxiv_2303_17675.counterexample_eqB1b_missing_transpose`.

## Source & Attribution

- **Title**: *Data-Driven Covariance Steering Control Design*
- **Author(s)**: Joshua Pilipovsky, Panagiotis Tsiotras
- **Copyright**: Copyright © 2023 Joshua Pilipovsky, Panagiotis Tsiotras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17675 (`arXiv:2303.17675v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, problem reformulations, convex relaxations, equivalence theorems, and deterministic double-integrator benchmark constructions in `arXiv:2303.17675v1` (Sections II–VI and Appendices A–B), proved under standard Lean axioms. The randomized Monte Carlo simulation trials with exogenous Gaussian noise in Section VI (Figures 2–4 and Table I) are numerical simulation experiments and are not formalized as stochastic convergence theorems; the underlying double-integrator model, excitation trajectory, closed-form feasible controllers, strict terminal covariance inclusion $\tilde{\Sigma}_{10} \preceq \Sigma_f$ with $\tilde{\Sigma}_{10} \ne \Sigma_f$ (Figure 1), and relative cost error functional $\mathcal{E}_k$ (eq. (28)) are formalized in full.

## Module Structure

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections II–III | `Papers.arxiv_2303_17675.ProblemFormulation` | Discrete-time LTI system model, covariance steering specification ($\Sigma_i, \Sigma_f, R_k \succ 0$, $Q_k \succeq 0$), affine state-feedback policy $u_k = K_k(x_k - \mu_k) + v_k$, Gaussian law propagation, cost decoupling $J = J_\mu + J_\Sigma$, exact equivalence between Problem 1 and decoupled Problems 2a and 2b, and joint optimality witnesses. |
| Section IV & IV-A | `Papers.arxiv_2303_17675.DirectCovarianceSteering` | Block Hankel matrices (Definition 1), persistence of excitation (Definition 2), length necessity bound $T \ge (\sigma + 1)\ell - 1$ (Corollary 1), Willems' fundamental lemma (Lemma 1), Remark 3 counterexample, feedback gain parameterization via $G_k$, change of variables $S_k = G_k \Sigma_k$, Schur-complement LMI equivalence, convexity of the relaxed direct covariance SDP, optimal-value lower bound $\bar{J}_{\Sigma,\mathrm{direct}}^* \le J_\Sigma^*$, exactness under rank-one tightness, and closed-loop terminal covariance inclusion $\tilde{\Sigma}_N \preceq \Sigma_f$. |
| Section IV-B & Appendix A | `Papers.arxiv_2303_17675.IndirectMeanSteering` | Orthogonal nullspace projector $\Pi_{W_0} = I_T - W_0^\dagger W_0$, Moore–Penrose least-squares system identification $F = X_{1,T} W_0^\dagger = [F_v \ \ F_\mu] = [B \ \ A]$, Theorem 1 data-based mean dynamics, Frobenius-norm optimality and uniqueness, and equivalence between the indirect mean QP and Problem 2a. |
| Appendix B | `Papers.arxiv_2303_17675.ModelBasedCovarianceSteering` | Exact nonlinear reformulation of Problem 2b under $U_k = K_k \Sigma_k$, Schur-complement LMI equivalence, convexity of the relaxed model-based SDP, optimal-value lower bound, and joint optimality witnesses. |
| Section V | `Papers.arxiv_2303_17675.CertaintyEquivalenceAndRegularization` | Nullspace coset structure and optimality invariance of data-driven gains, certainty-equivalence direct SDP ($\Pi_{W_0} S_k = 0$), bi-level indirect SDP, unrelaxed equivalence with Problem 2b, strict relaxed gap witness, noiseless equivalence of direct, certainty-equivalence, and regularized ($\lambda > 0$) SDPs, and Frobenius-norm regularized direct SDP monotonicity and bounds. |
| Section VI | `Papers.arxiv_2303_17675.DoubleIntegratorBenchmark` | Discrete-time double integrator ($N = 10$, $T = 15$), controllability, persistence of excitation, exact system identification, closed-form feasible policies, strict terminal covariance inclusion $\tilde{\Sigma}_{10} \preceq \Sigma_f$ with $\tilde{\Sigma}_{10} \ne \Sigma_f$, and empirical relative cost error functional $\mathcal{E}_k$. |

## Shared Mathematical Foundations

General behavioral systems theory foundations used across Sections IV–VI are formalized in `PaperLib.Optimization.Control.WillemsFundamentalLemma`, including block Hankel matrices, persistence of excitation, Willems' fundamental lemma for controllable LTI systems, data-driven trajectory and feedback factorizations, and Moore–Penrose pseudoinverse system identification.
