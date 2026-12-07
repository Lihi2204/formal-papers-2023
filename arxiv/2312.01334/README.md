# Optimization Methods Rooting in Optimal Control (`arXiv:2312.01334v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Huanshui Zhang and Hongxia Wang, *Optimization Methods Rooting in Optimal Control* (`arXiv:2312.01334v3`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified while formalizing compiled results in `main.tex` (`arXiv:2312.01334v3`), along with compiling Lean counterexamples and sharp amended statements.

### 1. Control-Energy Scaling Factor in Lemma 1 (Eq. (5))

- **Source location**: Section 2, Eqs. (3)–(4) (`main.tex:120-122`) and Lemma 1, Eq. (5) (`main.tex:140-145`).
- **Note**: The OCP objective in Eq. (3) is written with unscaled quadratic control penalty $u_k^\top R u_k$:
  $$J(u) = \sum_{k=0}^N [f(x_k) + u_k^\top R u_k] + f(x_{N+1}), \qquad x_{k+1} = x_k + u_k.$$
  For a symmetric positive definite weight matrix $R$, differentiating $u_k \mapsto u_k^\top R u_k$ yields $2 R u_k$, so the stationarity condition $\nabla_{u_k} J = 0$ is
  $$2 R u_k + \sum_{i=k+1}^{N+1} f'(x_i) = 0 \iff u_k = -\frac{1}{2} R^{-1} \sum_{i=k+1}^{N+1} f'(x_i).$$
  Eq. (5) in Lemma 1 omits the factor $\frac{1}{2}$ (which cancels under the standard LQR normalization $\frac{1}{2} u_k^\top R u_k$).
- **Counterexample**: In [`BenchmarksAndErrata.lean`](Papers/arxiv_2312_01334/BenchmarksAndErrata.lean) (`lemma1_unscaled_counterexample`), take $n = 1$, $N = 0$, $R = I_1 \succ 0$, initial state $x_0 = 0$, and smooth linear objective $f(x) = \langle e_0, x \rangle$ with constant gradient $f'(x) = e_0$. The unscaled control $u^{\mathrm{paper}}_0 = -R^{-1} f'(x_1) = -e_0$ achieves cost $J = 0$, whereas $u^*_0 = -\frac{1}{2} e_0$ achieves strictly lower cost $J = -\frac{1}{4}$.
- **Amended formalization**: `ocpCost_optimalControl_necessary` proves $u_k = -\frac{1}{2} R^{-1} \sum_{i=k+1}^{N+1} \nabla f(x_i)$ for the unscaled objective in Eq. (3), while `ocpCostHalf_optimalControl_necessary` and `ocpCostHalf_optimalControl_sufficient` prove the exact formula Eq. (5) of Lemma 1 for the half-weighted objective `ocpCostHalf`.

### 2. Non-Asymptotic Pointwise Error Inequality in Theorem 2 (Eq. (27))

- **Source location**: Section 3, Theorem 2, Eqs. (27)–(28) (`main.tex:500-509`).
- **Note**: Theorem 2 states that under $f^{(2)}(x_*) > 0$ (with standing assumption $f'(x_*) = 0$), the iterates $x_{k+1} = \psi_k(x_k)$ of Algorithm 1 satisfy the non-asymptotic inequality (Eq. (27))
  $$|x_{k+1} - x_*| \le |\psi'_k(x_*)(x_k - x_*)| \le \left|\prod_{i=0}^k \psi'_i(x_*)(x_0 - x_*)\right|.$$
  Because $\psi_k(x_k) - \psi_k(x_*) = \psi'_k(x_*)(x_k - x_*) + \frac{1}{2}\psi^{(2)}_k(x_*)(x_k - x_*)^2 + o(|x_k - x_*|^2)$, the first inequality can fail at finite distance from $x_*$ whenever the higher-order Taylor remainder reinforces the linear term (i.e., when $|\psi'_k|$ is not maximized at $x_*$).
- **Counterexample**: In [`BenchmarksAndErrata.lean`](Papers/arxiv_2312_01334/BenchmarksAndErrata.lean) (`thm2_nonasymptotic_counterexample`), take the $C^\infty$ strictly convex objective $f(x) = \frac{1}{2} x^2 + x^4$ with $N = 0$, $R = 1 > 0$, critical point $x_* = 0$ ($f'(0) = 0$, $f^{(2)}(0) = 1 > 0$), and initial guess $x_0 = 1$. Then $\psi'_0(0) = \frac{1}{2}$ and $x_1 = \psi_0(1) = \frac{9}{14}$, giving
  $$|x_1 - x_*| = \frac{9}{14} > \frac{1}{2} = |\psi'_0(x_*)(x_0 - x_*)|.$$
- **Amended formalization**: `alg1Iter_error_bound_of_deriv_dom` proves the exact inequality Eq. (27) under the derivative domination bound $|\psi'_i(\xi)| \le \psi'_i(x_*)$ on $[x_* - |x_0 - x_*|, x_* + |x_0 - x_*|]$ (which holds globally for all strongly convex quadratic objectives in `alg1Iter_quadratic_exact_bound`), while `alg1Iter_asymptotic_error_bound` and `tendsto_alg1Iter_error_ratio` establish the unconditional asymptotic version for general twice-differentiable functions around $x_*$.

## Source & Attribution

- **Title**: *Optimization Methods Rooting in Optimal Control*
- **Author(s)**: Huanshui Zhang, Hongxia Wang
- **Copyright**: Copyright © 2023 Huanshui Zhang, Hongxia Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01334v3 (`arXiv:2312.01334v3`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical formulations, algorithm derivations, convergence theorems, and remarks in `main.tex` under standard Lean axioms:

- **Optimal Control Embedding (Section 2)**: Discrete-time integrator dynamics $x_{k+1} = x_k + u_k$ (Eq. (4)) on `EuclideanSpace ℝ (Fin n)` with positive definite control weight matrix $R$, finite-horizon cost functionals (`ocpCost` for Eq. (3) and half-weighted `ocpCostHalf`), $N = 0$ single-step degeneration (Remark 3), first-order necessary and (for convex objectives) sufficient feedback control laws (Lemma 1, Eq. (5)), and the implicit state-update relation (Eq. (6)).
- **Explicit Gain Recursion & Algorithm 1 (Section 3)**: Derivation of the coupled linearized recursion (Eqs. (7)–(8)) from first-order Taylor expansion of Eq. (6), the decoupled explicit recursion $\bar g_l(x)$ (Eqs. (9)–(10)), closed-form finite geometric series representations, Algorithm 1 (`alg1Iter`), recovery of Newton's method when $R = 0$ (Remark 4), and well-posedness at singular Hessian points $f^{(2)}(x) = 0$ when $R \neq 0$ (Remark 9).
- **Fixed-Gain Convergence & Second-Derivative Bound (Section 3)**: Backward-induction derivative formulas (Eqs. (15) and (23)), local linear convergence of $x_{k+1} = x_k - \bar g_0(x_k)$ (Eqs. (11)–(12)) with exact asymptotic contraction factor $q = (R / (R + f^{(2)}(x_*)))^{N+1}$ (Theorem 1), strict monotonicity in $R$ and $N$ and large-$N$ decay (Remarks 5 and 6), and the second-derivative formula (Eq. (25)) and Newton bound $|\phi^{(2)}(x_*)| < |f^{(3)}(x_*)/f^{(2)}(x_*)|$ (Remark 7).
- **Varying-Step Algorithm 1 Convergence (Section 3)**: Stage contraction rates $\psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{N - i + 1}$ (Eq. (28)), ordering across stages (Remark 8), triangular cumulative product rate $(R / (R + f^{(2)}(x_*)))^{(k+1)(2N - k + 2)/2}$, non-asymptotic error bounds under derivative domination (including quadratic objectives), and unconditional asymptotic error bounds and ratio limits (Theorem 2, Eqs. (27)–(28)).
- **Statement Discrepancies**: Two minor constant/asymptotic discrepancies in Lemma 1 (Eq. (5)) and Theorem 2 (Eq. (27)) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(6), Lemma 1, Remark 3) | [`OptimalControlFormulation.lean`](Papers/arxiv_2312_01334/OptimalControlFormulation.lean) | `ocpTrajectory`, `ocpCost`, `ocpCostHalf`, `ocpCost_optimalControl_necessary`, `ocpCostHalf_optimalControl_necessary`, `ocpCostHalf_optimalControl_sufficient`, `IsImplicitOcpTrajectory` |
| Section 3 (Eqs. (7)–(10), Alg. 1, Remarks 4 & 9) | [`ExplicitAlgorithm.lean`](Papers/arxiv_2312_01334/ExplicitAlgorithm.lean) | `coupledLinearizedGain`, `coupledLinearizedGain_of_taylor_implicit`, `explicitGain`, `explicitGain_eq_closed_form`, `fixedGainStep`, `alg1Step`, `alg1Iter`, `fixedGainStep_zero_weight`, `explicitGain_singular_hessian` |
| Section 3 (Theorem 1, Eqs. (11)–(25), Remarks 5–7) | [`FixedGainConvergence.lean`](Papers/arxiv_2312_01334/FixedGainConvergence.lean) | `hasDerivAt_explicitGain_at_crit`, `fixedGainRate`, `fixedGainRate_strictMono_weight`, `fixedGainRate_strictAnti_horizon`, `fixedGainIter_linear_convergence`, `secondDeriv_fixedGainStep_at_crit`, `abs_secondDeriv_fixedGainStep_lt_newton` |
| Section 3 (Theorem 2, Eqs. (26)–(28), Remark 8) | [`Algorithm1Convergence.lean`](Papers/arxiv_2312_01334/Algorithm1Convergence.lean) | `alg1StepRate`, `alg1StepRate_strictMono`, `prod_alg1StepRate`, `alg1Iter_error_bound_of_deriv_dom`, `alg1Iter_quadratic_exact_bound`, `alg1Iter_asymptotic_error_bound`, `tendsto_alg1Iter_error_ratio` |
| Benchmarks & Formalization Note Witnesses | [`BenchmarksAndErrata.lean`](Papers/arxiv_2312_01334/BenchmarksAndErrata.lean) | `cubicBenchmark_joint_witness`, `multidimQuadratic_ocp_witness`, `lemma1_unscaled_counterexample`, `thm2_nonasymptotic_counterexample` |
