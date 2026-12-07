# Operator-Difference Schemes on Non-Uniform Grids for Second-Order Evolutionary Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of P. N. Vabishchevich, *"Operator-difference schemes on non-uniform grids for second-order evolutionary equations"* (`arXiv:2303.00421v1`).

## Formalization Notes

The notes below record three minor statement, proof-step, and typographical discrepancies observed while formalizing P. N. Vabishchevich, *"Operator-difference schemes on non-uniform grids for second-order evolutionary equations"* (`arXiv:2303.00421v1`, `nonunifrm.tex`), together with compiling Lean 4 counterexamples under the paper's standing assumptions and the amended statements proved under standard Lean axioms.

---

### 1. Fixed Time-Step Index in Eq. (4.3) (Section 4, Theorem 2)

- **Source location**: `nonunifrm.tex`, `arXiv:2303.00421v1`, Section 4, Theorem `\ref{t-2}`, Eq. `\eqref{4.3}` (line 385):
  ```latex
  \|\bm y^{n+1}\|_{\bm B} \leq \|\bm u_0\|_{\bm B} + \sum_{k=0}^{n}\tau_{n+1} \|\bm f^{k+\sigma}\|_{\bm B^{-1}} , \quad n = 0,1,\ldots .
  ```
- **Note**: Inside the summation over $k = 0, \dots, n$, the time step is printed with the fixed outer index $\tau_{n+1}$ rather than the $k$-th step $\tau_{k+1}$ (whereas the componentwise stability estimate in Eq. `\eqref{4.8}` on line 421 prints the intended $\sum_{k=0}^{n} \tau_{k+1} \|f^{k+\sigma}\|_{A^{-1}}$). When $\tau_1 > \tau_2$ and the forcing $\bm f^{k+\sigma}$ is nonzero at $k = 0$ and zero for $k \ge 1$, the bound with fixed $\tau_{n+1} = \tau_2$ underestimates the norm accumulated during the first step of length $\tau_1$.
- **Lean counterexample**: `Papers.arxiv_2303_00421.vectorTwoLevel_fixedStepSum_counterexample` in [`NonuniformSchemes.lean`](Papers/arxiv_2303_00421/NonuniformSchemes.lean), taking $H = \mathbb{R}$, $A = B = C = I$ ($\nu_A = \nu_B = \nu_C = 1 > 0$), $\bm B = \mathrm{diag}(C, A^{-1})$, $\bm A = \begin{pmatrix} B & -I \\ I & 0 \end{pmatrix}$, $\sigma = 1/2$, $\tau_1 = 4$, $\tau_2 = 1/5$, $u_0 = v_0 = 0$, $f^{1/2} = 1$, and $f^{k+1/2} = 0$ for $k \ge 1$, where $\|\bm y^2\|_{\bm B} = \sqrt{(136/111)^2 + (164/111)^2} > 1/5 = \|\bm u_0\|_{\bm B} + \sum_{k=0}^1 \tau_2 \|\bm f^{k+1/2}\|_{\bm B^{-1}}$.
- **Formalized statement**: `Papers.arxiv_2303_00421.vectorTwoLevel_stability` in [`NonuniformSchemes.lean`](Papers/arxiv_2303_00421/NonuniformSchemes.lean) proves the a priori bound with $\sum_{k=0}^n \tau_{k+1} \|\bm f^{k+\sigma}\|_{\bm B^{-1}}$.

---

### 2. Omitted Norm-Growth Condition in the Intermediate Inequality of Theorem 2

- **Source location**: `nonunifrm.tex`, `arXiv:2303.00421v1`, Section 4, proof of Theorem `\ref{t-2}`, lines 397–398:
  ```latex
  \big (\bm B (\bm y^{n+1} - \bm y^{n}), y^{n+\sigma} \big ) \geq
  \big (\|\bm y^{n+1}\|_{\bm B} - \|\bm y^{n}\|_{\bm B} \big ) \|\bm y^{n+\sigma}\|_{\bm B} .
  ```
- **Note**: At $\sigma = 1/2$ and self-adjoint $\bm B > 0$, polarization gives
  $$
  \big(\bm B (\bm y^{n+1} - \bm y^n), \bm y^{n+1/2}\big)
  = \frac{1}{2}\big(\|\bm y^{n+1}\|_{\bm B}^2 - \|\bm y^n\|_{\bm B}^2\big)
  = \frac{\|\bm y^{n+1}\|_{\bm B} + \|\bm y^n\|_{\bm B}}{2}\big(\|\bm y^{n+1}\|_{\bm B} - \|\bm y^n\|_{\bm B}\big),
  $$
  while by the triangle inequality $\|\bm y^{n+1/2}\|_{\bm B} \le \frac{1}{2}\big(\|\bm y^{n+1}\|_{\bm B} + \|\bm y^n\|_{\bm B}\big)$. When $\|\bm y^{n+1}\|_{\bm B} \ge \|\bm y^n\|_{\bm B}$, the nonnegativity of $\|\bm y^{n+1}\|_{\bm B} - \|\bm y^n\|_{\bm B}$ preserves the inequality; however, when $\|\bm y^{n+1}\|_{\bm B} < \|\bm y^n\|_{\bm B}$ and $\|\bm y^{n+1/2}\|_{\bm B} < \frac{1}{2}(\|\bm y^{n+1}\|_{\bm B} + \|\bm y^n\|_{\bm B})$, multiplying by the negative difference $\|\bm y^{n+1}\|_{\bm B} - \|\bm y^n\|_{\bm B} < 0$ reverses the inequality. Note that the resulting one-step estimate $\|\bm y^{n+1}\|_{\bm B} \le \|\bm y^n\|_{\bm B} + \tau_{n+1} \|\bm f^{n+\sigma}\|_{\bm B^{-1}}$ (line 402) holds unconditionally because the case $\|\bm y^{n+1}\|_{\bm B} \le \|\bm y^n\|_{\bm B}$ follows directly from $\tau_{n+1} \|\bm f^{n+\sigma}\|_{\bm B^{-1}} \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2303_00421.vectorTwoLevel_inner_sub_counterexample` in [`BiParabolicExperiment.lean`](Papers/arxiv_2303_00421/BiParabolicExperiment.lean), taking $H = \mathbb{R}$, $A = B = C = I$ ($\nu_A = \nu_B = \nu_C = 1 > 0$), $\bm B = \mathrm{diag}(C, A^{-1})$, $\bm A = \begin{pmatrix} B & -I \\ I & 0 \end{pmatrix}$, $\sigma = 1/2$, $\tau_1 = 2$, $u_0 = 0$, $v_0 = -2$, and $f^{1/2} = 3/2$, so $\bm y^0 = (0, -2)$ and $\bm y^1 = (-1/3, 4/3)$ solve Eq. `\eqref{4.1}`--`\eqref{4.2}` while $(\bm B(\bm y^1 - \bm y^0), \bm y^{1/2}) = -19/18 < (\sqrt{85} - 6\sqrt{5})/18 = (\|\bm y^1\|_{\bm B} - \|\bm y^0\|_{\bm B}) \|\bm y^{1/2}\|_{\bm B}$.
- **Amended statements**: `Papers.arxiv_2303_00421.inner_sub_twoLevelWeight_ge_of_norm_le` proves the lower bound under the explicit hypothesis $\|\bm y^n\|_{\bm B} \le \|\bm y^{n+1}\|_{\bm B}$, and `Papers.arxiv_2303_00421.vectorTwoLevel_step_estimate` establishes the full one-step estimate unconditionally via case analysis on $\|\bm y^{n+1}\|_{\bm B} \le \|\bm y^n\|_{\bm B}$ vs. $\|\bm y^n\|_{\bm B} < \|\bm y^{n+1}\|_{\bm B}$ in [`NonuniformSchemes.lean`](Papers/arxiv_2303_00421/NonuniformSchemes.lean).

---

### 3. Unclosed Parenthesis in the Exact Solution Formula Eq. (5.3) (Section 5)

- **Source location**: `nonunifrm.tex`, `arXiv:2303.00421v1`, Section 5, Eq. `\eqref{5.3}` (line 530):
  ```latex
  u(t) = \Big ( I + \alpha \Big (1 - \exp \Big (- \frac{t}{\alpha}\Big ) D \Big ) \exp (- D t) u_0 .
  ```
- **Typographical grouping discrepancy**: The second `\Big (` opening `(1 - \exp(-t/\alpha)` is not closed before `D`, so literally grouped as $(I + \alpha(I - \exp(-t/\alpha) D))\exp(-Dt)u_0$ it evaluates at $t = 0$ to $(I + \alpha(I - D)) u_0$, violating the initial condition $u(0) = u_0$ of Eq. `\eqref{5.2}` whenever $\alpha \ne 0$ and $D u_0 \ne u_0$. With the closing parenthesis placed after $\exp(-t/\alpha)$,
  $$
  u(t) = \Big( I + \alpha \Big(1 - \exp\Big(-\frac{t}{\alpha}\Big)\Big) D \Big) \exp(-D t) u_0,
  $$
  the expression satisfies both the bi-parabolic equation Eq. `\eqref{5.1}` and both initial conditions $u(0) = u_0$, $u'(0) = 0$ of Eq. `\eqref{5.2}`.
- **Lean counterexample**: `Papers.arxiv_2303_00421.biParabolic_unparenthesized_exp_counterexample` in [`BiParabolicExperiment.lean`](Papers/arxiv_2303_00421/BiParabolicExperiment.lean), taking $H = \mathbb{R}$, $D = 2I$ ($\nu_D = 2 > 0$), $\alpha = 1 > 0$, and $u_0 = 1$, where the literal unparenthesized grouping gives $0 \ne 1$ at $t = 0$.
- **Amended statements**: `Papers.arxiv_2303_00421.biParabolicSol_factored_eq` and `Papers.arxiv_2303_00421.biParabolicSol_isSecondOrderEvolutionSol` in [`BiParabolicExperiment.lean`](Papers/arxiv_2303_00421/BiParabolicExperiment.lean) formalize the parenthesized formula and prove that it satisfies Eq. `\eqref{5.1}` and Eq. `\eqref{5.2}` for all $\alpha \ne 0$ and $t \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Operator-difference schemes on non-uniform grids for second-order evolutionary equations*
- **Author(s)**: P. N. Vabishchevich
- **Copyright**: Copyright © 2023 P. N. Vabishchevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00421 (`arXiv:2303.00421v1`, submitted 2023-03-01); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical definition, operator-induced energy norm identity, continuous and discrete a priori stability theorem, truncation-error / approximation-order estimate, first-order block-operator reformulation, unique solvability theorem, variable-weight three-level elimination, midpoint approximation estimate, and bi-parabolic spatial-temporal model construction in Sections 2–5 of `nonunifrm.tex` (`arXiv:2303.00421v1`, including Theorems 1 and 2 and Remarks 1–3) is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

- **Test problem & grid diagnostics (Section 5)**: Formalizes the bi-parabolic operator triplet $(C, B, A) = (\alpha I, I + 2\alpha D, D + \alpha D^2)$, the exact operator-exponential solution of Eqs. (5.1)–(5.3), the factored Crank–Nicolson step operator $R = (pD + I)(\alpha p D + (p + \alpha)I)$ and its monic two-stage $(D + cI)$ inversion at $p = \tau_{n+1}/2$, the one-dimensional finite-difference Dirichlet Laplacian on `NumericalAnalysis.DiscreteL2Space`, the piecewise-linear initial profile, the discrete $L_2(\omega)$ error norm identity, the random non-uniform grid step bounds with maximal ratio $5/3$ at $q = 1/2$, and concrete two-node stability and undamped (`B = 0`, Remark 3) nonzero-forcing witnesses. Section 5's empirical numerical-simulation plots (Figures 1–6, not included in the arXiv source tarball) are numerical illustrations rather than mathematical theorems; all underlying mathematical formulas and bounds in Section 5 are formally verified.
- **Formalization notes**: Three minor discrepancies in `arXiv:2303.00421v1` (fixed time-step index $\tau_{n+1}$ inside the sum of Eq. (4.3), omitted norm-growth condition in the intermediate proof inequality on lines 397–398, and an unclosed parenthesis in Eq. (5.3)) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure & Source Mapping

| Source Section | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Foundational Hilbert-space norms & weights | [`EnergyNorms.lean`](Papers/arxiv_2303_00421/EnergyNorms.lean) | Strict positivity and inverse calculus for self-adjoint uniformly coercive operators (`isStrictlyPositive_of_coercive`, `ringInverse_isStrictlyPositive_of_coercive`), energy polarization (`inner_sub_add_eq_deformedNorm_sq_sub`), dual Cauchy–Schwarz and Young estimates (`abs_inner_le_ringInverse_deformedNorm_mul`, `inner_le_young_deformedNorm`), time derivatives of energy norms (`hasDerivWithinAt_deformedNorm_sq`), and scheme weights (`twoLevelWeight`, `threeLevelWeight`, `shiftedThreeLevelOp`, `shiftedThreeLevelOp_quarter`). |
| Section 2 (`\label{sec:2}`, Eqs. 2.1–2.10, Theorem 1, Remark 1) | [`UniformThreeLevel.lean`](Papers/arxiv_2303_00421/UniformThreeLevel.lean) | Second-order Cauchy problem `IsSecondOrderEvolutionSol`, energy identity `secondOrder_energy_deriv`, continuous a priori bound `secondOrder_apriori_estimate`, uniform three-level scheme `IsUniformThreeLevelSol`, shifted-operator and difference forms (`uniformThreeLevel_shifted_eq`, `uniformThreeLevel_diff_eq`), one-step bound `uniformThreeLevel_step_estimate`, unconditional stability `uniformThreeLevel_stability` for $\sigma \ge 1/4$, and unique solvability `existsUnique_uniformThreeLevelSol`. |
| Section 3 (`\label{sec:3}`, Eqs. 3.1–3.8, Remarks 2–3) | [`FirstOrderSystem.lean`](Papers/arxiv_2303_00421/FirstOrderSystem.lean) | Auxiliary variable $v = C u' + B u$, coupled first-order system `IsFirstOrderSystemSol` and equivalence `secondOrder_iff_firstOrderSystem`, direct multiplier identity `secondOrder_auxMultiplier_energy_deriv`, block operators `blockDiagOp`, `blockStateOp`, `blockForcing` on `WithLp 2 (H × H)`, block evolution equivalence `firstOrderSystem_iff_blockEvolution`, block positivity `isStrictlyPositive_blockDiagOp`, skew-symmetric nonnegativity `inner_blockStateOp_self_nonneg` (including $\nu_B = 0$), and continuous energy estimates (`blockEvolution_apriori_estimate`, `firstOrderSystem_apriori_estimate`, `secondOrder_firstOrderEnergy_estimate`). |
| Section 4 (`\label{sec:4}`, Eqs. 4.1–4.14, Theorem 2) | [`NonuniformSchemes.lean`](Papers/arxiv_2303_00421/NonuniformSchemes.lean) | Non-uniform grid `gridTime`, vector two-level scheme `IsVectorTwoLevelSol`, repaired unconditional stability `vectorTwoLevel_stability` for $\sigma \ge 1/2$ and counterexample `vectorTwoLevel_fixedStepSum_counterexample` to fixed $\tau_{n+1}$ in Eq. (4.3), componentwise scheme `IsComponentTwoLevelSol` and stability `componentTwoLevel_stability`, eliminated step operator `twoLevelStepOp` and unique solvability `existsUnique_componentTwoLevelSol`, comparison with uniform three-level schemes (`twoLevelStepOp_half_eq_uniformThreeLevel_quarter`), elimination of $w$ to the non-uniform three-level scheme `IsNonuniformThreeLevelEq` with variable weight `nonuniformWeight` ($\overline{\sigma}_{n+1} = \tau_{n+1}/(\tau_n + \tau_{n+1})$), stability `nonuniformThreeLevel_stability`, midpoint time identity `nonuniformWeight_midpoint_time`, and second-order approximation bound `nonuniformWeight_second_order_approx`. |
| Section 5 (`\label{sec:5}`, Eqs. 5.1–5.3 & model problem) | [`BiParabolicExperiment.lean`](Papers/arxiv_2303_00421/BiParabolicExperiment.lean) | Bi-parabolic operators `biParabolicC`, `biParabolicB`, `biParabolicA` and coercivity bounds, repaired exact operator-exponential solution `biParabolicSol` and verification `biParabolicSol_isSecondOrderEvolutionSol`, factored step operator identity `biParabolicStepOp_half_factorization` at $\sigma = 1/2$, 1D finite-difference Dirichlet Laplacian `dirichletLaplacian1DCLM` on `DiscreteL2Space` with stencil identity `dirichletLaplacian1DCLM_apply_eq_stencil`, DST-I coercivity `inner_dirichletLaplacian1DCLM_ge`, weighted $L_2(\omega)$ error norm `norm_sub_eq_gridL2Error`, random step bounds `randomTimeStep_bounds`, concrete two-node stability witness `biParabolic_finTwo_nonuniform_stability`, and counterexamples `vectorTwoLevel_inner_sub_counterexample` and `biParabolic_unparenthesized_exp_counterexample`. |
| Sections 2–5 (approximation order, uniqueness, two-stage solve & undamped witness) | [`ApproximationOrder.lean`](Papers/arxiv_2303_00421/ApproximationOrder.lean) | Second-order truncation error of the uniform three-level scheme (`uniformThreeLevel_truncation_error`), first- and second-order truncation error of weighted and Crank–Nicolson two-level schemes (`vectorTwoLevel_first_order_truncation_error`, `vectorTwoLevel_crankNicolson_second_order_truncation_error`), Hilbert-space non-uniform midpoint approximation (`nonuniformWeight_second_order_approx_hilbert`), uniqueness of the reconstructed auxiliary sequence (`nonuniformThreeLevel_existsUnique_twoLevel`), monic $(D + cI)$ two-stage step-operator inversion (`biParabolicStepOp_half_monic_factorization`, `biParabolicStepOp_twoStage_solve`), and undamped (`B = 0`, Remark 3) nonzero-forcing and smooth truncation witnesses (`undamped_nonzeroForcing_witness`). |
