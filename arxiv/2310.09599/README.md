# Formalization of `arXiv:2310.09599`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the variable-step BDF2 fourth-order compact two-grid finite difference analysis for 2D semilinear parabolic equations from Bingyin Zhang and Hongfei Fu, *An efficient two-grid fourth-order compact difference scheme with variable-step BDF2 method for the semilinear parabolic equation* (`arXiv:2310.09599`, DOI: `10.1051/m2an/2024008`).

## Source & Attribution

- **Title**: *An efficient two-grid fourth-order compact difference scheme with variable-step BDF2 method for the semilinear parabolic equation*
- **Author(s)**: Bingyin Zhang, Hongfei Fu
- **Copyright**: Copyright © 2023 Bingyin Zhang, Hongfei Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.09599 (`arXiv:2310.09599v1`); DOI: https://doi.org/10.1051/m2an/2024008; Published (math.NA, DOI 10.1051/m2an/2024008)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theoretical results in Sections 1–5 (variable-step BDF2 DOC kernels and discrete Grönwall lemma, compact spatial difference operators, piecewise bi-cubic Lagrange interpolation stability and error bounds, Dirichlet single-grid nonlinear compact scheme, Dirichlet two-grid linearized compact scheme, and periodic two-grid compact scheme) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section 6 of the paper presents empirical numerical experiments (accuracy/convergence tables, CPU-time comparisons, and adaptive time-stepping simulations for Allen–Cahn and Fisher equations) and contains no additional mathematical theorems.
- Three minor, repairable discrepancies in the source preprint (boundary and aspect-ratio conditions in `lem:inverse`, an intermediate proof coefficient in `lemp:Lagrange_bounds_Inf`, and local vs. global uniqueness of the un-truncated nonlinear coarse/single-grid schemes) and the formalization's classical regularity and sign conventions are documented in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2310_09599`)

- [`GridOps.lean`](Papers/arxiv_2310_09599/GridOps.lean) — 2D spatial grids, grid step sizes, Dirichlet (`\mathcal{V}_\kappa^0`) and periodic (`\mathcal{V}_{\kappa,p}`) grid spaces, fourth-order compact averaging operators `\mathcal{A}_x`, `\mathcal{A}_y`, `\mathcal{A}_\kappa`, compact discrete Laplacian `\Lambda_\kappa`, discrete `L^2`/`L^\infty` inner products and norms, symmetry/self-adjointness identities, and isometric bridges to `NumericalAnalysis.DiscreteL2Space`.
- [`GridNorms.lean`](Papers/arxiv_2310_09599/GridNorms.lean) — Bilinear Cauchy–Schwarz and triangle inequalities, algebraic properties of discrete interior, periodic, maximum, and trapezoidal norms, and the compact-average bound `\|\mathcal{A}_\kappa w\|_\kappa \le \interleave w \interleave_\kappa`.
- [`GridSpectral.lean`](Papers/arxiv_2310_09599/GridSpectral.lean) — Compact norm equivalence (`compact_norm_equiv`, `compact_norm_equiv_periodic`), DOC-weighted Laplacian positivity, sharp inverse inequalities (`inverse_ineq_zeroBoundary`, `inverse_ineq_periodic`), and counterexamples (`lem_inverse_counterexample_boundary`, `lem_inverse_counterexample_aspect_ratio`).
- [`LagrangeInterp.lean`](Papers/arxiv_2310_09599/LagrangeInterp.lean) — 1D cubic and 2D piecewise bi-cubic Lagrange interpolation `\Pi_H`, basis bounds (`cubicBasis1D_bounds`), `L^2` and `L^\infty` stability (`lagrange_bounds_L2`, `lagrange_bounds_L2_periodic`, `lagrange_bounds_Inf_zeroBoundary`, `lagrange_bounds_Inf_periodic`), fourth-order interpolation error (`cubic_interp_error_inf`, `cubic_interp_error_L2`, `cubic_interp_error_L2_periodic`), and proof-step counterexample (`lemp_lagrange_inf_proof_step_counterexample`).
- [`TruncationError.lean`](Papers/arxiv_2310_09599/TruncationError.lean) — Locally `C^2` reaction bounds (`HasLocalC2Bound`), globally Lipschitz smooth-cutoff nonlinearity `\bar{f}` (`cutoffFun`), Taylor linearization remainder (`taylor_linear_remainder_le`), exact PDE regularity (`IsRegularSolution`, `IsPeriodicRegularSolution`), and temporal/spatial truncation error bounds (`truncErr_normH_*`, `truncErrPer_normPer_*`).
- [`NonlinearScheme.lean`](Papers/arxiv_2310_09599/NonlinearScheme.lean) — Section 3 Dirichlet single-grid nonlinear compact BDF2 scheme (`IsDirichletNonlinearSol`, `IsDirichletAuxSol`), Browder fixed-point solvability (`thm_non_solva`), uniqueness (`thm_non_unique`), auxiliary and original `O(\tau^2 + h^4)` error estimates (`thm_conver_non`, `thm_conver_non_new`, `thm_conver_non_new_asymptotic`), and global nonuniqueness witness (`dirichlet_nonlinear_global_nonuniqueness`).
- [`TwoGridInterp.lean`](Papers/arxiv_2310_09599/TwoGridInterp.lean) — Section 4 Step 1 coarse-grid nonlinear convergence (`thm_conver_coarse`), fine-grid Newton-linearized scheme definitions (`dirichletNewtonF`, `IsDirichletFineSol`), coarse-to-fine bi-cubic interpolation bounds (`cor_inter_err_L2`, `cor_inter_err_inf_sharp`, `cor_inter_err`), sharpened inhomogeneous-BC interpolation helpers, and fallback remark (`rem_cubic_solution_fallback`).
- [`TwoGridScheme.lean`](Papers/arxiv_2310_09599/TwoGridScheme.lean) — Section 4 Step 2 fine-grid unique solvability (`dirichlet_fine_unique_solva`) and `O(\tau^2 + h^4 + H^7)` convergence (`thm_conver_fine`, `thm_conver_fine_wellposed`, `thm_conver_fine_asymptotic`) for general Dirichlet boundary conditions.
- [`PeriodicCoarse.lean`](Papers/arxiv_2310_09599/PeriodicCoarse.lean) — Section 5 periodic single-grid/coarse-grid nonlinear compact BDF2 scheme (`IsPeriodicNonlinearSol`, `IsPeriodicAuxSol`), fine-grid periodic Newton scheme definitions (`periodicNewtonF`, `IsPeriodicFineSol`), solvability, uniqueness, `O(\tau^2 + H^4)` convergence (`periodic_coarse_conver`), and global nonuniqueness witness (`periodic_nonlinear_global_nonuniqueness`).
- [`PeriodicScheme.lean`](Papers/arxiv_2310_09599/PeriodicScheme.lean) — Section 5 periodic two-grid interpolation error (`periodic_interp_err`), fine-grid unique solvability (`periodic_fine_unique_solva`), and main periodic convergence theorem (`thmp_conver_non`).
- [`NonVacuity.lean`](Papers/arxiv_2310_09599/NonVacuity.lean) — Explicit non-degenerate Allen–Cahn witness (`u(x,y,s) = 10^{-9}\sin(s)\sin(2\pi x)\sin(2\pi y)`, `f(w) = w - w^3`, nonuniform steps `\tau_1 = 1/3000`, `\tau_2 = 2/3000`, coarse `4\times 4`, fine `8\times 8`) jointly satisfying all hypotheses of `thm_conver_fine_wellposed` (`allenCahn_nonvacuity_dirichlet`) and `thmp_conver_non` (`allenCahn_nonvacuity_periodic`).

### Reusable Library Module (`PaperLib`)

- `PaperLib.NumericalAnalysis.TimeIntegration.Multistep.VariableBDF2` — Variable-step BDF2 kernels `b_{n-k}^{(n)}`, discrete orthogonal convolution (DOC) kernels `\theta_{n-k}^{(n)}`, orthogonality identity, positivity and row/column sum bounds (`lem:DOC_estimate`), positive-semidefiniteness for step ratios `0 < r_k < 4.8645` (`lem:DOC_PD`), variable-step discrete Grönwall lemma (`lem:Gronwall`), and BDF1/BDF2 temporal truncation error bounds.

## Paper-to-Lean Correspondence

| Paper Reference (`HOC.TG.VariableBDF2.tex`) | Lean Declaration |
|---|---|
| Lemma `lem:cpmpact1` | `Papers.arxiv_2310_09599.compact_norm_equiv` |
| Lemma `lem:inverse` (repaired) | `Papers.arxiv_2310_09599.inverse_ineq_zeroBoundary`, `inverse_ineq_periodic` |
| Lemma `lem:basis_bounds` | `Papers.arxiv_2310_09599.cubicBasis1D_bounds` |
| Lemma `lem:Lagrange_bounds_L2` | `Papers.arxiv_2310_09599.lagrange_bounds_L2` |
| Lemma `lem:Lagrange_bounds_Inf` | `Papers.arxiv_2310_09599.lagrange_bounds_Inf_zeroBoundary` |
| Lemma `lem:cubic_error` | `Papers.arxiv_2310_09599.cubic_interp_error_inf`, `cubic_interp_error_L2` |
| Lemma `lem:DOC_PD` | `NumericalAnalysis.VariableBDF2.docKernel_posSemidef` |
| Lemma `lem:DOC_estimate` | `NumericalAnalysis.VariableBDF2.docKernel_pos`, `sum_docKernel_row`, `sum_docKernel_col_le` |
| Lemma `lem:Gronwall` | `NumericalAnalysis.VariableBDF2.variableStep_discrete_gronwall` |
| Theorem `thm:Non_solva` | `Papers.arxiv_2310_09599.thm_non_solva` |
| Theorem `thm:Non_unique` | `Papers.arxiv_2310_09599.thm_non_unique` |
| Theorem `thm:Conver_Non` | `Papers.arxiv_2310_09599.thm_conver_non` |
| Theorem `thm:Conver_Non_New` | `Papers.arxiv_2310_09599.thm_conver_non_new`, `thm_conver_non_new_asymptotic` |
| Theorem `thm:Conver_Coarse` | `Papers.arxiv_2310_09599.thm_conver_coarse` |
| Corollary `cor:Inter_err` | `Papers.arxiv_2310_09599.cor_inter_err_L2`, `cor_inter_err_inf_sharp`, `cor_inter_err` |
| Remark `rem:cubic_solution` | `Papers.arxiv_2310_09599.rem_cubic_solution_fallback` |
| Theorem `thm:Conver_Fine` | `Papers.arxiv_2310_09599.thm_conver_fine`, `thm_conver_fine_wellposed`, `thm_conver_fine_asymptotic` |
| Lemma `lemp:cpmpact1` | `Papers.arxiv_2310_09599.compact_norm_equiv_periodic` |
| Lemma `lemp:Lagrange_bounds_L2` | `Papers.arxiv_2310_09599.lagrange_bounds_L2_periodic` |
| Lemma `lemp:Lagrange_bounds_Inf` | `Papers.arxiv_2310_09599.lagrange_bounds_Inf_periodic` |
| Theorem `thmp:Conver_Non` | `Papers.arxiv_2310_09599.thmp_conver_non` |

## Formalization Notes

All items below refer to the compiled LaTeX source `HOC.TG.VariableBDF2.tex` of `arXiv:2310.09599` (Bingyin Zhang and Hongfei Fu, *An efficient two-grid fourth-order compact difference scheme with variable-step BDF2 method for the semilinear parabolic equation*, DOI `10.1051/m2an/2024008`). Items 1–3 document minor, repairable source discrepancies whose counterexamples and sharp repairs are proved under standard Lean axioms; items 4–5 document the formalization's classical regularity, quantitative smallness, and residual sign conventions.

---

### 1. Missing boundary and aspect-ratio hypotheses in Lemma `lem:inverse`

- **Location**: `HOC.TG.VariableBDF2.tex:213`.
- **Source statement**: For any $w \in \mathcal{V}_\kappa$, there exists a positive constant $C_0$, independent of $\kappa$, such that $\|w\|_{\kappa,\infty} \le C_0 \kappa^{-1} \|w\|_\kappa$, where $\kappa = \max\{\kappa_x, \kappa_y\}$ and $\|w\|_\kappa$ sums only over interior grid nodes $\omega_\kappa$.
- **Discrepancy**: As stated on the full grid space $\mathcal{V}_\kappa$ without a boundary condition or mesh aspect-ratio bound, the inequality fails for two independent reasons:
  1. *Boundary nodes*: The discrete $L^2$ norm $\|w\|_\kappa$ omits boundary nodes $\partial\omega_\kappa$, whereas $\|w\|_{\kappa,\infty}$ takes the maximum over all nodes $\bar\omega_\kappa$. Any grid function vanishing on $\omega_\kappa$ and taking the value $1$ at $(0,0)$ has $\|w\|_\kappa = 0$ and $\|w\|_{\kappa,\infty} = 1$.
  2. *Mesh anisotropy*: Even for $w \in \mathcal{V}_\kappa^0$ (vanishing on the boundary), the exact inverse inequality is $\|w\|_{\kappa,\infty} \le (\kappa_x \kappa_y)^{-1/2} \|w\|_\kappa$. If $\kappa_x / \kappa_y \to \infty$, then $\kappa^{-1} = \kappa_x^{-1}$ is arbitrarily smaller than $(\kappa_x \kappa_y)^{-1/2}$, so no constant $C_0$ independent of $(\kappa_x, \kappa_y)$ exists.
- **Formalized counterexamples**:
  - `Papers.arxiv_2310_09599.lem_inverse_counterexample_boundary` ([`GridSpectral.lean`](Papers/arxiv_2310_09599/GridSpectral.lean))
  - `Papers.arxiv_2310_09599.lem_inverse_counterexample_aspect_ratio` ([`GridSpectral.lean`](Papers/arxiv_2310_09599/GridSpectral.lean))
- **Repair**: Restrict to $w \in \mathcal{V}_\kappa^0$ (Dirichlet) or $w \in \mathcal{V}_{\kappa,p}$ (periodic) and assume a quasi-uniform mesh aspect-ratio bound $\kappa / \min\{\kappa_x, \kappa_y\} \le \rho$, yielding the exact constant $C_0 = \sqrt{\rho}$:
  - `Papers.arxiv_2310_09599.inverse_ineq_zeroBoundary_exact`, `inverse_ineq_zeroBoundary` ([`GridSpectral.lean`](Papers/arxiv_2310_09599/GridSpectral.lean))
  - `Papers.arxiv_2310_09599.inverse_ineq_periodic_exact`, `inverse_ineq_periodic` ([`GridSpectral.lean`](Papers/arxiv_2310_09599/GridSpectral.lean))
  - All downstream Dirichlet and periodic theorems carry this explicit aspect-ratio bound $\rho$.

---

### 2. Incorrect intermediate coefficient in the proof of Lemma `lemp:Lagrange_bounds_Inf`

- **Location**: `HOC.TG.VariableBDF2.tex:1121–1126` (proof of Lemma `lemp:Lagrange_bounds_Inf`).
- **Source statement**: While the lemma statement $\|\Pi_H w\|_{h,\infty} \le C_4 \|w\|_{H,\infty}$ with $C_4 = \left(\frac{54 + 2\sqrt{3}}{27}\right)^2$ is **true**, the intermediate inequality in the proof for $1 \le j^* \le M_y$ writes
  $$\|\Pi_H w\|_{h,\infty} \le \frac{7\sqrt{7}+10}{27}|\xi_{i^*,1}| + \frac{7\sqrt{7}-10}{27}|\xi_{i^*,2}| + \frac{\sqrt{3}}{27}|\xi_{i^*,3}| + \frac{\sqrt{3}}{27}|\xi_{i^*,N_y^H}|.$$
- **Discrepancy**: For $y \in (y_0^H, y_1^H]$ ($1 \le j^* \le M_y$), the boundary basis function $\phi^y_{0,0}(y)$ attached to $\xi_{i^*,0} = \xi_{i^*,N_y^H}$ is bounded on $[y_0^H, y_1^H]$ by $1$, not $\frac{\sqrt{3}}{27}$ (the paper accidentally applies the interior-interval bound $\frac{\sqrt{3}}{27}$ from $1 \le i \le N_y^H - 2$). At the interior midpoint $y = H/2 \in (y_0^H, y_1^H)$ (hit by $j^* = M_y / 2$ for every even $M_y \ge 2$), $|\phi^y_{0,0}(H/2)| = \frac{5}{16} > \frac{\sqrt{3}}{27}$. Moreover, replacing $\frac{\sqrt{3}}{27}$ by the true termwise maximum $1$ for $\phi^y_{0,0}$ makes the sum of the four termwise maxima $1 + \frac{7\sqrt{7}+10}{27} + \frac{7\sqrt{7}-10}{27} + \frac{\sqrt{3}}{27}$ strictly exceed $\frac{54 + 2\sqrt{3}}{27}$, so the lemma cannot be recovered by summing termwise maxima from Lemma `lem:basis_bounds`.
- **Formalized counterexample**:
  - `Papers.arxiv_2310_09599.lemp_lagrange_inf_proof_step_counterexample` ([`LagrangeInterp.lean`](Papers/arxiv_2310_09599/LagrangeInterp.lean)) proves that for every $H > 0$, at the interior midpoint $y = H/2$, $|\phi^y_{0,0}(H/2)| = |\text{refBasis}_0(1/2)| = \frac{5}{16} > \frac{\sqrt{3}}{27}$, and that $\frac{54 + 2\sqrt{3}}{27} < 1 + \frac{7\sqrt{7}+10}{27} + \frac{7\sqrt{7}-10}{27} + \frac{\sqrt{3}}{27}$.
- **Repair**: The lemma statement itself holds without modification via the sharp pointwise Lebesgue-function bound $\sum_{s=0}^3 |\phi^y_{0,s}(y)| \le \frac{7}{4} < \frac{54 + 2\sqrt{3}}{27}$ on $[0, 3H]$ (`lebesgue_refBasis_le_seven_fourths`), formalized in:
  - `Papers.arxiv_2310_09599.lagrange_bounds_Inf_periodic` ([`LagrangeInterp.lean`](Papers/arxiv_2310_09599/LagrangeInterp.lean)).

---

### 3. Local versus global uniqueness of the un-truncated nonlinear schemes

- **Location**: `HOC.TG.VariableBDF2.tex:850`, `HOC.TG.VariableBDF2.tex:884`, and `HOC.TG.VariableBDF2.tex:1157`.
- **Source statement**: After proving unique solvability and convergence for the cut-off auxiliary scheme using $\bar{f}$, Theorems `thm:Conver_Non_New`, `thm:Conver_Coarse`, and `thmp:Conver_Non` state that the original nonlinear compact schemes Eq. (3.10) (`sch:Non_CDM`), Eq. (4.1) (`sch:coar_equ1`), and Eq. (5.3) (`schp:coar_equ1`) admit a "unique solution" satisfying the error estimate, without restricting uniqueness to solutions lying in $B_\delta = [m - \delta, M + \delta]$.
- **Discrepancy**: The paper's regularity hypothesis Eq. (3.2) (`Regu:Bihar:e1`) bounds $f, f', f''$ only on the bounded neighborhood $B_\delta = [m - \delta, M + \delta]$ of the exact solution's range, leaving $f$ unconstrained outside $B_\delta$. Consequently, for any time step $\tau_1 > 0$ (no matter how small), one can construct a smooth reaction $f$ satisfying all hypotheses of the theorems (for instance $f(w) = 0$ on $[-1, 1]$ and growing superlinearly outside $[-1, 1]$) such that the original nonlinear compact scheme admits **both** the exact/cut-off solution inside $B_\delta$ and a distinct second solution outside $B_\delta$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2310_09599.dirichlet_nonlinear_global_nonuniqueness` ([`NonlinearScheme.lean`](Papers/arxiv_2310_09599/NonlinearScheme.lean))
  - `Papers.arxiv_2310_09599.periodic_nonlinear_global_nonuniqueness` ([`PeriodicCoarse.lean`](Papers/arxiv_2310_09599/PeriodicCoarse.lean))
- **Repair**: The auxiliary scheme with cut-off $\bar{f}$ is globally uniquely solvable (`thm_non_solva`, `thm_non_unique`, `periodic_aux_solva`, `periodic_aux_unique`), and the original nonlinear scheme admits a solution in $B_\delta$ that is **unique among all solutions in $B_\delta$** (and in particular unique within the $L^\infty$ neighborhood of the exact solution), while Step 2's linearized fine-grid scheme is globally uniquely solvable for any fixed coarse solution:
  - `Papers.arxiv_2310_09599.thm_conver_non_new` ([`NonlinearScheme.lean`](Papers/arxiv_2310_09599/NonlinearScheme.lean))
  - `Papers.arxiv_2310_09599.thm_conver_coarse` ([`TwoGridInterp.lean`](Papers/arxiv_2310_09599/TwoGridInterp.lean))
  - `Papers.arxiv_2310_09599.thm_conver_fine_wellposed` ([`TwoGridScheme.lean`](Papers/arxiv_2310_09599/TwoGridScheme.lean))
  - `Papers.arxiv_2310_09599.periodic_coarse_conver` ([`PeriodicCoarse.lean`](Papers/arxiv_2310_09599/PeriodicCoarse.lean))
  - `Papers.arxiv_2310_09599.thmp_conver_non` ([`PeriodicScheme.lean`](Papers/arxiv_2310_09599/PeriodicScheme.lean))

---

### 4. Classical pointwise regularity hypotheses (`IsRegularSolution`, `HasLocalC2Bound`, `cubic_interp_error_*`)

- **Locations**: `HOC.TG.VariableBDF2.tex:252` (Lemma `lem:cubic_error`), `HOC.TG.VariableBDF2.tex:452–460` (Eqs. (3.1)–(3.2)), and `HOC.TG.VariableBDF2.tex:504–515` (Eqs. (3.8)–(3.9)); formalized in [`TruncationError.lean`](Papers/arxiv_2310_09599/TruncationError.lean) (`HasLocalC2Bound` at lines 55–63, `IsRegularSolution` / `IsPeriodicRegularSolution` at lines 601–642) and [`LagrangeInterp.lean`](Papers/arxiv_2310_09599/LagrangeInterp.lean) (`cubic_interp_error_inf` at lines 1285–1295, `cubic_interp_error_L2_periodic` / `cubic_interp_error_L2` at lines 1395–1431).
- **Convention clarification**: The source paper states Sobolev regularity $u \in C(0,T; H^6(\Omega)) \cap C^3(0,T; L^2(\Omega))$ in Eq. (3.1) and $w \in W^{4,\infty}(\Omega)$ in Lemma `lem:cubic_error`, together with $f \in C^2(B_\delta)$ in Eq. (3.2), and derives the discrete nodal truncation and interpolation error bounds using pointwise Taylor expansions (`HOC.TG.VariableBDF2.tex:504`). In 2D, elements of $C^3(0,T; L^2(\Omega))$ are only defined almost everywhere in space and $H^6(\Omega) \hookrightarrow C^4(\overline{\Omega})$ does not bound sixth derivatives in $L^\infty(\Omega)$, so uniform discrete $L^2$ bounds $\|R_t^n\|_h \le C_6 \tau_n \tau$ and $\|R_s^n\|_h \le C_7 h^4$ over arbitrary spatial meshes require pointwise Taylor-level regularity rather than the stated Sobolev spaces alone. Accordingly, the formalization uses classical pointwise coordinate-slice regularity aligned with the paper's Taylor-expansion proofs:
  1. **`IsRegularSolution` / `IsPeriodicRegularSolution`** (`TruncationError.lean:601–642`): Assumes $u$ satisfies the PDE pointwise on $[0, L_x] \times [0, L_y] \times [0, T]$ with $u(x,y,t) \in [m, M]$, is $C^3$ (`ContDiffAt ℝ 3`) in time with $|u_{tt}| \le M_{t,2}$ and $|u_{ttt}| \le M_{t,3}$, and is $C^6$ (`ContDiffAt ℝ 6`) along $x$- and $y$-coordinate slices with $|\partial_x^6 u|, |\partial_y^6 u| \le M_{s,6}$. (Interpolation error corollaries `cor_inter_err*`, `thm_conver_fine*`, `periodic_interp_err`, and `thmp_conver_non` also take the explicit fourth-order slice bound $M_4$ on $[0, L_x] \times [0, L_y] \times [0, T]$ matching Lemma `lem:cubic_error`.)
  2. **`cubic_interp_error_inf` / `cubic_interp_error_L2`** (`LagrangeInterp.lean:1285–1431`, and sharpened variants in [`TwoGridInterp.lean`](Papers/arxiv_2310_09599/TwoGridInterp.lean)): Replaces $w \in W^{4,\infty}(\Omega)$ with pointwise coordinate-slice $C^4$ regularity (`ContDiffAt ℝ 4`) and explicit bound $|\partial_x^4 w|, |\partial_y^4 w| \le M_4$ on $[0, L_x] \times [0, L_y]$ (together with $N_x, N_y \ge 3$ so the four-point cubic stencil is well-defined), yielding the explicit constants $C_1 = \frac{11}{96} M_4$ and $C_2 = \sqrt{L_x L_y}\, C_1$.
  3. **`HasLocalC2Bound`** (`TruncationError.lean:55–63`): Formalizes $f \in C^2(B_\delta)$ via pointwise `ContDiffAt ℝ 2 f w` for every $w \in B_\delta = [m - \delta, M + \delta]$ so that the unrestricted derivatives `deriv f` and `iteratedDeriv 2 f` are well-defined across the closed interval including its endpoints.

---

### 5. Quantitative smallness guards and residual sign convention

- **Asymptotic $\tau = o(h^{1/2})$ and $\tau = o(H^{1/2})$ conditions**: Where Theorems `thm:Conver_Non_New`, `thm:Conver_Coarse`, Corollary `cor:Inter_err`, and Theorems `thm:Conver_Fine` and `thmp:Conver_Non` assume $\tau = o(h^{1/2})$ or $\tau = o(H^{1/2})$ for sufficiently small stepsizes, the corresponding Lean theorems state the exact quantitative smallness inequalities used in the proofs (e.g., $\sqrt{\rho}\, h^{-1} C_8 (\tau^2 + h^4) \le \delta$, $H \le 1$, $H^{-1}\tau^2 + 2H^3 \le 1$, and $C_{10}(H^{-1}\tau^2 + H^3) \le \delta$), paired with the verified asymptotic corollaries `thm_conver_non_new_asymptotic` ([`NonlinearScheme.lean`](Papers/arxiv_2310_09599/NonlinearScheme.lean)) and `thm_conver_fine_asymptotic` ([`TwoGridScheme.lean`](Papers/arxiv_2310_09599/TwoGridScheme.lean)).
- **Truncation-error sign convention**: In `HOC.TG.VariableBDF2.tex:502`, the display immediately below Eq. (3.7) (`Non_eq_1`) writes $(R_t^n)_{i,j} = \mathcal{A}_h(u_t - \mathcal{D}_2 U^n)$ and $(R_s^n)_{i,j} = -c \mathcal{A}_h \Delta u + c \Lambda_h U^n$, which is the negation of the residual $+R^n_{i,j}$ in Eq. (3.7), Eq. (3.24), and Eq. (4.7). In [`TruncationError.lean`](Papers/arxiv_2310_09599/TruncationError.lean) (`truncErrT`, `truncErrS` at lines 701–734), we use the algebraically consistent sign $\mathcal{A}_h(\mathcal{D}_2 U^n - u_t^n)$ and $c(\mathcal{A}_h \Delta u^n - \Lambda_h U^n)$ so that Eq. (3.7) holds identically (`exact_residual_eq`, `exact_residual_eq_per`) while all norm bounds in Eqs. (3.8)–(3.9) remain unchanged.
