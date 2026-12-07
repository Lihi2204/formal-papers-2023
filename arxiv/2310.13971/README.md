# A Well-Balanced Second-Order Finite Volume Approximation for a Coupled System of Granular Flow

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite volume schemes, stability theorem, and well-balancedness
theorems for the Hadeler–Kuttler (HK) coupled granular flow system from `arXiv:2310.13971v2`,
verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
`sorry`s.

## Formalization Notes

The following discrepancies were identified while formalizing the compiled LaTeX source
`arxive.tex` (`arXiv:2310.13971v2`, Aekta Aggarwal,
Veerappa Gowda G. D., and Sudarshan Kumar K., *A well-balanced second-order finite volume
approximation for a coupled system of granular flow*). Each item is accompanied by a
compiling Lean counterexample in `Papers/arxiv_2310_13971/ErrataWitnesses.lean` and the
amended statement proved in the main modules.

---

### 1. Branch Overlap in the Discontinuous Flux $H$ (Section 2.1, Eq. (10))

- **Source location**: `arxive.tex` (`arXiv:2310.13971v2`), lines 383–391,
  Equation (10).
- **Note**: The first case of Eq. (10) is stated as `-a ≥ 0, -c ≥ 0`
  (i.e. $a \le 0, c \le 0$), while the fourth through sixth cases are stated as
  `-a ≥ 0, -c ≤ 0` (i.e. $a \le 0, c \ge 0$) split on `b > d`, `b < d`, and `b = d`.
  When $a \le 0$ and $c = 0$, the first branch overlaps the fourth through sixth branches,
  producing conflicting values whenever $b \le d$ and $e_1 \ne e_2$ (or $a b \ne 0$).
- **Counterexample**: `Papers.arxiv_2310_13971.erratum_hflux_branch_overlap`
  (`ErrataWitnesses.lean`) verifies that $(a, b, c, d, e_1, e_2) = (0, 0, 0, 1, 0, 1)$
  satisfies both `-a ≥ 0 ∧ -c ≥ 0` and `b < d ∧ -a ≥ 0 ∧ -c ≤ 0`, with branch values
  $-ab - e_1 = 0 \ne -1 = -cd - e_2$.
- **Amended definition**: `Papers.arxiv_2310_13971.fluxH` (`Schemes1D.lean`) uses
  strict $c < 0$ in the first branch (`a ≤ 0 ∧ c < 0`), partitioning $\mathbb{R}^2$
  disjointly while preserving all stability estimates (`fluxH_le_upper`, `fluxH_ge_lower`)
  and steady-state values.

### 2. Second-Stage SSP-RK2 Formula for $u$ and Exchange Source Sign (Section 2.2)

- **Source location**: `arxive.tex` (`arXiv:2310.13971v2`), lines 481–498
  (Section 2.2, RK step-1 and RK step-2).
- **Note**:
  1. In RK step-2 (line 490), the update for $u_{i+1/2}^{n,**}$ is written as
     $u_{i+1/2}^{n,**} := u_{i+1/2}^{n,*} - \lambda(G_{i+1/2}^{n,*} - G_{i-1/2}^*)$,
     which is the flux-difference form for the *slope* $\alpha_i^{n,**}$ rather than the
     vertex height $u_{i+1/2}^{n,**}$. In the proof of Theorem 1 (lines 628, 645–649) and
     Theorem 2 (line 829), the scheme uses the consistent SSP-RK2 update
     $u_{i+1/2}^{n,**} := u_{i+1/2}^{n,*} - \Delta t\,G_{i+1/2}^{n,*}$ matching RK step-1,
     Eq. (16). Using the printed difference form can strictly decrease $u$ even when
     $G \le 0$.
  2. In RK step-1 and step-2 (lines 481 and 498), $S_{i+1/2,L}^n$ is written as
     $-g(\alpha_{i+1/2,L}^n, v_{i+1/2,L}^n)$ with $g(a, b) = (|a| - 1)b$ (which would give
     $(1 - |\alpha|)v$, opposite to Eq. (7) and the first-order scheme
     $S_i^n = v_i^n(|\alpha_i^n| - 1)$ at line 396); line 498 also omits a comma between
     arguments. The proof of Theorem 1 (line 658) uses the consistent sign
     $+\Delta t\,v_{i+1/2,L}^n(|\alpha_{i+1/2,L}^n| - 1)$.
- **Counterexamples**: `Papers.arxiv_2310_13971.erratum_rk2_u_formula_mismatch` and
  `Papers.arxiv_2310_13971.erratum_rk_exchange_sign_mismatch` (`ErrataWitnesses.lean`)
  verify both discrepancies on open-table nonnegative grid data on $\Omega = (0, 1)$
  ($M = 10$, $\Delta x = 1/10$, $\Delta t = 1/40$, $\lambda = 1/4$, $\theta = 0$,
  $u_0 \equiv 0$, $v_0(i) = \mathbf{1}_{1 \le i \le 5}$, $B \equiv 0$): at interior vertex
  $i = 5$, the printed $u^{n,**}$ difference formula yields `-117/640 < 0` (strictly decreasing
  $u$) whereas `rkStep2U` is nondecreasing, and
  $-((|\alpha| - 1) v) = 1 \ne -1 = \mathrm{exchangeSource}\, 0\, 1$.
- **Amended definitions**: `rkStep1V`, `rkStep2U`, `rkStep2V`, `secondOrderStepU`,
  `secondOrderStepV` (`Schemes1D.lean`) use the consistent SSP-RK2 update and exchange sign.

### 3. Intermediate-Stage CFL Condition in Theorem 1 (Section 3, Theorem 1)

- **Source location**: `arxive.tex` (`arXiv:2310.13971v2`), lines 569–586 and
  626–633 (Section 3, Theorem 1, Eq. (19)).
- **Note**: Theorem 1 states the first CFL condition (Eq. (19)) only at time level $n$, namely
  $\lambda \max_i v_i^n \le \tfrac{1}{2}$, whereas the proof invokes the same CFL bound on
  the intermediate Runge–Kutta stage $v_i^{n,*}$ to establish $-1 \le \alpha_i^{n,**} \le 1$
  (lines 626–633). When the source $f \ge 0$ has large local mass, $v_i^{n,*}$ can jump
  from $v_i^n = 0$ above $1/(2\lambda)$ in stage 1, causing $|\alpha_i^{n+1}| > 1$ even
  though both Eq. (19) (at level $n$) and Eq. (20) hold.
- **Counterexample**: `Papers.arxiv_2310_13971.erratum_cfl1_stage2_violation`
  (`ErrataWitnesses.lean`) constructs valid open-table initial data on $\Omega = (0, 1)$
  ($M = 10$, $\Delta x = 1/10$, $\Delta t = 1/40$, $\lambda = 1/4 \le 1/2 - 1/40$,
  $\theta = 0$, $u^0 \equiv 0$, $v^0 \equiv 0$, nondecreasing source $B_i = 0$ for $i \le 4$
  and $B_i = 100$ for $i \ge 5$) satisfying every standing assumption and Eq. (19) at
  $n = 0$ ($0 \le 1/2$) and Eq. (20), yet yielding at interior cell $i = 4$
  $\lambda v_4^{0,*} = 25/8 > 1/2$ and $|\alpha_4^1| = 25/16 > 1$.
- **Formalized statement**: `Papers.arxiv_2310_13971.secondOrder_stability` and
  `adaptive_stability` (`Stability1D.lean`) include the intermediate-stage CFL hypothesis
  $\lambda v_i^{n,*} \le \tfrac{1}{2}$ alongside Eq. (19) and Eq. (20), and
  prove both conclusions (i) and (ii) in full.

### 4. Intermediate Algebraic Tables in the Proof of Theorem 2 (Section 4, Theorem 2)

- **Source location**: `arxive.tex` (`arXiv:2310.13971v2`), lines 951–1008 and
  1276–1414 (proof of Theorem 2).
- **Note**: While the statement of Theorem 2 (that the second-order scheme,
  Eq. (18), is well-balanced in $u$ and not well-balanced in $v$ for $\theta \ne 0$)
  is true, several intermediate branch formulas in the explicit calculation contain sign and
  index slips:
  1. At line 955, the stage-0 flux $H_{i+1/2}^0$ for $i \le K - 2$ is printed as
     $-\tfrac{1}{2} + 2\theta\Delta x$, whereas substituting $D v_{i+1}^0 = -2\theta\Delta x$
     into $-v_{i+1}^0 + \tfrac{1}{2} D v_{i+1}^0 - x_{i+1} + \theta\Delta x$ yields
     $-\tfrac{1}{2}$ (cancellation of $-\theta\Delta x$ and $+\theta\Delta x$).
  2. Consequently, at line 1003 (Eq. (25)), $v_{K-1}^{0,*}$ equals
     $\overline{v}_{K-1} - \theta\Delta t$ rather than $\overline{v}_{K-1} + \theta\Delta t$.
  3. Downstream in stage 2 (lines 1331, 1388, 1406), the flux difference and final formula
     for $i \ge K + 3$ merge $i = K + 3$ and $i \ge K + 4$ and print
     $-\lambda(\Delta t + 2\theta\Delta x)$; in fact $v_i^1 = \overline{v}_i$ for all
     $i \le K - 3$ and $i \ge K + 4$, with symmetric perturbations on the six cells
     $K - 2 \le i \le K + 3$ whose sum is zero.
- **Counterexamples**: `erratum_theorem2_fluxH0_left_branch` and
  `erratum_theorem2_vstar_km1_sign` (`ErrataWitnesses.lean`) verify the exact discrepancies
  on the unit-source steady state ($K = 10, \Delta x = 1/20, \Delta t = 1/100, \theta = 1/2$).
- **Formalized statement**: `rkStep1V_unitSourceSteady`, `secondOrder_not_wellBalanced_v_exact`,
  and `secondOrder_not_wellBalanced_v` (`WellBalanced1D.lean`) establish the exact
  conservative one-step perturbation formula and confirm Theorem 2 for all
  $\theta \in (0, 1]$ and $\lambda \le \tfrac{1}{2}$.

### 5. Two-Dimensional Scheme Formula Slips and Boundary Overlap (Section 6)

- **Source location**: `arxive.tex` (`arXiv:2310.13971v2`), lines 1562,
  1641–1642, 1669, 1695–1696, 1701, and 1894–1896 (Section 6).
- **Discrepancies**:
  1. Line 1562 (`D\beta_{i+1/2, k}^n`) omits `-1` on the second index of the centered
     difference, printing $\tfrac{1}{2}(\beta_{i+1/2, k+1}^n - \beta_{i+1/2, k}^n)$ instead of
     $\tfrac{1}{2}(\beta_{i+1/2, k+1}^n - \beta_{i+1/2, k-1}^n)$ (matching `D\alpha` at line
     1556).
  2. The 2D horizontal/vertical flux equations (lines 1641–1642 and 1695–1696) invoke
     $H(a, b, c, d, e_1, e_2)$ (Eq. (10)) with arguments
     $(\alpha_L, \alpha_R, v_L, v_R, B_L^x, B_R^x)$ and
     $(\beta_L, \beta_R, v_L, v_R, B_L^y, B_R^y)$, swapping the second and third arguments
     ($v_L$ vs $\alpha_R / \beta_R$).
  3. Line 1669 (the 2D second-order $v$-update) prints
     $\sqrt{(\alpha_{i+1/2,L,k}^n)^2 + (\beta_{i,k+1/2,L}^n)^2 - 1}\,v_{i,k}^n$ with $-1$
     inside the square root, making the radicand negative whenever $\alpha^2 + \beta^2 < 1$;
     the 2D PDE has $(\sqrt{\alpha^2 + \beta^2} - 1)v$.
  4. Line 1701 prints $\Theta_{i,k}^n := n\Theta_{i,k}^{n,x} + \Theta_{i,k}^{n,y}$ with a
     typographical stray `n` preceding $\Theta_{i,k}^{n,x}$; omitting the stray `n` yields
     $\Theta_{i,k}^n = \Theta_{i,k}^{n,x} + \Theta_{i,k}^{n,y} \in [0, 2]$ (used directly in
     `adaptiveStepU2D`/`adaptiveStepV2D`, which preserves $\theta\Theta_{i,k}^n \le 1$ for
     $\theta \le \tfrac{1}{2}$ while exceeding $1$ when $\theta > \tfrac{1}{2}$ away from
     steady state).
  5. Section 6.4 Case 2 (lines 1894–1896) has overlapping conditions in $H_{i, 1/2}^{n,y}$
     (`x_{i+1/2} ≥ 0.5 ∧ β_{i,1} < 0` vs `x_{i+1/2} > 0.5`, the latter intended as
     $x_{i+1/2} < 0.5$ on the open bottom boundary).
- **Counterexamples**: `erratum_musclSlopeY2D_index_typo`, `erratum_fluxHx2D_arg_order`, and
  `erratum_cellIndicator2D_stray_n_and_range` (evaluated on $M = 10$, $h = 1/10$,
  $\Delta t = 1/40$ at interior cells/faces with open-table boundary values $u = 0$ on
  $\partial\Omega$, $|\nabla u| \le 1$, and CFL-valid $v$), together with
  `erratum_exchange2d_negative_radicand` (pointwise at $\alpha = \beta = 0$) and
  `erratum_partiallyOpenBottomFluxY2D_overlap` (`ErrataWitnesses.lean`).
- **Amended definitions and theorems**: `musclSlopeY2D`, `fluxHx2D`, `fluxHy2D`,
  `exchangeSource2D`, `cellIndicatorX2D`, `cellIndicatorY2D`, `cellIndicator2D`,
  `adaptiveStageU2D`, `adaptiveStageV2D`, `adaptiveStepU2D`, `adaptiveStepV2D`, and
  `partiallyOpenBottomFluxY2D` (`Schemes2D.lean`).

## Source & Attribution

- **Title**: A well-balanced second-order finite volume approximation for a coupled system of
  granular flow
- **Author(s)**: Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K
- **Copyright**: Copyright © 2023 Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2310.13971](https://arxiv.org/abs/2310.13971)
  (`arXiv:2310.13971v2`); `arXiv math.NA (2023)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without
  warranties of any kind, as set out in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules and accompanying
  `README.md` are an AI-generated formalization adapted from the source preprint
  `arXiv:2310.13971v2`, translating and formally verifying its mathematical definitions, schemes,
  and analytical theorems in Lean 4 (with minor statement discrepancies noted in `## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, schemes, and analytical theorems of `arXiv:2310.13971v2` (Sections 2–6 and the
exact steady-state formulas of Section 7) are formalized in Lean 4 under standard Lean axioms
(no custom axioms or external megatheorems):

- **Section 2 (`Schemes1D.lean`)**: 3-argument `minmod` limiter and MUSCL spatial reconstruction
  with monotonicity bounds (`minmod3`, `musclSlope`, `musclLeft`, `musclRight`,
  `muscl_mem_Icc_min_max`, `muscl_monotone_bound`), discontinuous numerical fluxes `fluxG` and
  `fluxH` with sharp upper/lower bounds (`fluxG_nonpos_of_abs_le_one`, `fluxH_le_upper`,
  `fluxH_ge_lower`), first-order scheme (`firstOrderStepU`, `firstOrderStepV`), two-stage
  SSP-RK2 second-order MUSCL scheme (`rkStep1U`, `rkStep1V`, `secondOrderStepU`,
  `secondOrderStepV`), adaptive $\mathrm{SO}\text{-}\Theta$ scheme (`smoothIndicator`,
  `cellIndicator`, `adaptiveStepU`, `adaptiveStepV`), and open/partially-open table boundary
  conditions wired into finite-domain $\{0, \dots, M\}$ solvers (`TableBC1D`,
  `firstOrderDomainStepU`, `firstOrderDomainStepV`, `secondOrderDomainStepU`,
  `secondOrderDomainStepV`, `adaptiveDomainStepU`, `adaptiveDomainStepV`).
- **Section 3 (`Stability1D.lean`)**: Theorem 1 (`secondOrder_stability`,
  `secondOrder_stability_iter`), establishing $|\alpha_i^{n+1}| \le 1$,
  $u_{i+1/2}^{n+1} \ge u_{i+1/2}^n \ge 0$, and $v_i^{n+1} \ge 0$ for all $i \in \mathbb{Z}$
  under the CFL conditions, plus the corresponding stability theorem for the adaptive
  $\mathrm{SO}\text{-}\Theta$ scheme (`adaptive_stability`).
- **Sections 4–5 (`WellBalanced1D.lean`)**:
  - First-order well-balancedness (`firstOrder_wellBalanced`) and vanishing of the smooth
    steady-state indicator (`cellIndicator_steadyState_eq_zero`) for every nondecreasing
    integrated source $B$.
  - Theorem 2 (`secondOrder_wellBalanced_u`, `secondOrder_not_wellBalanced_v_exact`,
    `secondOrder_not_wellBalanced_v`, `secondOrder_wellBalanced_u_not_v`): exact proof that the
    non-adaptive second-order scheme preserves $\overline{u}$ identically but perturbs
    $\overline{v}$ on the six cells around the crest for every $\theta \in (0, 1]$ and
    $\lambda \le \tfrac{1}{2}$.
  - Theorem 3 (`adaptive_wellBalanced`, `adaptive_wellBalanced_unitSource`,
    `smoothIndicator_sub_one_abs_le`, `smoothIndicator_tendsto_one`,
    `adaptiveLeft_sub_musclLeft_abs_le`, `adaptiveRight_sub_musclRight_abs_le`): exact
    well-balancedness of the adaptive $\mathrm{SO}\text{-}\Theta$ scheme for every nondecreasing
    $B$, together with quantitative $O(\Delta x^2)$ convergence of $\Theta_i^n \to 1$ and the
    adaptive interface states to the second-order MUSCL states away from steady state.
- **Section 6 & Section 7 exact profiles (`Schemes2D.lean`)**: 2D Cartesian grid slopes,
  directional MUSCL reconstructions, 2D numerical fluxes `fluxG2D` (with nonpositivity
  `fluxG2D_nonpos` and unit-gradient consistency `fluxG2D_zero_of_unit_gradient`),
  `fluxHx2D`/`fluxHy2D`, SSP-RK2 update (`rkStep1U2D`, `rkStep1V2D`, `secondOrderStepU2D`,
  `secondOrderStepV2D`, `rkStep1U2D_ge`), 2D adaptive indicator and adaptive scheme
  (`vertexResidual2D`, `cellIndicatorX2D`, `cellIndicatorY2D`, `cellIndicator2D`,
  `cellIndicator2D_eq_zero`, `adaptiveStageU2D`, `adaptiveStageV2D`, `adaptiveStepU2D`,
  `adaptiveStepV2D`, `adaptiveStageU2D_of_indicator_zero`,
  `adaptiveStageU2D_cellIndicator2D_of_zero`), transport-ray source splitting for
  open and partially-open tables (`transportRaySplit_add`, `openTableSplit_add_off_diagonals`,
  `partiallyOpenRayAngle`, `partiallyOpenSplit_add`), composite trapezoidal source approximations
  `discreteSourceBx2D`/`discreteSourceBy2D` built on
  `intervalIntegral.compositeTrapezoidal` (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`),
  2D open/partially-open boundary conditions wired into finite-domain $\{0, \dots, M\}^2$ solvers
  with boundary-cell zero slopes and corner averaging (`TableBC2D`, `partiallyOpenWallFluxYTop2D`,
  `domainFluxHx2D`, `domainFluxHy2D`, `domainBoundaryU2D`, `secondOrderDomainStepU2D`,
  `secondOrderDomainStepV2D`, `adaptiveDomainStepU2D`, `adaptiveDomainStepV2D`), and the exact 1D
  and 2D steady-state profiles from Section 7 (`exactSteadyU1D`, `exactSteadyV1D`,
  `partiallyOpenExactU2D`, `partiallyOpenDist2D`, `partiallyOpenExactL2D`,
  `partiallyOpenExactV2D`, evaluated via the closed-form integral
  `(l^2 - d_\Gamma^2) / (2 d_\Gamma)` on `x > 1/2, y > 0`).
- **Formalization notes & Witnesses (`ErrataWitnesses.lean`)**: compiling counterexamples for the statement
  and proof discrepancies documented in `## Formalization Notes`, and two non-degenerate intended-domain
  witnesses: `intendedDomain_witness_theorem1` (compactly supported tent/source data satisfying all
  hypotheses of `secondOrder_stability` and `adaptive_stability`) and
  `intendedDomain_witness_theorem2_3` (the 1D open-table steady state jointly satisfying Theorems 2
  and 3).

**Omitted empirical content**: The floating-point numerical experiments, convergence tables
(Tables 1–3), and simulation plots (Figures 2–9) in Section 7 are empirical demonstrations rather
than formal theorems and are not re-executed in Lean.

## Module Map

| File | Paper section(s) | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_13971/Schemes1D.lean` | Sections 2, 5 | 3-arg minmod, MUSCL, fluxes $G, H$, FO, SO, $\mathrm{SO}\text{-}\Theta$, 1D BCs & domain solvers |
| `Papers/arxiv_2310_13971/Stability1D.lean` | Section 3 | Theorem 1 (`secondOrder_stability`, `adaptive_stability`) |
| `Papers/arxiv_2310_13971/WellBalanced1D.lean` | Sections 4–5 | Theorem 2 (`secondOrder_wellBalanced_u`, `secondOrder_not_wellBalanced_v`), Theorem 3 (`adaptive_wellBalanced`, `smoothIndicator_tendsto_one`) |
| `Papers/arxiv_2310_13971/Schemes2D.lean` | Sections 6–7 | 2D MUSCL SSP-RK2 scheme, 2D indicator, BCs & domain solvers, transport-ray splitting, exact steady states |
| `Papers/arxiv_2310_13971/ErrataWitnesses.lean` | Sections 2–6 | Compiling formalization notes counterexamples and joint non-vacuity witness |
