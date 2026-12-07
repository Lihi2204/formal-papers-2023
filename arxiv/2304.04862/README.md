# Formalization of `arXiv:2304.04862v1`: A Few-Shot Graph Laplacian-Based Approach for Improving the Accuracy of Low-Fidelity Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical analysis of Orazio Pinti and Assad A. Oberai, *A few-shot graph Laplacian-based approach for improving the accuracy of low-fidelity data* (`arXiv:2304.04862v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled source `templateArxiv.tex` (`arXiv:2304.04862v1`).

### 1. Stationary-Point Equation in Appendix C (eq. (37), lines 684--687)

- **Compiled source statement**: Differentiating
  $$\mathsf{J}(\alpha) = \gamma(\alpha)^2 \sum_{i=1}^{M} \frac{\|\bm{b}^i\|^2}{M} + \omega \frac{\alpha^2}{M}$$
  with respect to $\alpha$ using $\frac{d\gamma}{d\alpha} = 2\gamma\bigl[(M-1)\gamma - 1\bigr]$, eq. (37) sets $\frac{d\mathsf{J}}{d\alpha} = 0$ and writes
  $$2\gamma\bigl[(M-1)\gamma - 1\bigr]\sum_{i=1}^{M}\frac{\|\bm{b}_i\|^2}{M} + \omega\frac{\alpha}{M} = 0.$$
- **Note**: By the chain rule, $\frac{d}{d\alpha}(\gamma(\alpha)^2) = 2\gamma(\alpha)\frac{d\gamma}{d\alpha} = 4\gamma(\alpha)^2\bigl[(M-1)\gamma(\alpha) - 1\bigr]$, so the first term is missing a factor of $\gamma(\alpha)$ (after dividing the derivative by $2$).
- **Counterexample and formalization**:
  - In [`Papers/arxiv_2304_04862/ErrataExamples.lean`](Papers/arxiv_2304_04862/ErrataExamples.lean) (`stationaryWeightWitness_pos`, `deriv_canonicalObj_stationaryWeightWitness`, and `eq37_lhs_stationaryWeightWitness_ne_zero`), for $M = 2$, $D = 1$, cluster translations $\bm{\delta}^0 = 0$, $\bm{\delta}^1 = 2$ (so $\frac{1}{M}\sum_{i=1}^M \|\bm{b}^i\|^2 = 4$), and $\omega_0 = 16\,\gamma_2(1)^2(1 - \gamma_2(1)) > 0$, $\alpha = 1$ is an exact stationary point (`deriv (canonicalObj 2 4 ω₀) 1 = 0`), while the left-hand side of eq. (37) evaluates to $-8\gamma_2(1)(1 - \gamma_2(1))^2 \ne 0$.
  - The repaired stationary condition is proved in [`Papers/arxiv_2304_04862/CanonicalCluster.lean`](Papers/arxiv_2304_04862/CanonicalCluster.lean) (`deriv_canonicalObj_eq_zero_iff`):
    $$2\gamma_M(\alpha)^2\bigl[(M-1)\gamma_M(\alpha) - 1\bigr]\sum_{i=1}^{M}\frac{\|\bm{b}^i\|^2}{M} + \omega\frac{\alpha}{M} = 0.$$

### 2. Asymptotic Behavior of the Unweighted Regularization Loss (line 693)

- **Compiled source statement**: Substituting $\alpha(\omega) = -\frac{\ln\omega}{4}$ into $\mathsf{J}_{\mathrm{reg}}(\alpha) = \frac{\alpha^2}{M}$, line 693 states that $\mathsf{J}_{\mathrm{reg}}(\alpha) = O(\omega^2 \ln^2 \omega)$, which tends to zero as $\omega \to 0$.
- **Note**: Evaluating $\mathsf{J}_{\mathrm{reg}}(\alpha(\omega))$ directly gives $\frac{(\ln\omega)^2}{16M} \to +\infty$ as $\omega \to 0^+$; it is the weighted penalty $\omega \mathsf{J}_{\mathrm{reg}}(\alpha(\omega)) = \frac{\omega (\ln\omega)^2}{16M} = O(\omega \ln^2\omega)$ that tends to zero as $\omega \to 0^+$.
- **Counterexample and formalization**:
  - Disproved for all $M \ge 1$ in [`Papers/arxiv_2304_04862/ErrataExamples.lean`](Papers/arxiv_2304_04862/ErrataExamples.lean) (`not_tendsto_spectralRegLoss_alphaChoice_zero` and `not_spectralRegLoss_alphaChoice_isBigO_sq_log_sq`).
  - Amended in [`Papers/arxiv_2304_04862/CanonicalCluster.lean`](Papers/arxiv_2304_04862/CanonicalCluster.lean): `tendsto_spectralRegLoss_alphaChoice_atTop` proves $\mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) \to +\infty$, while `omega_mul_spectralRegLoss_alphaChoice_isBigO` and `tendsto_omega_mul_spectralRegLoss_alphaChoice` prove $\omega \mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) = O(\omega (\ln\omega)^2) \to 0$ as $\omega \to 0^+$.

### 3. Multiplicative Remainder Order in the Canonical Convergence Rate (eq. (39), lines 706--708)

- **Compiled source statement**: With $\alpha(\omega) = -\frac{\ln\omega}{4}$ and $\gamma(\alpha(\omega)) = \frac{\omega^{1/2}}{1 + (M-1)\omega^{1/2}}$, eq. (39) writes
  $$\|\bm{w}^i - \bm{u}^i\| = \gamma(\alpha)\|\bm{b}^{C(i)}\| = \|\bm{b}^{C(i)}\|\omega^{1/2}\bigl(1 + O(\omega)\bigr).$$
- **Note**: Expanding $\frac{1}{1 + (M-1)\omega^{1/2}} = 1 - \frac{(M-1)\omega^{1/2}}{1 + (M-1)\omega^{1/2}}$ shows that for $M \ge 2$ the relative remainder inside the parentheses is $O(\omega^{1/2})$, not $O(\omega)$, whereas the additive remainder $\|\bm{w}^i - \bm{u}^i\| - \|\bm{b}^{C(i)}\|\omega^{1/2}$ is $O(\omega)$.
- **Counterexample and formalization**:
  - Disproved for all $M \ge 2$ in [`Papers/arxiv_2304_04862/ErrataExamples.lean`](Papers/arxiv_2304_04862/ErrataExamples.lean) (`not_gamma_alphaChoice_div_sqrt_sub_one_isBigO_id` and `not_biFidelityPoint_sub_alphaChoice_isLittleO_id`).
  - Amended in [`Papers/arxiv_2304_04862/CanonicalCluster.lean`](Papers/arxiv_2304_04862/CanonicalCluster.lean): `gamma_alphaChoice_div_sqrt_sub_one_isBigO` proves $\gamma_M(\alpha(\omega))/\omega^{1/2} - 1 = O(\omega^{1/2})$ and `norm_biFidelityPoint_sub_alphaChoice_sub_isBigO` proves $\|\bm{w}^i(\alpha(\omega)) - \bm{u}^i\| - \|\bm{b}^{C(i)}\|\omega^{1/2} = O(\omega)$ as $\omega \to 0^+$.

### 4. Total-Objective Hessian and Frozen Unit Residual Direction in Appendix B (eq. (23), lines 576--584)

- **Compiled source statement**: Differentiating the total gradient, eq. (23) prints $H_{pquv} \equiv \frac{\partial^2 \mathsf{J}_{\mathrm{data}}}{\partial\alpha_{pq}\partial\alpha_{uv}}$ on the left-hand side while including the regularization term $\frac{\omega}{K}(1 + \lambda_v/\tau)^2 \delta_{pu}\delta_{qv}$ on the right-hand side, and defines $z^i \equiv \frac{\bm{w}^i - \bm{u}^i}{\|\bm{w}^i - \bm{u}^i\|} \cdot \bm{w}^i$ (line 584).
- **Note**: As stated in lines 576 and 585, $H_{pquv}$ is the Hessian of the total objective $\mathsf{J} = \mathsf{J}_{\mathrm{data}} + \omega \mathsf{J}_{\mathrm{reg}}$, and the second derivative of $\frac{1}{2}\|\bm{w}^i - \bm{u}^i\|^2$ splits as $\|\bm{w}^i - \bm{u}^i\| \langle \hat{\bm{r}}^i, \partial^2 \bm{w}^i / (\partial\alpha_{pq}\partial\alpha_{uv})\rangle + (\partial\bm{w}^i/\partial\alpha_{pq})\cdot(\partial\bm{w}^i/\partial\alpha_{uv})$ with the unit residual direction $\hat{\bm{r}}^i = (\bm{w}^i - \bm{u}^i)/\|\bm{w}^i - \bm{u}^i\|$ held frozen at the differentiation point $\bm{\alpha}$ (taken as $0$ when $\bm{w}^i = \bm{u}^i$).
- **Formalization**: [`Papers/arxiv_2304_04862/Hessian.lean`](Papers/arxiv_2304_04862/Hessian.lean) defines `hessianMatrix` from the true second Fréchet derivative of $\mathsf{J}$ (`hasFDerivAt_totalObjectiveDerivCLM`, `deriv_totalObjectiveGradEntry_coord`), formalizes the frozen unit direction via `residualUnitDir` and `projectedPointHessMatrix`, and proves the exact entrywise identity (`hessianMatrix_eq_projectedPoint`).

## Source & Attribution

- **Title**: *A few-shot graph Laplacian-based approach for improving the accuracy of low-fidelity data*
- **Author(s)**: Orazio Pinti, Assad A. Oberai
- **Copyright**: Copyright © 2023 Orazio Pinti, Assad A. Oberai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04862 (`arXiv:2304.04862v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Every declaration resides inside `namespace Papers.arxiv_2304_04862` across the modules in [`Papers/arxiv_2304_04862/`](Papers/arxiv_2304_04862/).

1. **[`Papers/arxiv_2304_04862/Defs.lean`](Papers/arxiv_2304_04862/Defs.lean)** — Graph Laplacian and Bi-Fidelity Model (Sections 2–3 & Appendix H):
   - Gaussian affinity kernel $d(r) = \exp(-r^2/\sigma^2)$ (`gaussianKernel`, eq. (7)), distance-weighted adjacency matrix $W_{ij} = d(\|\bar{\bm{u}}^i - \bar{\bm{u}}^j\|_2)$ (`adjacencyMatrix`, `gaussianAdjacencyMatrix`, eq. (1)), diagonal degree matrix $\bm{D}$ (`degreeVec`, `degreeMatrix`, eq. (2)), and two-parameter graph Laplacian family $\bm{L} = \bm{D}^{-p}(\bm{D}-\bm{W})\bm{D}^{-q}$ (`normalizedGraphLaplacian`, `unnormalizedGraphLaplacian`, `symNormalizedGraphLaplacian`, eq. (3)).
   - Bridge to `ElectricalNetwork.ResistorNetwork` (`toResistorNetwork`), Dirichlet quadratic form $\bm{\phi} \cdot \bm{L}_0 \bm{\phi} = \frac{1}{2}\sum_{i,j} W_{ij}(\phi_i - \phi_j)^2$ (`dotProduct_unnormalizedGraphLaplacian_mulVec`, eqs. (5)–(6)), positive semidefiniteness (`unnormalizedGraphLaplacian_posSemidef`), eigenvalue energy identity (`eigenvalue_eq_half_sum_sq`, eqs. (4)–(6)), and constant zero-mode unit eigenvector $\bar{N}^{-1/2}[1,\dots,1]^T$ (`unnormalizedGraphLaplacian_mulVec_const_unit`).
   - Auxiliary spectral combinations $v_i^{(j)}(\bm{\alpha})$ (`auxFunction`, eq. (10)), softmax partition-of-unity influence functions $\psi_i^{(j)}(\bm{\alpha})$ (`influenceFunction`, `sum_influenceFunction_eq_one`, eq. (9)) built on `Finset.softmax`, bi-fidelity transformation $\bm{w}^i(\bm{\alpha})$ (`biFidelityPoint`, eq. (8)), and parameter-coordinate invariance when input coordinates match on anchors (`biFidelityPoint_coord_eq_of_anchor_coord_eq`, Appendix H).
   - Data misfit loss $\mathsf{J}_{\mathrm{data}}(\bm{\alpha})$ (`dataMisfitLoss`, eq. (12)), graph Laplacian regularization loss $\mathsf{J}_{\mathrm{reg}}(\bm{\alpha})$ (`regLoss`, eq. (13)), total objective $\mathsf{J}(\bm{\alpha})$ (`totalObjective`, eq. (11)), and diagonal spectral expansion $\mathsf{J}_{\mathrm{reg}}(\bm{\alpha}) = \frac{1}{KN}\sum_{j,m}\alpha_{jm}^2(1+\lambda_m/\tau)^2$ (`regLoss_eq_spectralRegLoss`, eq. (14)).

2. **[`Papers/arxiv_2304_04862/Gradient.lean`](Papers/arxiv_2304_04862/Gradient.lean)** — Analytical Gradient (Section 4, Property 1 & Appendix A):
   - Smoothness ($C^\omega$) and Fréchet derivatives (`HasFDerivAt`) of $v_i^{(j)}$, $\psi_i^{(j)}$, $\bm{w}^i$, $\mathsf{J}_{\mathrm{data}}$, $\mathsf{J}_{\mathrm{reg}}$, and $\mathsf{J}$.
   - Explicit coordinate partial derivatives with respect to $\alpha_{uv}$ (`hasDerivAt_totalObjective_coord`, `deriv_totalObjective_coord`, eqs. (18)–(22)).

3. **[`Papers/arxiv_2304_04862/Hessian.lean`](Papers/arxiv_2304_04862/Hessian.lean)** — Hessian Structure & Positive-Definiteness (Section 4, Property 2 & Appendix B):
   - Positive semidefiniteness of $\bm{D}^{-p}(\bm{D}-\bm{W})\bm{D}^{-p}$ (`normalizedGraphLaplacian_pp_posSemidef`, `symNormalizedGraphLaplacian_posSemidef`) and eigenvalue nonnegativity.
   - Bilinear second Fréchet differentials (`totalObjectiveHessCLM`), Schwarz symmetry (`totalObjectiveHessCLM_symm`), coordinate Hessian matrix (`hessianMatrix`, `deriv_totalObjectiveGradEntry_coord`, eqs. (23)–(24)), Rayleigh-quotient eigenvalue lower bound (`dotProduct_mulVec_ge_of_le_eigenvalues`, eq. (25)), and strict positive-definiteness (`Matrix.PosDef`) of the Hessian when $\zeta \ge 0$ (`hessianMatrix_posDef_of_nonneg`, eq. (26)) or when $\zeta < 0$ and $\sum_{i=1}^N \|\bm{w}^i - \bm{u}^i\| \le \frac{\omega}{2|\zeta| K}$ (`hessianMatrix_posDef_of_neg`, `hessianMatrix_posDef`, eq. (27)).
   - *Formalization notes on Appendix B*: Equation (23) prints $\frac{\partial^2 \mathsf{J}_{\mathrm{data}}}{\partial\alpha_{pq}\partial\alpha_{uv}}$ on the left-hand side for the Hessian of the total objective $\mathsf{J}$ (since the third term $\frac{2\omega}{NK}(1+\lambda_v/\tau)^2\delta_{pu}\delta_{qv}$ comes from $\omega\mathsf{J}_{\mathrm{reg}}$). In line 584, the unit residual direction $\hat{\bm{r}}^i = (\bm{w}^i - \bm{u}^i)/\|\bm{w}^i - \bm{u}^i\|$ is frozen at the differentiation point (`residualUnitDir`, `projectedPointHessMatrix`) so that $\|\bm{w}^i - \bm{u}^i\| \frac{\partial^2 z^i}{\partial\alpha_{pq}\partial\alpha_{uv}}$ matches the exact second derivative of $\frac{1}{2}\|\bm{w}^i - \bm{u}^i\|^2$.

4. **[`Papers/arxiv_2304_04862/CanonicalCluster.lean`](Papers/arxiv_2304_04862/CanonicalCluster.lean)** — Canonical $M$-Cluster Problem (Section 4, Property 3 & Appendix C):
   - Closed-form cluster eigenfunctions (`clusterEigenfun`, eq. (30)), diagonal ansatz (`diagonalAlpha`, eqs. (31)–(32)), softmax leakage factor $\gamma_M(\alpha)$ (`gamma`), exact residual $\bm{w}^i - \bm{u}^i = \gamma_M(\alpha)\bm{b}^{C(i)}$ (`biFidelityPoint_sub_high_cluster`), and reduced objective $\mathsf{J}(\alpha)$ (`canonicalObj`, eqs. (33)–(35)).
   - Exact derivative of $\gamma_M(\alpha)$ (`hasDerivAt_gamma`, eq. (36)), repaired stationary-point equation (`deriv_canonicalObj_eq_zero_iff`, eq. (37)), explicit asymptotics for $\alpha(\omega) = -\frac{1}{4}\ln\omega$ (eqs. (38)–(39)) as $\omega \to 0^+$, existence of global minimizers (`exists_isMinOn_canonicalObj`), and convergence $\bm{w}^i(\alpha^*(\omega)) \to \bar{\bm{u}}^i + \bm{\delta}^{C(i)}$ as $\omega \to 0^+$ for minimizer families (`tendsto_biFidelityPoint_cluster_min`, `tendsto_biFidelityPoint_cluster_totalObjective_min`).

5. **[`Papers/arxiv_2304_04862/ErrataExamples.lean`](Papers/arxiv_2304_04862/ErrataExamples.lean)** — Domain Witness & Appendix C Counterexamples:
   - Non-degenerate unit-square witness verifying joint satisfiability of the symmetric normalized graph Laplacian, orthonormal eigenbasis, gradient, and Hessian positive-definiteness hypotheses.
   - Compiling counterexamples for the three Appendix C discrepancies documented in `## Formalization Notes`.

Sections 5 and Appendices D–G describe numerical simulations (2D bull's-eye point cloud, 2D plane-stress finite element elasticity with a stiff elliptical inclusion, and 2D RANS/XFOIL NACA airfoil aerodynamics) and contain no mathematical theorems.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2304_04862
lake exe axioms --root Papers
```
