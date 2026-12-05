# A Fast Fractional Block-Centered Finite Difference Method for Two-Sided Space-Fractional Diffusion Equations on General Nonuniform Grids (`arXiv:2312.10577v2`)

## Source & Attribution

- **Title**: *A fast fractional block-centered finite difference method for two-sided space-fractional diffusion equations on general nonuniform grids*
- **Author(s)**: Meijie Kong, Hongfei Fu
- **Copyright**: Copyright © 2023–2024 Meijie Kong, Hongfei Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10577v2 (`arXiv:2312.10577v2`; arXiv math.NA, originally posted December 2023, revised September 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical formulations, numerical schemes, matrix and matrix-free recurrences, computational complexity and storage bounds, quadrature error estimates, Krylov subspace solvability properties, and analytic test solutions of Meijie Kong and Hongfei Fu (`arXiv:2312.10577v2`, 2024 revision compiled from `Fast_BCFD.Revision.tex`).

All definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2312_10577.lean`](Papers/arxiv_2312_10577/): Top-level umbrella export (`Papers.arxiv_2312_10577`).
- [`ContinuousModel.lean`](Papers/arxiv_2312_10577/ContinuousModel.lean): Two-dimensional and one-dimensional space-fractional diffusion models (Sections 1 and 2, Eqs. (1.1)–(1.3) and (2.1)), Riesz Fickian fractional flux equivalence (Eqs. (2.3)–(2.5)), Crank–Nicolson temporal semi-discretization (Section 2, Eq. (2.6)) with second-order truncation error, and full classical solution verifications for Section 4's Example 1, Example 2, and Example 5, plus the interior flux evaluation for Example 3.
- [`Benchmarks.lean`](Papers/arxiv_2312_10577/Benchmarks.lean): Remaining one-dimensional classical solution verifications from Section 4: the degenerate-diffusivity benchmark Example 4 and full interior-plus-endpoint differentiability verification for the low-regularity symmetric benchmark Example 3.
- [`GridAndInterpolation.lean`](Papers/arxiv_2312_10577/GridAndInterpolation.lean): General nonuniform primal and staggered cell partitions (`NonuniformGrid`), primal and staggered difference operators, discrete summation-by-parts identities, boundary linear extrapolations, piecewise linear interpolation (Section 2, Eq. (2.2)), and second-order Peano interpolation bounds.
- [`MeshFamilies.lean`](Papers/arxiv_2312_10577/MeshFamilies.lean): Uniform, randomly perturbed (Section 4, Eq. (4.1)), and algebraically graded (Section 4, Eq. (4.2)) spatial mesh families from Section 4, together with an explicit non-degenerate strictly nonuniform mesh witness.
- [`DirectBCFD.lean`](Papers/arxiv_2312_10577/DirectBCFD.lean): Direct quadrature weights `omegaL`, `qL`, `omegaR`, `qR` (Section 2, Eqs. (2.9)–(2.14)), exact evaluation of left and right Riemann–Liouville fractional integrals on piecewise linear interpolants (Eqs. (2.7)–(2.8) and (2.11)–(2.12)), the direct Crank–Nicolson BCFD scheme (Eq. (2.15)), and equivalence with the global stiffness matrix system (Eqs. (2.16)–(2.19)).
- [`UniformToeplitz.lean`](Papers/arxiv_2312_10577/UniformToeplitz.lean): Uniform-grid reduction (Section 2, Remark 2, Eq. (2.20)), lower-triangular Toeplitz structure of the $(M - 2) \times (M - 2)$ left stiffness block, negative-transpose duality of the right block, and vanishing off-diagonal corner blocks.
- [`FastBCFD.lean`](Papers/arxiv_2312_10577/FastBCFD.lean): Local-plus-history decomposition of left and right fractional integrals (Section 3, Eqs. (3.1)–(3.2)), exact exponential moment evaluation and $O(1)$-per-step recurrences (Eqs. (3.7)–(3.11) and (3.15)), fast fractional integral approximations (Eqs. (3.12)–(3.13)), the fast CN-BCFD scheme (Eq. (3.16)), matrix-free stiffness operator `fastStiffnessMul` (Eqs. (3.18)–(3.21)), and Algorithm 1 equivalence.
- [`FastComplexityAndError.lean`](Papers/arxiv_2312_10577/FastComplexityAndError.lean): Sum-of-exponentials (SOE) kernel approximation on nonuniform grids (Section 3, Lemma 1, Eq. (3.6)), arithmetic operation and storage complexity counts (Lemma 2, Lemma 3, Theorem 1, $\mathcal{O}(M N_{\exp})$, and Remark 5 $\mathcal{O}(M \log^2 M)$), and SOE quadrature error bounds between the fast and direct fractional integrals.
- [`SolverAndErrata.lean`](Papers/arxiv_2312_10577/SolverAndErrata.lean): Krylov subspace solvability (`Module.End.krylovSubspace`) for the fast step system (Section 3, Eq. (3.17)), two-cell (`M = 2`) uniform-grid positive definiteness (`Matrix.PosDef`) and unique solvability (`IsUnit`) for Section 2, Remark 3 under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$, and compiling counterexamples and sharp repairs for the three source formula discrepancies documented in [Formalization Notes](#formalization-notes).
- [`UniformAnalyticBounds.lean`](Papers/arxiv_2312_10577/UniformAnalyticBounds.lean): Real-analytic exponential, logarithm, and Gamma bounds on $x = 2 - \alpha \in (0, 1)$ supporting the general-$M$ Remark 3 analysis.
- [`UniformGridLaplacian.lean`](Papers/arxiv_2312_10577/UniformGridLaplacian.lean): Left and right uniform-grid stiffness blocks `uniformBL`/`uniformBR`, reflection symmetry, graph-Laplacian quadratic identity, symmetric-part row-sum bounds, and upper-triangle vanishing.
- [`UniformOffDiagNonneg.lean`](Papers/arxiv_2312_10577/UniformOffDiagNonneg.lean): Integral-representation proof of nonnegativity $B^L_{j, i} \ge 0$ for all far lower off-diagonal entries $i + 2 \le j$.
- [`UniformAdjPositivity.lean`](Papers/arxiv_2312_10577/UniformAdjPositivity.lean): Closed-form small-index quadrature weights `qL_uniform_small` and strict positivity of all adjacent symmetric sums $B^L_{c, c+1} + B^L_{c+1, c} > 0$ for all $M \ge 2$ and $1 < \alpha < 2$.
- [`UniformPosDef.lean`](Papers/arxiv_2312_10577/UniformPosDef.lean): Full general-$M$ ($M \ge 2$) Remark 3 positive definiteness (`Matrix.PosDef`), quadratic-form positivity, and invertibility (`IsUnit`) for constant diffusivities $K^L \equiv K^R \equiv 1$ on uniform grids under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$ across all $1 < \alpha < 2$ and $\gamma \in [0, 1]$, together with exact identification of Remark 3's diagonal-sign threshold $\alpha^* \in (1.35, 1.36)$ (`exists_alphaStar_diagThreshold`).

## Reusable Library Extensions

General, paper-independent analytical and numerical-analysis prerequisites developed alongside this formalization are placed in:

- [`PaperLib/Analysis/SpecialFunctions/RieszFlux.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/RieszFlux.lean): Two-sided Riesz Fickian fractional flux operator, piecewise splitting of Riemann–Liouville integrals over partitions, and exact affine-kernel integration formulas for fractional and exponential kernels.
- [`PaperLib/NumericalAnalysis/Approximation/SumOfExponentials.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/SumOfExponentials.lean): Sum-of-exponentials approximation interface (`Approximation.evalSOE`), constructive existence of uniform-error exponential approximations to $x^{-\beta}$ ($0 < \beta < 1$) and $x^{1 - \alpha}$ ($1 < \alpha < 2$) on $[\Delta x, X]$, and matching Pigeonhole lower bounds.

## Scope Notes

- All mathematical definitions, lemmas, propositions, theorems, remarks, algorithms, and analytic test examples in Sections 1–4 of `arXiv:2312.10577v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 2, Remark 3's positive definiteness and unique solvability statement on uniform grids with normalized constant diffusivities ($K^L \equiv K^R \equiv 1$) is proved for all $M \ge 2$, $\gamma \in [0, 1]$, and the full fractional range $1 < \alpha < 2$ under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$, strictly strengthening the paper's $\alpha \ge \alpha^*$ restriction; `exists_alphaStar_diagThreshold` proves that $\alpha^* \in (1.35, 1.36)$ is instead the exact threshold characterizing diagonal entry nonpositivity.
- The empirical CPU-time and numerical convergence tables in Section 4 (Tables 1–7 and Figures 1–5) are floating-point experimental benchmarks rather than formal mathematical theorems; the exact analytical solutions and mesh families used in those numerical experiments (Examples 1–5, uniform, random-perturbed, and graded meshes) are formalized in `ContinuousModel.lean`, `Benchmarks.lean`, and `MeshFamilies.lean`.

## Formalization Notes

The following three typographical or algebraic formula discrepancies were identified in the compiled source `Fast_BCFD.Revision.tex` (`arXiv:2312.10577v2`) during formalization. Each discrepancy is accompanied by a compiling non-degenerate counterexample and a sharp repaired theorem in [`SolverAndErrata.lean`](Papers/arxiv_2312_10577/SolverAndErrata.lean).

### 1. Index Transposition in the Right-Sided Approximation at $i = M$ (Section 2, Eq. (2.12))

- **Printed statement**:
  $$g^{R}(x_M,t_n)\approx\int_{x_M}^{b}\frac{(\xi-x_M)^{1-\alpha}}{\Gamma(2-\alpha)}\mathcal{L}_h[u^n](\xi)\,d\xi = q^R_{M-1,M}u_{M-1}^n + q^R_{M,M}u_M^n =: g_M^{R,n}.$$
- **Discrepancy**: In Eq. (2.11), the row index $i$ denotes the evaluation point $x_i$ and the column index $j$ denotes the nodal unknown $u_j^n$. At $i = M$, the first coefficient is printed with transposed indices $q^R_{M-1,M}$ rather than $q^R_{M,M-1}$. Evaluating the integral on $[x_M, b]$ using the linear extrapolation $\mathcal{L}_h[u^n](\xi) = \frac{b-\xi}{h_{M+1/2}} u_M^n + \frac{\xi - x_M}{h_{M+1/2}} \bar{u}^n(b)$ with $\bar{u}^n(b) = \frac{2h_M + h_{M-1}}{h_M + h_{M-1}} u_M^n - \frac{h_M}{h_M + h_{M-1}} u_{M-1}^n$ yields $q^R_{M,M-1} u_{M-1}^n + q^R_{M,M} u_M^n$, where $q^R_{M,M-1}$ is given by Eq. (2.13) at $i = M$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_10577.erratum_right_inte_apprM_printed_ne` (on a uniform 2-cell grid on $[0, 2]$ with $\alpha = 3/2$ and $v = (1, 0)^\top$, showing $q^R_{0,1} \neq q^R_{1,0}$ in 0-based indexing).
  - Repaired statement: `Papers.arxiv_2312_10577.erratum_right_inte_apprM_repaired` (and `directRightFracApprox_last` in [`DirectBCFD.lean`](Papers/arxiv_2312_10577/DirectBCFD.lean)).

### 2. Sign Omission in the Right-Sided Uniform-Grid Toeplitz Block (Section 2, Remark 2)

- **Printed statement**:
  $$\bm{A}^R_{M-2,M-2} = \left(\bm{A}^L_{M-2,M-2}\right)^\top.$$
- **Discrepancy**: By reflection symmetry on a uniform grid of step $h$, the right-sided quadrature weights satisfy $q^R_{i,j} = q^L_{M+1-i, M+1-j}$. However, in the discrete flux differences (Eqs. (2.16)–(2.19)), the left-sided block has entries proportional to $q^L_{i+1,j} - q^L_{i,j}$ (forward difference in $i$), whereas the right-sided block has entries proportional to $-(q^R_{i+1,j} - q^R_{i,j}) = q^R_{i,j} - q^R_{i+1,j}$ because the right-sided Riemann–Liouville derivative carries a minus sign ($-\frac{d}{dx} I_{x,b}^{2-\alpha}$). Substituting $q^R_{i,j} = q^L_{M+1-i,M+1-j}$ gives
  $$-\bigl(q^R_{i+1,j} - q^R_{i,j}\bigr) = -\bigl(q^L_{M-i, M+1-j} - q^L_{M+1-i, M+1-j}\bigr),$$
  so the $(M - 2) \times (M - 2)$ principal submatrix satisfies $\bm{A}^R_{M-2,M-2} = -\bigl(\bm{A}^L_{M-2,M-2}\bigr)^\top$. In particular, its diagonal entries are $-q_1 < 0$ rather than $+q_1 > 0$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_10577.erratum_remark2_submatrix_printed_ne` (on a uniform 3-cell grid on $[0, 3]$ with $\alpha = 3/2$).
  - Repaired statement: `Papers.arxiv_2312_10577.erratum_remark2_submatrix_repaired` (and `uniformDiffBlockR_submatrix_eq_neg_transpose` in [`UniformToeplitz.lean`](Papers/arxiv_2312_10577/UniformToeplitz.lean)).

### 3. Diffusivity Superscript Typo in the Fast Stiffness Matrix-Vector Product (Section 3, Eq. (3.19))

- **Printed statement**: For $2 \le i \le M - 1$,
  $$(\bm{B}^n \bm{u}^n)_i = \frac{\gamma}{h_i}\bigl[\mathcal{K}^{L,n}_{i+1/2}(g_{i+1}^{f,L,n}-g_i^{f,L,n}) - \mathcal{K}^{L,n}_{i-1/2}(g_i^{f,L,n}-g_{i-1}^{f,L,n})\bigr] + \frac{1-\gamma}{h_i}\bigl[\mathcal{K}^{L,n}_{i+1/2}(g_{i+1}^{f,R,n}-g_i^{f,R,n}) - \mathcal{K}^{R,n}_{i-1/2}(g_i^{f,R,n}-g_{i-1}^{f,R,n})\bigr].$$
- **Discrepancy**: In the second bracket (multiplying $(1 - \gamma)/h_i$), the forward right-fractional flux at $x_{i+1/2}$ uses the right-sided diffusivity $\mathcal{K}^{R,n}_{i+1/2}$ rather than $\mathcal{K}^{L,n}_{i+1/2}$, as required by the flux definition in Eq. (3.16) and as printed in the $i = 1$ boundary equation of Eq. (3.19) ($\mathcal{K}^{R,n}_{3/2}(g_2^{f,R,n} - g_1^{f,R,n})$).
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2312_10577.erratum_fastMatVec_rightDiff_printed_ne` (on a uniform 3-cell grid on $[0, 3]$ with $\alpha = 3/2$, $\gamma = 0$, $K^L \equiv 1$, $K^R \equiv 2$, and $v = (0, 0, 1)^\top$ at interior cell $i = 1$).
  - Repaired statement: `Papers.arxiv_2312_10577.erratum_fastMatVec_rightDiff_repaired` (and `fastStiffnessMul_apply_eq` in [`FastBCFD.lean`](Papers/arxiv_2312_10577/FastBCFD.lean)).
