# Bell Polynomial Approach and Wronskian Technique to Good Boussinesq Equation (`arXiv:2305.06853v1`)

## Formalization Notes

All items below refer to compiled statements in `main.tex` (`arXiv:2305.06853v1`, Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and Wronskian Technique to Good Boussinesq Equation"*).

### 1. Signed vs. Absolute-Value Phase Shift in Multi-Soliton Solutions (Section 3.2, Eqs. (3.7) and (3.10))

- **Source location**: `main.tex`, Section 3.2, lines 302 and 330 (Eqs. (3.7) and (3.10)).
- **Note**: In Eq. (3.9) (line 314), the two-soliton interaction coefficient is written without absolute values as
  $$e^{A_{12}} = -\frac{(w_1 - w_2)^2 - (k_1 - k_2)^2 + \frac{1}{3}(k_1 - k_2)^4}{(w_1 + w_2)^2 - (k_1 + k_2)^2 + \frac{1}{3}(k_1 + k_2)^4},$$
  whereas Eq. (3.7) (line 302) and Eq. (3.10) (line 330) insert an absolute value inside the logarithm:
  $$A_{ij} = \log \left| -\frac{(w_i - w_j)^2 - (k_i - k_j)^2 + \frac{1}{3}(k_i - k_j)^4}{(w_i + w_j)^2 - (k_i + k_j)^2 + \frac{1}{3}(k_i + k_j)^4} \right|.$$
  For real dispersion parameters $w_i^2 = k_i^2(1 - \frac{1}{3} k_i^2)$, the signed interaction ratio $c_{ij}$ can be strictly negative (on a formal solution branch with negative $e^{A_{ij}}$), in which case $\exp(\log |c_{ij}|) = |c_{ij}| = -c_{ij}$ flips the sign of the interaction term and fails to solve the Hirota bilinear equation (3.6) and the Good Boussinesq equation (1.1).
- **Formalization & counterexample**:
  - [`Papers.arxiv_2305_06853.twoSolitonTau_solves_bilinear`](Papers/arxiv_2305_06853/BilinearSolitons.lean) and [`Papers.arxiv_2305_06853.threeSolitonTau_solves_bilinear`](Papers/arxiv_2305_06853/BilinearSolitons.lean) prove that the $\tau$-function built directly from the signed interaction ratios $c_{ij}$ (requiring $c_{ij} > 0$ when written as $e^{A_{ij}}$ with $A_{ij} = \ln c_{ij}$) solves the Hirota bilinear equation and yields an exact solution of the Good Boussinesq equation (`twoSolitonSolution_isGoodBoussinesq`, `threeSolitonSolution_isGoodBoussinesq`).
  - [`Papers.arxiv_2305_06853.erratum_twoSoliton_abs_phaseShift_counterexample`](Papers/arxiv_2305_06853/BilinearSolitons.lean) constructs an explicit parameter pair $(k_1, w_1) = (1, \sqrt{2/3})$ and $(k_2, w_2) = (1, -\sqrt{2/3})$ satisfying the dispersion relation $w_i^2 = k_i^2(1 - \frac{1}{3} k_i^2)$ with signed interaction ratio $c_{12} = -2$, and proves that the absolute-value variant `nSolitonTauAbs` violates the Hirota bilinear equation at $(0, 0)$ (residual $32/3 \neq 0$) and that `nSolitonSolutionAbs` violates the Good Boussinesq equation at $(0, 0)$ (residual $-256/625 \neq 0$).

### 2. Two-Field Conservation Form and Spectral Conservation-Law Hierarchy (Section 3.4, Eqs. (3.23), (3.27), (3.31), and (3.32)–(3.35))

- **Source location**: `main.tex`, Section 3.4, lines 402, 419, 431, and 434–445 (Eqs. (3.23), (3.27), (3.31), and (3.32)–(3.35)).
- **Note**:
  1. **Second coupled equation (Eq. (3.23), line 402)**: Rewriting Eq. (3.17) ($\frac{2}{3}\mathcal{Y}_{3x}(v, w) - 2\mathcal{Y}_x(v, w) + 2\lambda\mathcal{Y}_x(v, w) - 2\mathcal{Y}_{xt}(v, w) = 0$) in conservation form replaces $\partial_x \mathcal{Y}_{xt}(v, w)$ by $\partial_t \mathcal{Y}_{2x}(v, w)$. However, $\mathcal{Y}_{xt}(v, w) = w_{xt} + v_x v_t$ and $\mathcal{Y}_{2x}(v, w) = w_{2x} + v_x^2$, so
     $$\partial_x \mathcal{Y}_{xt}(v, w) - \partial_t \mathcal{Y}_{2x}(v, w) = v_t v_{xx} - v_x v_{xt},$$
     which does not vanish in general on solutions of the coupled binary Bell system (Eqs. (3.16)–(3.17)).
  2. **Divergence equation and flux formulas (Eqs. (3.27), (3.31), (3.32)–(3.35), lines 419–445)**: Substituting Eq. (3.25) into Eq. (3.23) drops the $2\eta^2\eta_x$ term and flips signs in Eq. (3.27); the quadratic sum in Eq. (3.31) uses $k=1,\dots,n$ without defining $I_0$; and substituting $\lambda = \varepsilon^2$ into Eq. (3.27) leaves $\lambda$ unexpanded in Eqs. (3.34)–(3.35) while giving $F_1 = 2 I_2 = \frac{1}{2} u_x + \frac{1}{2} \partial_x^{-1} u_t$ (Eq. (3.33)). Since $I_1 = -\frac{1}{2} u$, one has
     $$I_{1,t} + F_{1,x} = -\frac{1}{2} u_t + \frac{1}{2} u_{xx} + \frac{1}{2} u_t = \frac{1}{2} u_{xx},$$
     which is nonzero whenever $u_{xx} \neq 0$.
- **Formalization & counterexamples**:
  - [`Papers.arxiv_2305_06853.twoField_conservation_discrepancy`](Papers/arxiv_2305_06853/ConservationLaws.lean) proves the exact identity $\partial_x \mathcal{Y}_{xt}(v, w) - \partial_t \mathcal{Y}_{2x}(v, w) = v_t v_{xx} - v_x v_{xt}$ and exhibits smooth solutions $(v, w)$ of `IsBinaryBellBacklundPair 1 v w` for which the left-hand side of Eq. (3.23) equals $3/16 \neq 0$ at $(0, 0)$.
  - [`Papers.arxiv_2305_06853.erratum_conservation_F1_counterexample`](Papers/arxiv_2305_06853/ConservationLaws.lean) proves $I_{1,t} + F_{1,x} = \frac{1}{2} u_{xx}$ for the paper's Eq. (3.33) flux and exhibits a smooth 1-soliton solution of the Good Boussinesq equation for which $I_{1,t} + F_{1,x} = -1/8 \neq 0$ at $(0, 0)$.
  - [`Papers.arxiv_2305_06853.riccati_conservation_law`](Papers/arxiv_2305_06853/ConservationLaws.lean) formalizes the valid Riccati conservation form of Eq. (3.26), and [`Papers.arxiv_2305_06853.boussinesq_riccati_conservation_hierarchy`](Papers/arxiv_2305_06853/ConservationLaws.lean) constructs the exact infinite local conservation-law hierarchy $\partial_t I_n + \partial_x F_n = 0$ ($n \ge 1$) from the third-order spectral Riccati equation of the Good Boussinesq Lax pair (with $I_1 = -\frac{1}{2} u$, $F_1 = \frac{1}{2} \partial_x^{-1} u_t$, and $I_2 = \frac{1}{4} u_x + \frac{1}{4} \partial_x^{-1} u_t$).

## Source & Attribution

- **Title**: *Bell Polynomial Approach and Wronskian Technique to Good Boussinesq Equation*
- **Author(s)**: Xiaotian Dai, Zhenyun Qin
- **Copyright**: Copyright © 2023 Xiaotian Dai, Zhenyun Qin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06853 (`arXiv:2305.06853v1`); arXiv nlin.SI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository contains a Lean 4 formalization of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematics**:
  1. **Good and well-posed Boussinesq equations (Section 1)**: Definitions of the Good Boussinesq equation $u_{tt} - u_{xx} + (u^2)_{xx} + \frac{1}{3} u_{xxxx} = 0$ (Eq. (1.1)), the well-posed Boussinesq equation $U_{TT} - U_{XX} + U_{XXXX} + (U^2)_{XX} = 0$ (Eq. (1.2)), and their scaling equivalence under $U(X, T) = u(X/\sqrt{3}, T/\sqrt{3})$.
  2. **Multidimensional and binary Bell polynomials (Section 2)**: Definitions of multidimensional Bell polynomials $Y_{n_1 x_1, \dots, n_l x_l}(y)$ (Eq. (2.1)), binary Bell polynomials $\mathcal{Y}_{n_1 x_1, \dots, n_l x_l}(v, w)$ (Eq. (2.3)), $P$-polynomials $P_{n_1 x_1, \dots, n_l x_l}(q)$ (Eq. (2.8)), Hirota $D$-operators (Eq. (2.6)), logarithmic relations (Proposition 2.3, Eqs. (2.5) and (2.7)), binomial $P$–$Y$ convolution decomposition (Proposition 2.4, Eq. (2.10)), Hopf–Cole linearization (Proposition 2.5, Eq. (2.11)), and explicit low-order 2D expansions.
  3. **Bilinear representation and $n$-soliton solutions (Sections 3.1–3.2)**: Homogeneous balance ($m = 2$, Eq. (3.1)), potential reduction $u = q_{xx} = 2 (\ln F)_{xx}$ (Eqs. (3.2)–(3.5)), bilinear equation $(D_t^2 - D_x^2 + \frac{1}{3} D_x^4) F \cdot F = 0$ (Eq. (3.6)), general $n$-soliton $\tau$-function (Eq. (3.7)), explicit $1$-, $2$-, and $3$-soliton formulas (Eqs. (3.8)–(3.10)), and direct PDE verification for $n = 1, 2, 3$. (Numerical visualization plots in Figure 3.1 / `p2.3.png` depict two-soliton overtaking profiles and are outside the formal mathematical statements.)
  4. **Bilinear Bäcklund transformation, Lax pair, and conservation laws (Sections 3.3–3.4)**: Two-field difference identity (Eqs. (3.11)–(3.15)), coupled binary Bell and Hirota bilinear Bäcklund systems (Eqs. (3.16)–(3.19)), Hopf–Cole linearization, Lax pair and compatibility condition (Eqs. (3.20)–(3.21)), Riccati conservation law (Eq. (3.26)), and the infinite local conservation-law hierarchy derived from the third-order spectral Riccati equation.
  5. **$n$-order Wronskian determinant solutions (Section 4)**: Four-column Grassmann–Plücker relation (Lemma 4.1, Eq. (4.2)), row/column/cofactor determinant derivative identities (Lemma 4.2, Eq. (4.3)), Wronskian differential identities (Eqs. (4.4)–(4.5)), Lax-pair reduction at $(u, \lambda) = (0, 0)$ (Eqs. (4.6)–(4.7)), and the proof that $F = W(\psi_1, \dots, \psi_n)$ solves the bilinear Boussinesq equation for every $n \in \mathbb{N}$ (Theorem 4.3, Eqs. (4.8)–(4.12)).
- **Source discrepancies**: Two compiled-source discrepancies in Sections 3.2 and 3.4 are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2305_06853.lean`](Papers/arxiv_2305_06853/): Public umbrella exporting all formalization modules.
- [`Papers/arxiv_2305_06853/BellFoundations.lean`](Papers/arxiv_2305_06853/BellFoundations.lean): Sections 1, 2, and 3.1 (Good and well-posed Boussinesq equations, Bell/binary Bell/$P$-polynomial identities, and Hirota bilinear representation).
- [`Papers/arxiv_2305_06853/BilinearSolitons.lean`](Papers/arxiv_2305_06853/BilinearSolitons.lean): Section 3.2 ($n$-soliton $\tau$-function, explicit $1$-, $2$-, and $3$-soliton solutions, and phase-shift formalization note counterexample).
- [`Papers/arxiv_2305_06853/BacklundLax.lean`](Papers/arxiv_2305_06853/BacklundLax.lean): Section 3.3 (two-field difference identity, bilinear Bäcklund transformation, Hopf–Cole linearization, and Lax pair compatibility).
- [`Papers/arxiv_2305_06853/ConservationLaws.lean`](Papers/arxiv_2305_06853/ConservationLaws.lean): Section 3.4 (Riccati conservation law, source formula counterexamples, and repaired infinite spectral conservation-law hierarchy).
- [`Papers/arxiv_2305_06853/WronskianSolutions.lean`](Papers/arxiv_2305_06853/WronskianSolutions.lean): Section 4 (Plücker identity, cofactor derivative identities, Wronskian differential identities, and $n$-order Wronskian solutions).
- Reusable library modules in `PaperLib/Analysis/PDE/Integrable/`: `MultiIndexBell.lean`, `BinaryBell.lean`, `PluckerDeterminants.lean`, and `WronskianCalculus.lean`.
