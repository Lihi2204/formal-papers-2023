# Fractal Nodal Band Structures (`arXiv:2304.09188v1`)

## Source & Attribution

- **Title**: *Fractal Nodal Band Structures*
- **Author(s)**: Marcus Stålhammar, Cristiane Morais Smith
- **Copyright**: Copyright © 2023 Marcus Stålhammar, Cristiane Morais Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.09188 (`arXiv:2304.09188v1`); DOI: https://doi.org/10.1103/PhysRevResearch.5.043043; Phys. Rev. Research 5, 043043 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, constructions, algebraic classifications, spectral degeneracy criteria, and perturbation/periodicity theorems of Marcus Stålhammar and Cristiane Morais Smith, *Fractal Nodal Band Structures* (`arXiv:2304.09188v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical grid visualizations and phenomenological discussions (fractal Hausdorff dimensions, experimental platform proposals, and black-hole/superconductivity analogies in Sections 1 and 5) are outside the theorem scope.

## Module Structure

- **`Papers/arxiv_2304_09188.lean`**: Root umbrella module re-exporting all four paper modules.
- **`Papers/arxiv_2304_09188/MultibrotLemniscate.lean`**: Recursive Multibrot polynomial map $z_{n+1} = z_n^d + c$ (`Eq. (1)`), Bernoulli lemniscate contours $|F_n(x+iy, d)|^2 = r^2$ (`Eq. (2)`), $|d - 1|$-fold rotational symmetry under $(d - 1)$-st roots of unity, and damped Newton iteration $z_{n+1} = z_n - a\,p(z_n)/p'(z_n)$ (`Eq. (11)`).
- **`Papers/arxiv_2304_09188/SymmetriesAndTwoBand.lean`**: Algebraic and geometric characterization of defective second-order exceptional points (`EP2`) versus nondefective degeneracies (`ONP`), Fermi surface ($\mathrm{Re}(E) = 0$) and imaginary Fermi surface ($\mathrm{Im}(E) = 0$) criteria (`Fig. 1`, `Fig. 6`), discrete non-Hermitian symmetries ($\mathcal{PT}$, pseudo-Hermiticity, chiral symmetry, and particle-hole symmetry; `Eqs. (3), (A1)–(A12)`), 2D Multibrot and Newton fractal Hamiltonians (`Eqs. (5), (A13)–(A16)`, `Fig. 4`), and Fermi surface exchange between $(\mathcal{PT}, \mathrm{CS})$ and $(\mathrm{psH}, \mathcal{CP})$.
- **`Papers/arxiv_2304_09188/ThreeDimAndHigherOrder.lean`**: Generic 3D non-Hermitian two-band fractal `EP2` contours (`Eqs. (6)–(7)`, `Fig. 2`), $\mathcal{PT}$-symmetric three-band model `Eqs. (8)–(9)` with full characteristic polynomial classification, bounded-$f_2$ / large-$|\Lambda|$ uniqueness theorems, and defective `EP3` fractal contours (`Fig. 3(a)`), 3D $\mathcal{PT}$-symmetric Hermitian two-band `ONP` contours (`Eq. (10)`), and 3D $\mathcal{PT}$-symmetric `EP2` surfaces (`Fig. 3(b)–(c)`) with nondefective intersections at the origin and $(0, 0, \pi)$.
- **`Papers/arxiv_2304_09188/PerturbationAndPeriodic.lean`**: Stability of 2D $\mathcal{PT}$-symmetric Mandelbrot `EP2` contours (`Eq. (A17)`, `Fig. 7`) under sub-leading, bounded, linear-growth, affine, and constant-shift $\mathcal{PT}$-preserving perturbations, complete gapping of exceptional points under $\mathcal{PT}$-breaking $\epsilon \sigma^y$ perturbations (`Eqs. (A18)–(A19)`), and $2\pi$-periodic 2D $\mathcal{PT}$-symmetric lattice models (`Eqs. (B1)–(B3)`, `Fig. 8`).
- **`PaperLib/LinearAlgebra/Matrix/Pauli.lean`**: Reusable Pauli matrices $\sigma^x, \sigma^y, \sigma^z$, Pauli vector expansion $\mathbf{d} \cdot \boldsymbol{\sigma}$, involution and cyclic anticommutation relations, trace, determinant, Clifford square identity, characteristic polynomial, Hermiticity, discrete conjugations, nilpotency criterion, and complete $2 \times 2$ complex matrix expansion.

## Formalization Notes

1. **Imaginary factor on the $\sigma^y$ component of the affine $\mathcal{PT}$-preserving perturbation (`Main_Resub.tex`, Appendix A.2, Fig. 7(a) caption at line 519 and text at line 526)**:
   - **Source statement**: Under the standing representation $U_{\mathcal{PT}} = \mathbf{1}$ (`Main_Resub.tex`, Section 2, line 140), $\mathcal{PT}$-symmetric Hamiltonians have purely real matrix entries ($H^* = H$), so the $\sigma^y$ term carries an explicit imaginary prefactor $i$ (`Eq. (3)` and `Eq. (A17)`). In Appendix A.2 (`line 526` and `Fig. 7(a)` caption), the perturbation is written as $10^{-1}(\alpha_i + \beta_i k_x + \gamma_i k_y)\sigma^i$ summed over $i = x, y, z$ with real $\alpha_i, \beta_i, \gamma_i \in [0, 1]$, omitting the imaginary factor $i$ on $\sigma^y$.
   - **Discrepancy and counterexample**: Because $\sigma^y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ is purely imaginary, a real nonzero coefficient on $\sigma^y$ fails entrywise reality ($M^* \ne M$), breaks $U_{\mathcal{PT}} = \mathbf{1}$ symmetry, and gaps out all exceptional points by the mechanism of `Eqs. (A18)–(A19)`. In `Papers/arxiv_2304_09188/PerturbationAndPeriodic.lean`, `literalAffinePerturbation` formalizes the literal real-coefficient expression and `map_star_literalAffinePerturbation_iff` proves that it preserves $U_{\mathcal{PT}} = \mathbf{1}$ symmetry if and only if $\alpha_y + \beta_y k_x + \gamma_y k_y = 0$.
   - **Formalized repair**: `affinePTPerturbation` includes the imaginary factor $i$ on $\sigma^y$, preserving $U_{\mathcal{PT}} = \mathbf{1}$ symmetry for all real coefficients, and `exists_affinePT_ep2_on_ray` proves the existence of defective `EP2`s along every ray from the origin for $n \ge 2$ and $\alpha_i, \beta_i, \gamma_i \in [0, 1]$.

2. **Caption parameter note in `Fig. 8` (`Main_Resub.tex`, Appendix B, line 552)**:
   - **Source note**: The caption of `Fig. 8` (`\label{fig:PTper}`, line 552) mentions $r = 2$, whereas `Eqs. (B1)–(B3)` (`lines 539–543`) replace the constant $r$ by $d_{I,y}^p(k_x, k_y) = \cos k_x + \cos k_y$ (which attains maximum modulus $2$ at $(0, 0)$ and $(\pi, \pi)$). `periodicPTFractalHam2D` in `Papers/arxiv_2304_09188/PerturbationAndPeriodic.lean` formalizes the exact periodic Hamiltonian of `Eqs. (B1)–(B3)`.
