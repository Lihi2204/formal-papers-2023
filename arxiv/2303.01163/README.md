# Formalization of *A domain splitting strategy for solving PDEs* (`arXiv:2303.01163v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor statement discrepancies in Ken Trotti, *A domain splitting strategy for solving PDEs* (`arXiv:2303.01163v1`, `asdsm.tex`) were identified during formalization, accompanied by explicit counterexamples in `Papers/arxiv_2303_01163/ErrataCounterexamples.lean`:

1. **Index formula in Remark 2.2 (Section 2.2, `asdsm.tex`, lines 403–406)**:
   - *Source statement*: For the $x$-fastest column-major vector ordering $v = [v_{1,1}, v_{2,1}, \dots, v_{N_f^{(x)},1}, v_{1,2}, \dots, v_{N_f^{(x)},N_f^{(y)}}]^{\mathrm{T}}$, Remark 2.2 states that $v_m = v_{i,j}$ with $(i - 1) N_f^{(y)} + j = m$.
   - *Discrepancy & repair*: In the $x$-fastest ordering (which also matches the Kronecker-product layout $I_{N_f^{(y)}} \otimes (\frac{1}{h_x^2} L_{N_f^{(x)}}) + (\frac{1}{h_y^2} L_{N_f^{(y)}}) \otimes I_{N_f^{(x)}}$ in Section 2.3), the 1-based linear position of $(i, j)$ is $(j - 1) N_f^{(x)} + i$; the formula $(i - 1) N_f^{(y)} + j$ transposes the indices and disagrees whenever $N_f^{(x)} \neq N_f^{(y)}$ (for example, at $N_f^{(x)} = 2, N_f^{(y)} = 3, i = 2, j = 1$, where $(1 - 1)\cdot 2 + 2 = 2 \neq 4 = (2 - 1)\cdot 3 + 1$; see `remark_ordering_formula_counterexample`).

2. **Vector dimensions and hole index ranges in Equation (6) (Section 2.3, `asdsm.tex`, lines 458–466)**:
   - *Source statement*: Equation (6) writes $u_{ff} \in \mathbb{R}^{N_f^{(x)} N_f^{(x)}}$, $u_{fc} \in \mathbb{R}^{N_f^{(x)} N_c^{(x)}}$, $u_{cf} \in \mathbb{R}^{N_c^{(x)} N_f^{(x)}}$, $u_{cc} \in \mathbb{R}^{N_c^{(x)} N_c^{(x)}}$, and indexes the hole systems $A_{(ij)} u_{(ij)} = b_{(ij)}$ by $i = 1, \dots, n_x - 1$, $j = 1, \dots, n_y - 1$.
   - *Discrepancy & repair*: For general rectangular grids ($N_f^{(x)} \neq N_f^{(y)}$ or $N_c^{(x)} \neq N_c^{(y)}$), the second factor in each vector dimension is the $y$-grid count ($N_f^{(x)} N_f^{(y)}$, $N_f^{(x)} N_c^{(y)}$, $N_c^{(x)} N_f^{(y)}$, $N_c^{(x)} N_c^{(y)}$), and consistent with Equation (5) (Section 2.1), the $(N_c^{(x)} + 1)(N_c^{(y)} + 1)$ hole subdomains are indexed by $i = 0, \dots, N_c^{(x)}$, $j = 0, \dots, N_c^{(y)}$ (see `linear_systems_nonsquare_and_hole_range_counterexample`).

3. **Nonemptiness hypothesis in Proposition 2.4, Item 5 (Section 2.2, `asdsm.tex`, line 445)**:
   - *Source statement*: Proposition 2.4(5) states without extra hypotheses beyond $N_c^{(x)}, N_f^{(x)}, N_c^{(y)}, N_f^{(y)}, n_x, n_y \in \mathbb{N}$ that every projector has $1$-norm and $\infty$-norm equal to $1$.
   - *Discrepancy & repair*: When a target submesh is empty—for example when $n_x = 1$ (which satisfies $N_f^{(x)} + 1 = 1 \cdot (N_c^{(x)} + 1)$ with empty holes $\Omega^{h_x,h_y}_{holes} = \emptyset$) or $N_c^{(x)} = 0$ (which gives an empty coarse mesh $\Omega^{H_x,H_y} = \emptyset$)—the corresponding projector is a $0 \times (N_f^{(x)} N_f^{(y)})$ matrix whose $1$-norm and $\infty$-norm equal $0$ rather than $1$. Requiring the target submesh to be nonempty ($1 \le N_c^{(x)}, N_c^{(y)}$ and, for $P_{ff}^{holes}$, $2 \le n_x, n_y$) restores the unit norm identities (see `projFFToHoles_norm_zero_when_nx_eq_one` and `projFFToCC_norm_zero_when_ncx_eq_zero`).

## Source & Attribution

- **Title**: *A domain splitting strategy for solving PDEs*
- **Author(s)**: Ken Trotti
- **Copyright**: Copyright © 2023 Ken Trotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01163 (`arXiv:2303.01163v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, discrete operators, algorithms, and theoretical propositions of Ken Trotti's preprint *A domain splitting strategy for solving PDEs* (`arXiv:2303.01163v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Mesh Hierarchy (`Section 2.1` & `Section 3.4`)**: 2D refinement compatibility equations, fine and coarse step lengths, fine/anisotropic/coarse/hole submeshes, nestedness relations, pairwise disjointness of hole subdomains, the skeleton-hole partition of the fine mesh (Proposition 2.1), and the 3D anisotropic plane-mesh intersection property.
- **Grid Ordering & Projectors (`Section 2.2`)**: Column-major vector ordering (Remark 2.2), restriction and prolongation projectors between fine, anisotropic, coarse, and hole subgrids (Definition 2.3), right-invertibility $P P^{\mathrm{T}} = I$, cross-grid composition laws, the fine-grid partition of identity, and induced matrix $1$-norm and $\infty$-norm identities on nonempty target subgrids (Proposition 2.4).
- **Finite-Difference Discretization (`Section 2.3` & `Section 3.3`)**: Kronecker-sum centered finite-difference operators for the 2D advection-diffusion equation, positive definiteness in the pure diffusion regime ($\alpha > 0, \beta = 0$), block-diagonal structure and invertibility of the hole-projected matrix $P_{ff}^{holes} A_{ff} P_{holes}^{ff} = I \otimes A_{(ij)}$ (Remark 2.5), and third-order interior and one-sided boundary second-derivative stencils verified exact through degree-$4$ (and degree-$5$) polynomials.
- **ASDSM Algorithms & Residual Structure (`Section 3`)**: Piecewise-linear nodal spline interpolation, the Skeleton Builder (Algorithm 2), the Hole Filler (Algorithm 3), the two-branch Initial Guess Builder (Algorithm 1), characterization of exactness via skeleton agreement, vanishing of the residual inside all holes regardless of anisotropic discretization (Proposition 3.2 and Remark 3.3), the stencil structure at coarse cross-points versus adjacent skeleton points, and the iterative ASDSM algorithm with per-iteration cross-point selection, optimal nonnegative residual-minimizing step size, monotone non-increasing residual norm, and Proposition 3.2 invariants for all iterates $u^{(k)}$, $k \ge 0$ (Algorithm 4 and Remark 3.4).
- **Numerical Experiments (`Section 4`)**: Empirical Matlab residual plots and runtime benchmarks are outside the scope of theorem proving, though the underlying 2D Poisson and advection-diffusion discretizations and algorithmic updates are formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_01163/Meshes.lean` | 2D and 3D mesh parameters, step sizes, submeshes, Proposition 2.1, and 3D intersection identity. |
| `Papers/arxiv_2303_01163/Projectors.lean` | Grid ordering, restriction/prolongation projectors (Definition 2.3), algebraic identities, and matrix norms (Proposition 2.4). |
| `Papers/arxiv_2303_01163/Discretization.lean` | Kronecker-sum finite-difference operators, hole block-diagonalization (Remark 2.5), and third-order stencils. |
| `Papers/arxiv_2303_01163/AlgorithmAndTheory.lean` | Algorithms 1–4 (`InitialGuess`, `Skeleton`, `Filler`, `ASDSM`), Proposition 3.2, Remark 3.3, and Remark 3.4. |
| `Papers/arxiv_2303_01163/ErrataCounterexamples.lean` | Concrete counterexamples illustrating the source preprint notes in `## Formalization Notes`. |
| `## Formalization Notes` | Formalization notes on minor indexing and boundary-case discrepancies in `arXiv:2303.01163v1`. |
