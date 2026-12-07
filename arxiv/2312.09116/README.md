# Numerical Computation of Non-Equilateral Quantum Graph Spectra (`arXiv:2312.09116v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statements in Chong-Son Dröge and Anna Weller, *"Numerical Computation of Non-Equilateral Quantum Graph Spectra"* (`arXiv:2312.09116v1`, CC BY 4.0), that require a corrected index range when formalized as stated.

### 1. Missing $k = 0$ Branch in the Equilateral Vertex Eigenvalue Formula (`\eqref{eq:vertex_eigenvalue_rule}`)

- **Compiled Location**: `main.tex`, Section 4, Equation `\eqref{eq:vertex_eigenvalue_rule}`, lines 357–366.
- **Original Statement**: For an equilateral quantum graph of edge length $\ell > 0$ and a nonzero eigenvalue $\mu \in (0, 2]$ of the harmonic graph Laplacian $\Delta_{\mathcal{G}}$, the text expresses the corresponding non-Dirichlet quantum graph eigenvalues $\lambda$ via the branches
  $$\lambda_{\mu, k} = \begin{cases} \left(\frac{\arccos(1 - \mu) + k\pi}{\ell}\right)^2, & k \text{ even}, \\ \left(\frac{\arccos(1 - \mu) - (k + 1)\pi}{\ell}\right)^2, & k \text{ odd}, \end{cases}$$
  for $k = 1, 2, 3, \dots$.
- **Mathematical Issue**: Restricting $k$ to positive integers $k \ge 1$ excludes the fundamental ($k = 0$, even) branch
  $$\lambda_{\mu, 0} = \left(\frac{\arccos(1 - \mu)}{\ell}\right)^2 \in \left[0, \left(\frac{\pi}{\ell}\right)^2\right].$$
  Specifically, for every $k \ge 1$, either $k \ge 2$ is even (giving $\sqrt{\lambda_{\mu, k}}\,\ell = \arccos(1 - \mu) + k\pi \ge 2\pi > \pi$) or $k \ge 1$ is odd (giving $\sqrt{\lambda_{\mu, k}}\,\ell = (k + 1)\pi - \arccos(1 - \mu) \ge 2\pi - \pi = \pi$), so no branch with $k \ge 1$ can lie in $(0, (\pi/\ell)^2)$. Yet every connected non-bipartite equilateral graph has harmonic Laplacian eigenvalues $\mu \in (0, 2)$ that generate non-Dirichlet quantum graph eigenvalues in $(0, (\pi/\ell)^2)$.
- **Formalized Counterexample**: [`exists_k4_eigenvalue_not_pos_branch`](Papers/arxiv_2312_09116/EquilateralApproximation.lean) instantiates the equilateral complete graph $K_4$ with $\ell = 1$ (which satisfies every standing assumption in the paper) and proves that $\lambda_0 = \arccos(-1/3)^2 \in (0, \pi^2)$ is a non-Dirichlet Neumann–Kirchhoff eigenvalue (corresponding to the harmonic Laplacian eigenvalue $\mu = 4/3$), equals `vertexEigenvalueBranch 1 (4 / 3) 0`, and differs from `vertexEigenvalueBranch 1 (4 / 3) k` for every $k \ge 1$.
- **Formalization**: Extend the branch index set from $k \in \mathbb{N}_+ = \{1, 2, 3, \dots\}$ to $k \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$. With $k \in \mathbb{N}_0$, [`one_sub_cos_sqrt_vertexEigenvalueBranch`](Papers/arxiv_2312_09116/EquilateralApproximation.lean) and [`exists_nat_vertexEigenvalueBranch_eq`](Papers/arxiv_2312_09116/EquilateralApproximation.lean) prove that the branches $\lambda_{\mu, k}$ ($k \in \mathbb{N}_0$) recover every non-Dirichlet Neumann–Kirchhoff eigenvalue $\lambda \ge 0$ of an equilateral quantum graph.

## Source & Attribution

- **Title**: *Numerical Computation of Non-Equilateral Quantum Graph Spectra*
- **Author(s)**: Chong-Son Dröge, Anna Weller
- **Copyright**: Copyright © 2023 Chong-Son Dröge, Anna Weller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09116 (`arXiv:2312.09116v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, constructions, and theorems in Chong-Son Dröge and Anna Weller, *"Numerical Computation of Non-Equilateral Quantum Graph Spectra"* (`arXiv:2312.09116v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2312_09116` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `Matrix`, `MetricGraph`, `MetricGraph.FormDomain`, `MetricGraph.OperatorDomain`, `MetricGraph.schrodingerEigval`, `SimpleGraph.normLapMatrix`).

## Module Map

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| [`HarmonicLaplacian.lean`](Papers/arxiv_2312_09116/HarmonicLaplacian.lean) | Section 2 (`\label{sec:background}`, Theorem 1) | Harmonic graph Laplacian $\Delta_{\mathcal{G}} = \mathbf{I} - \mathbf{D}^{-1}\mathbf{A}$, similarity $\mathbf{D}^{-1/2}\mathcal{L}\mathbf{D}^{1/2} = \Delta_{\mathcal{G}}$, characteristic polynomial identity, and spectral equivalence (`harmLapMatrix_similar_and_spectrum`), plus $K_4$ and star-graph witnesses. |
| [`QuantumGraphNEP.lean`](Papers/arxiv_2312_09116/QuantumGraphNEP.lean) | Sections 2.2 & 3 (`\label{sec:quantum_graph_spectra}`, Theorem 2, Remark 1) | Neumann–Kirchhoff quantum graph eigenvalue problem (`IsNKEigenvalue`), equivalence with `FormDomain` and `schrodingerEigval`, simplicity of ground state $0$ on connected graphs (`connected_schrodingerEigval_one_pos`), and vertex-reduced nonlinear eigenvalue problem $\mathbf{H}(\lambda)\mathbf{x} = \mathbf{0}$ outside the Dirichlet edge spectrum (`isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero`, `isNKEigenvalue_iff_det_nepMatrix_eq_zero`). |
| [`NewtonTraceNEP.lean`](Papers/arxiv_2312_09116/NewtonTraceNEP.lean) | Sections 3 & 5.2 (`\eqref{eq:New_trace_iteration}`, stopping criterion) | Analytic derivative $\mathbf{H}'(z)$ (`hasDerivAt_nepMatrix`), Jacobi determinant-derivative trace identity for Newton–trace iteration (`newtonStep_det_nepMatrix_eq_trace`), reciprocal $\ell_\infty$ condition number $\kappa^{-1}(\mathbf{H}(z)) := (\mathbf{H}(z).\mathrm{linftyCondNumber})^{-1} \in (0, 1]$ (`inv_linftyCondNumber_nepMatrix_eq_zero_iff`, `inv_linftyCondNumber_nepMatrix_pos_le_one_of_not_isNKEigenvalue`), and non-vacuous $K_3$ witness. |
| [`GraphCleaning.lean`](Papers/arxiv_2312_09116/GraphCleaning.lean) | Section 4 (Definition 1 & Theorem 4 setup) | Invariance of Neumann–Kirchhoff eigenvalues and Courant–Fischer variational eigenvalues under quadratic-form equivalences (`isNKEigenvalue_iff_of_formEquiv`, `schrodingerEigval_eq_of_formEquiv`) and combinatorial metric-graph isomorphisms (`combIso_isNKEigenvalue_iff`, `combIso_schrodingerEigval_eq`). |
| [`SubdivideEdge.lean`](Papers/arxiv_2312_09116/SubdivideEdge.lean) | Section 4 (Definition 1 & Theorem 4) | Single-edge subdivision invariance (`isNKEigenvalue_subdivideEdge_iff`, `schrodingerEigval_subdivideEdge_eq`) and degree-2 vertex suppression invariance (`suppressDegreeTwoVertex`, `isNKEigenvalue_suppress_degree_two_iff`, `schrodingerEigval_suppress_degree_two_eq`). |
| [`EdgeSubdivision.lean`](Papers/arxiv_2312_09116/EdgeSubdivision.lean) | Section 4 (Definition 1 & Theorem 4 iterated) | Iterated $N$-edge subdivision `subdivideEdges` for arbitrary counts $N : E \to \mathbb{N}_+$ (`isNKEigenvalue_subdivideEdges_iff`, `schrodingerEigval_subdivideEdges_eq`), iterated degree-2 vertex cleaning $\mathrm{clean}(\Gamma)$ (`exists_cleaned_metricGraph`, `exists_cleaned_metricGraph_of_isPreconnected_exists_deg_ne_two`), and 3-cycle cleaning boundary witness. |
| [`EquilateralApproximation.lean`](Papers/arxiv_2312_09116/EquilateralApproximation.lean) | Sections 4 & 5.1 (Theorem 3, Definitions 2–4, Algorithm 1, Figures 1–2) | Equilateral quantum graph spectrum in terms of $\Delta_{\mathcal{G}}$ (`equilateral_isNKEigenvalue_iff_harmLapEigenvalue`), vertex eigenvalue branch rule $\lambda_{\mu, k}$ for $k \in \mathbb{N}_0$ (`vertexEigenvalueBranch`, `exists_nat_vertexEigenvalueBranch_eq`, and $K_4$ ground-branch witness `exists_k4_eigenvalue_not_pos_branch`), GCD integer and rational exact equilateral representations, irrational edge-length ratio obstruction, Definitions 2–4, Algorithm 1 floor/ceil approximations, $\ell_2$ convergence, and Figures 1–2 witnesses. |
| [`EigenvalueBounds.lean`](Papers/arxiv_2312_09116/EigenvalueBounds.lean) | Sections 4 & 5 (Monotonicity, Floor/Ceil Sandwich, Newton–Trace Init, Nested Iteration) | Edge-length scaling (`withEdgeLenFormDomainEquiv`, `schrodingerEigval_withEdgeLen_sandwich`) and monotone eigenvalue decrease under edge lengthening (`schrodingerEigval_withEdgeLen_le`), two-sided floor/ceil eigenvalue sandwich $\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \le \lambda_k(\Gamma) \le \lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h})$ and convergence as $h \to 0^+$ (`floor_ceil_schrodingerEigval_sandwich`, `tendsto_floorApproxGraph_schrodingerEigval`, `tendsto_ceilApproxGraph_schrodingerEigval`), Newton–trace initial guess `newtonInitGuess`, nested iteration shift `nestedIterationShift`, quality criterion `passesFloorCeilQualityCriterion`, and joint irrational-ratio witness. |

## Scope & Notes

- **Axioms**: Every theorem in `Papers/arxiv_2312_09116/` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Note**: Section 4 (`\eqref{eq:vertex_eigenvalue_rule}`, `main.tex` lines 358–364) indexes the vertex eigenvalue branches by $k = 1, 2, 3, \dots$, omitting the ground branch $k = 0$ ($\lambda_{\mu, 0} = (\arccos(1 - \mu)/\ell)^2 \in [0, (\pi/\ell)^2]$). See `## Formalization Notes` for the $K_4$ counterexample and sharp $k \in \mathbb{N}_0$ repair.
- **Numerical Experiments Boundary**: Sections 5.1–5.3 of `arXiv:2312.09116v1` also report empirical `Julia` floating-point iteration counts and plots (Tables 1–2 and Figures 3–5) on random Barabási–Albert graphs. All underlying mathematical definitions, formulas, eigenvalue bounds, convergence limits, initial-guess formulas, nested-iteration shifts, and stopping/quality criteria are formalized; empirical floating-point runtime timings and random-seed plots are not mathematical theorems.
