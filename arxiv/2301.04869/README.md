# Parallel Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU Architectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, KKT reductions, and parallel automatic-differentiation / Schur-complement algorithms in François Pacaud, Michel Schanen, Sungho Shin, Daniel Adrian Maldonado, and Mihai Anitescu, *"Parallel Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU Architectures"* (`arXiv:2301.04869`, submitted 2023-01-12), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three statement discrepancies were identified in `main.tex` (`arXiv:2301.04869`, 2023-01-12) during formalization. Each discrepancy is accompanied by a compiling counterexample on a concrete block-structured nonlinear program and a amended theorem in `Papers.arxiv_2301_04869`.

### 1. Omitted $\Sigma_u$ and Slack Column in Arrowhead Reordering (`\S2.2`, Eq. `\eqref{eq:kkt:arrowheadsystem}`, `main.tex` lines 420–434)

- **Compiled statement**: When reordering the augmented KKT system `\eqref{eq:kkt:augmented}` into the block-angular arrowhead system `\eqref{eq:kkt:arrowheadsystem}`, the paper writes
  $$A_0 = W_{uu}, \qquad B_i = \begin{bmatrix} W_{x_i u} \\ (G_u^i)^\top \\ (H_u^i)^\top \end{bmatrix}^\top.$$
- **Note**: In `\eqref{eq:kkt:augmented}`, the `(u, u)` diagonal block of $W + \Sigma_p$ is $W_{uu} + \Sigma_u$, and each diagonal block $A_i$ has four row/column blocks ordered $(x_i, s_i, y_i, z_i)$. Thus $A_0$ must include $+\Sigma_u$ and $B_i$ must have four column blocks $\begin{bmatrix} W_{x_i u}^\top & 0 & (G_u^i)^\top & (H_u^i)^\top \end{bmatrix}$ (with a zero block in the $s_i$ slot).
- **Counterexample and formalization**: `Papers.arxiv_2301_04869.exists_counterexample_paperArrowhead_ne_augmented` (`Papers/arxiv_2301_04869/KKTArrowhead.lean`) constructs a concrete `BlockNLP 1 1 1 1` instance with strictly positive barrier scalings and invertible state Jacobian where an augmented KKT solution fails the unperturbed `A_0 = W_{uu}` equation. `IsArrowheadKKTSol` restores $A_0 = W_{uu} + \Sigma_u$ and the four-block $B_i$, and `isAugmentedKKTSol_iff_isArrowheadKKTSol` proves exact equivalence with `IsAugmentedKKTSol`.

### 2. Omitted Primal Barrier Diagonal $\Sigma_p$ in Condensation-Reduction (`\S2.3.2`, `main.tex` lines 537–546; Proposition `\ref{prop:reduction}`, Eq. `\eqref{eq:kkt:reduced}`, lines 581–595; Eq. `\eqref{eq:kkt:blockangularcondensed}` and Proposition at lines 618–682)

- **Compiled statement**: Although Eq. `\eqref{eq:kkt:condensed}` includes the primal barrier diagonal $\Sigma_p = \mathrm{diag}(\Sigma_{x_1}, \dots, \Sigma_{x_N}, \Sigma_u)$ in $K + \Sigma_p$, the block-expanded condensed system (`main.tex` lines 537–546), Proposition `\ref{prop:reduction}` (`\eqref{eq:kkt:reduced}`, lines 581–595), and the condensed block-angular Schur-complement formula (`\eqref{eq:kkt:blockangularcondensed}` and Proposition at lines 633–682) omit $\Sigma_p$, writing $K_{x_i x_i}$, $K_{uu}$, and $\widehat{K}_{uu} = Z^\top K Z$ instead of $\widetilde{K}_{x_i x_i} = K_{x_i x_i} + \Sigma_{x_i}$, $\widetilde{K}_{uu} = K_{uu} + \Sigma_u$, and $\widehat{K}_{uu} = Z^\top (K + \Sigma_p) Z$. (In addition, `main.tex` line 542 prints $(G_u^1)^\top$ in the final column instead of $(G_u^N)^\top$.)
- **Note**: Whenever $\Sigma_{x_i} \ne 0$ or $\Sigma_u \ne 0$ (as holds at every interior-point iteration), the reduced matrix and recovery equations must use $\widetilde{K} = K + \Sigma_p$.
- **Counterexample and formalization**: `Papers.arxiv_2301_04869.exists_counterexample_paperCondensedUnperturbed_ne_condensed` (`Papers/arxiv_2301_04869/CondensationReduction.lean`) constructs a concrete `BlockNLP 1 1 1 1` instance with strictly positive barrier scalings and invertible state Jacobian where a solution of `\eqref{eq:kkt:condensed}` fails the unperturbed $Z^\top K Z$ reduced equation. `condensedMatrix_add_diag_block`, `reducedMatrix`, `isCondensedKKTSol_iff_reduced`, and `schurComplement_condensedBlock_eq_reducedMatrix` formalize the repaired equivalence with $K + \Sigma_p$.

### 3. Missing Transpose on $G_u^{1:M}$ in Step 3 of Local Reduction (`\S3.2`, `main.tex` line 1063)

- **Compiled statement**: Step 3 of the batched local Schur-complement reduction computes
  $$\widehat{K}_{uu}^{1:M} V = L_u - G_u^{1:M} (G_x^{1:M})^{-\top} L_x.$$
- **Note**: Since $G_u^{1:M} \in \mathbb{R}^{M n_x \times n_u}$, $(G_x^{1:M})^{-\top} L_x \in \mathbb{R}^{M n_x \times n_{\mathrm{batch}}}$, and $L_u \in \mathbb{R}^{n_u \times n_{\mathrm{batch}}}$, the product $G_u^{1:M} (G_x^{1:M})^{-\top}$ is not conformable when $n_u \ne M n_x$, and even when $M n_x = n_u$ it differs from the true Schur complement $Z^\top K^{1:M} Z V = L_u - (G_u^{1:M})^\top (G_x^{1:M})^{-\top} L_x$ whenever $G_u^{1:M}$ is not symmetric.
- **Counterexample and formalization**: `Papers.arxiv_2301_04869.exists_counterexample_paperLocalReductionStep3_wrong` (`Papers/arxiv_2301_04869/ParallelImplementation.lean`) constructs a feasible $C^\infty$ `BlockNLP 1 2 2 1` instance ($M n_x = n_u = 2$) where `paperLocalReductionStep3Wrong` disagrees with `localReducedMul`. `localReducedMul_eq` proves the identity using $(G_u^{1:M})^\top (G_x^{1:M})^{-\top} L_x$.

## Source & Attribution

- **Title**: *Parallel Interior-Point Solver for Block-Structured Nonlinear Programs on SIMD/GPU Architectures*
- **Author(s)**: François Pacaud, Michel Schanen, Sungho Shin, Daniel Adrian Maldonado, Mihai Anitescu
- **Copyright**: Copyright © 2023 François Pacaud, Michel Schanen, Sungho Shin, Daniel Adrian Maldonado, Mihai Anitescu (retained under CC BY 4.0). The manuscript also notes U.S. Government rights under DOE Contract No. DE-AC02-06CH11357 (UChicago Argonne, LLC, Operator of Argonne National Laboratory).
- **Source**: https://arxiv.org/abs/2301.04869 (`arXiv:2301.04869v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Covered mathematical content**: All mathematical definitions, equivalences, propositions, and algorithmic identities in Sections 2 and 3 of `arXiv:2301.04869` (`main.tex`), proved unconditionally under standard Lean axioms:
  1. **Block-structured NLPs & formulations (`\S2.1`)**: Partially separable scenario programs (`\eqref{eq:originalproblem}`), separable replicated-control reformulation, slack standard form (`\eqref{eq:slackedproblem}`), extended Lagrangian (`\eqref{eq:lagrangian}`), and block-angular Jacobian/Hessian decompositions (`G`, `H`, `W`).
  2. **KKT systems & arrowhead reordering (`\S2.2`)**: Full-space KKT conditions (`\eqref{eq:kkt:fullspace}`), barrier homotopy system (`\mu > 0`), augmented linear KKT system (`\eqref{eq:kkt:augmented}`), and repaired block-angular arrowhead reordering (`\eqref{eq:kkt:arrowheadsystem}`).
  3. **Condensation & Schur-complement reduction (`\S2.3`)**: Elimination of inequality and slack variables into the condensed KKT system (`\eqref{eq:kkt:condensed}`), block-angular structure of `K = W + H^\top \Sigma_s H` (`\eqref{eq:k_arrowhead}`), Schur-complement reduction to the `n_u \times n_u` system (`\eqref{eq:kkt:reduced}`, `\eqref{eq:kkt:blockangularcondensed}`, `\eqref{eq:proof:invertiblematrix}`), and a concrete nonlinear `C^\infty` witness jointly satisfying LICQ, homotopy KKT, and state-Jacobian invertibility.
  4. **Parallel AD & distributed Schur assembly (`\S3`, Figures 2–3)**: Shared-AST batched evaluation via sparse matrix-matrix products (`\eqref{eq:AST}`–`\eqref{eq:eval:block}`), vector forward-mode dual propagation with Curtis–Powell–Reid column compression (`\eqref{eq:eval:blockjac}`), forward-over-reverse second-order adjoints with symmetric Hessian coloring, coarse `P`-rank scenario partitioning (`N = P \cdot M`), sparse LU backsolve `Q U^{-1} L^{-1} P b`, three-step local reduction, and global `MPI_Allreduce` summation.
- **Boundary**: Section 4 reports empirical GPU/MPI runtime and memory benchmarks on MATPOWER optimal power flow instances (`case118`, `case1354pegase`, `case2869pegase`, `case9241pegase`) and contains no additional mathematical theorems.
- **Source discrepancies**: Three typographical omissions in displayed equations of `arXiv:2301.04869` (omission of `\Sigma_u` and the slack block column in `\eqref{eq:kkt:arrowheadsystem}`, omission of the primal barrier diagonal `\Sigma_p` in `\S2.3.2` / `\eqref{eq:kkt:reduced}` / `\eqref{eq:kkt:blockangularcondensed}`, and an omitted transpose on `G_u^{1:M}` in Step 3 of the local reduction in `\S3.2`) are documented with concrete compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2301_04869.ProblemFormulation`](Papers/arxiv_2301_04869/ProblemFormulation.lean) | `\S2.1` | `BlockNLP`, `originalProgram`, `IsReplicatedFeasible`, `slackedProgram`, `lagrangian`, `eqJacobian`, `ineqJacobian`, `lagrangianHessian`, and block decompositions. |
| [`Papers.arxiv_2301_04869.KKTArrowhead`](Papers/arxiv_2301_04869/KKTArrowhead.lean) | `\S2.2` | `IsFullSpaceKKT`, `IsHomotopyKKT`, `IsAugmentedKKTSol`, repaired `IsArrowheadKKTSol`, `isAugmentedKKTSol_iff_isArrowheadKKTSol`, and `exists_counterexample_paperArrowhead_ne_augmented`. |
| [`Papers.arxiv_2301_04869.CondensationReduction`](Papers/arxiv_2301_04869/CondensationReduction.lean) | `\S2.3` | `condensedMatrix`, `IsCondensedKKTSol`, `isAugmentedKKTSol_iff_isCondensedKKTSol`, `reductionMatrix`, `reducedMatrix`, `schurComplement_condensedBlock_eq_reducedMatrix`, `isCondensedKKTSol_iff_reduced`, `exists_counterexample_paperCondensedUnperturbed_ne_condensed`, and `exists_joint_nonvacuity_nonlinear_two_two_one_two`. |
| [`Papers.arxiv_2301_04869.ParallelImplementation`](Papers/arxiv_2301_04869/ParallelImplementation.lean) | `\S3`, Figs. 2–3 | `sharedASTBlockNLP`, `evalBatchEq_eq_mul_evalBatchPsi`, `evalBatchEqJacDual`, `recoverColCompressed_evalBatchEqJacDual_eq`, `forwardOverReverseAD_blockLag_matrix`, `sparseLU_inv_eq`, `localReducedMul_eq`, `exists_counterexample_paperLocalReductionStep3_wrong`, `sum_rankReduced_eq_globalReduced`, and `fig3_allReduce_four_gpus`. |
| [`Papers.arxiv_2301_04869`](Papers/arxiv_2301_04869/) | All | Root module re-exporting all four formalization modules. |
