# Representing Edge Flows on Graphs via Sparse Cell Complexes (`arXiv:2309.01632`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, discrete Hodge-theoretic results, NP-hardness theorem, spanning-tree cycle-basis theory, candidate-search heuristics, and worst-case complexity bounds from Josef Hoppe and Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes* (`arXiv:2309.01632`).

All formalized statements are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Numerical experiments (Section 6 and Appendix F) are empirical evaluations and are outside the scope of formal proof.

## Source & Attribution

- **Title**: *Representing Edge Flows on Graphs via Sparse Cell Complexes*
- **Author(s)**: Josef Hoppe, Michael T. Schaub
- **Copyright**: Copyright © 2023 Josef Hoppe, Michael T. Schaub (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01632 (`arXiv:2309.01632`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2309_01632` and are re-exported by `Papers/arxiv_2309_01632.lean`:

- [`Papers/arxiv_2309_01632/CellComplex.lean`](Papers/arxiv_2309_01632/CellComplex.lean) — Reference edge orientations (`EdgeOrientation`), isometric reorientation (`reorientFlow`), oriented simple-cycle 2-cells (`OrientedSimpleCycle`), regular 2-dimensional cell complexes (`CellComplex2`), boundary matrices and linear operators (`B₁`, `B₂`), `B₁ B₂ = 0`, and the Appendix A illustrative example (`appendixA_B1_mul_B2`).
- [`Papers/arxiv_2309_01632/HodgeDecomposition.lean`](Papers/arxiv_2309_01632/HodgeDecomposition.lean) — Combinatorial Hodge Laplacians (`L₁^{low}`, `L₁^{up}`, `L₁`, `L₂`), orthogonal Hodge decomposition (`hodge_decomposition`), Moore–Penrose pseudoinverse projection formulas (`gradProj_eq_moorePenrose`, `curlProj_eq_moorePenrose`, `harmProj_eq_moorePenrose`, reusing `TauCeti.Analysis.InnerProductSpace.MoorePenrose`), spectral spanning (`exists_hodge_eigenbases`), gradient-removal invariance (`harmProj_sub_gradProj`), least-squares characterization (`norm_harmProj_sq_eq_sInf`), monotonicity, and orientation invariance.
- [`Papers/arxiv_2309_01632/Problem.lean`](Papers/arxiv_2309_01632/Problem.lean) — Frobenius harmonic-residual loss (`cellComplexLoss`, `cellComplexLossSq`), optimization variants `(𝒫₁)` (`optMinCells`) and `(𝒫₂)` (`optMinLoss`), Decision Cell Selection (`CellSelectionFeasible`, `DCSInstance`, `encDCSInstance`, `DCSLanguage`, `DCSGradientFreeLanguage`), and concrete positive/negative non-vacuity witnesses on `K₃`.
- [`Papers/arxiv_2309_01632/ReductionDef.lean`](Papers/arxiv_2309_01632/ReductionDef.lean) & [`Papers/arxiv_2309_01632/NPHardness.lean`](Papers/arxiv_2309_01632/NPHardness.lean) — Native multitape polynomial-time reduction `dirHamCycleToDCS` from `Cslib.Complexity.DirHamCycle` to `DCSLanguage` and `DCSGradientFreeLanguage`, proving **Theorem 1** (`decisionCellSelection_npHard` and `decisionCellSelectionGradientFree_npHard`, reusing `Cslib.Complexity.DirHamCycle_npHard`).
- [`Papers/arxiv_2309_01632/AppendixDCounterexample.lean`](Papers/arxiv_2309_01632/AppendixDCounterexample.lean) — Explicit counterexample (`appendixD_reduction_counterexample`) showing that the literal 1-in-3-SAT reduction in Appendix D (`main.tex:840-975`) admits a 3-cell complex with `loss² ≤ 6434 < 6583 = ε²` on an unsatisfiable 3-variable, 3-clause formula satisfying all standing hypotheses.
- [`Papers/arxiv_2309_01632/CycleCounting.lean`](Papers/arxiv_2309_01632/CycleCounting.lean) — Complete-graph simple-cycle counting bijection (`2l`-to-`1` dihedral fibers, `card_completeGraphUnorientedCycles`), exponential lower bound `exp n ≤ completeGraphCycleCount n` (`completeGraphCycleCount_ge_exp`), and disproof + sharp repair of the literal Appendix B.1 formula (`paperLiteralCycleSum_four_ne_cycleCount`, `paperLiteralCycleSum_not_omega_exp`).
- [`Papers/arxiv_2309_01632/HeuristicsAndCycles.lean`](Papers/arxiv_2309_01632/HeuristicsAndCycles.lean) — Spanning-tree paths, depth, LCA, fundamental cycles, exact cycle length `d(u) + d(v) - 2 d(lca(u, v)) + 1` (`fundamentalCycle_length_eq_lca`) plus concrete `K₃` witness for Algorithm 5's missing `+ 1` (`algorithm5_cycleLength_off_by_one_witness`), flow-potential telescoping (`inner_fundamentalCycle_boundaryVec`), cycle-basis completeness (`fundamentalCycleComplex_curlSubspace_eq_ker`, `fundamentalCycleComplex_loss_eq_zero`), greedy monotonicity (`cellComplexLoss_addCell_le`), Kruskal-based maximum-flow and similarity spanning trees (`maxSpanningTree_maximizes_flow`, `simSpanningTree_isMST`, reusing `Cslib.Algorithms.Lean.Kruskal.kruskalGraph`), and `O(m log m)` / `O(k m log m)` complexity bounds (`mstCandidateSearchOps_le`, `simCandidateSearchOps_le`, reusing `Cslib.DataStructure.DisjointSet.UnionFind.charge_le`).

## Statement Correspondence

| Source section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2309_01632` |
| :--- | :--- |
| §2 Edge orientations & 2-cells (`main.tex:150-166`) | `EdgeOrientation`, `reorientFlow`, `OrientedSimpleCycle`, `CellComplex2` |
| §2 Boundary operators `B₁`, `B₂` & `B₁ B₂ = 0` (`main.tex:182-190`) | `boundaryMatrix1`, `boundaryLin1`, `CellComplex2.boundaryMatrix2`, `CellComplex2.boundaryLin2`, `CellComplex2.boundaryMatrix1_mul_boundaryMatrix2`, `CellComplex2.boundaryLin1_comp_boundaryLin2` |
| §2 Hodge Laplacians `L₀`, `L₁`, `L₂` (`main.tex:193-196`) | `hodgeLaplacian0`, `CellComplex2.hodgeLaplacian1Low`, `CellComplex2.hodgeLaplacian1Up`, `CellComplex2.hodgeLaplacian1`, `CellComplex2.hodgeLaplacian2` |
| §2 Discrete Hodge decomposition (`main.tex:199-201`) | `CellComplex2.gradSubspace`, `CellComplex2.curlSubspace`, `CellComplex2.harmSubspace`, `CellComplex2.hodge_decomposition`, `CellComplex2.norm_sq_hodge_decomposition` |
| §2 Spectral spanning & Moore–Penrose projections (`main.tex:206-209`) | `CellComplex2.exists_hodge_eigenbases`, `CellComplex2.gradProj_eq_moorePenrose`, `CellComplex2.curlProj_eq_moorePenrose`, `CellComplex2.harmProj_eq_moorePenrose` |
| §3 Gradient invariance & least-squares loss (`main.tex:224-235`) | `CellComplex2.harmProj_sub_gradProj`, `CellComplex2.norm_harmProj_sq_eq_sInf`, `cellComplexLossSq`, `cellComplexLoss`, `cellComplexLoss_reorient` |
| §3 Optimization problems `(𝒫₁)`, `(𝒫₂)` & `DCS` (`main.tex:240-254`) | `optMinCells`, `optMinLoss`, `CellSelectionFeasible`, `optMinCells_le_iff`, `optMinLoss_lt_iff`, `DCSInstance`, `encDCSInstance`, `DCSLanguage`, `DCSGradientFreeLanguage` |
| §4 Greedy cell addition (`main.tex:270-276`) | `CellComplex2.addCell`, `cellComplexLoss_addCell_le`, `exists_greedyStep_minimizer` |
| §4.1 & App. B.1 Complete-graph cycle count (`main.tex:282, 598-609`) | `card_fiber_cycleOfEmbedding`, `completeGraphCycleCount`, `card_completeGraphUnorientedCycles`, `completeGraphCycleCount_ge_exp`, `paperLiteralCycleSum_four_ne_cycleCount`, `paperLiteralCycleSum_not_omega_exp` |
| §4.1 & App. B.1 Spanning-tree cycle basis (`main.tex:284-289, 617-621`) | `card_sdiff_edgeFinset_spanningTree`, `fundamentalCycle`, `fundamentalCycleComplex`, `fundamentalCycleComplex_card_cells`, `fundamentalCycleComplex_curlSubspace_eq_ker`, `fundamentalCycleComplex_loss_eq_zero` |
| §4.1 & App. C Maximum & similarity spanning trees (`main.tex:293-306, 748-802`) | `edgeTotalAbsFlow`, `maxSpanningTree`, `maxSpanningTree_isSpanningTree`, `maxSpanningTree_maximizes_flow`, `simEdgeDist`, `simEdgeDistUnoriented`, `simSpanningTree`, `simSpanningTree_isMST` |
| §5.1 Theorem 1 (`\label{thm:nph}`, `main.tex:315-317`) | `dirHamCycleToDCS_mem_iff`, `polyTimeReducible_DirHamCycle_DCS`, `decisionCellSelection_npHard`, `decisionCellSelectionGradientFree_npHard` |
| §5.2 & App. E Candidate search time complexity (`main.tex:339-342, 983-988`) | `unionFind_sequence_charge_le`, `mstCandidateSearchOps_le`, `mstCandidateSearchOps_connected_graph_le`, `simCandidateSearchOps_le` |
| App. A Illustrative 5-node cell complex (`main.tex:567-583`) | `appendixA_B1_mul_B2` |
| App. C & App. E Flow potential & cycle length (`main.tex:805-833, 985-987`) | `flowPotential`, `inner_fundamentalCycle_boundaryVec`, `fundamentalCycle_length_eq_lca`, `algorithm5_cycleLength_off_by_one_witness` |
| App. D Literal 1-in-3-SAT reduction analysis (`main.tex:840-975`) | `appendixD_reduction_counterexample`, `appDCounterexample_lossSq_le` |

## Formalization Notes

Three mathematical discrepancies in the compiled source (`arXiv:2309.01632`) were encountered during formalization. Each is accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp repair.

1. **Appendix D literal 1-in-3-SAT reduction (`main.tex:840-975`, `arXiv:2309.01632`)**
   - *Observation*: Appendix D reduces 1-in-3-SAT to `DCS` by building a subdivided graph with variable paths $\pi_i$ of length $p^7$, $2l + 1$ gradient-free flows, and threshold $\varepsilon = \sqrt{p - 2 + \sum_{i=1}^l \|f_{i,0} - f_{i,1}\|_2^2}$. The basis-change step (`main.tex:932-940`) argues that each variable path $\pi_i$ can be isolated into a single simple 2-cell in the optimal complex. However, because $\operatorname{Im}(B_2)$ is a real linear subspace, a non-monomial invertible basis mixing two variable paths $\pi_1, \pi_2$ with half-integer coefficients ($\pm 1/2$) can cancel all $p^7$ variable-path edges identically to zero without respecting the 1-in-3-SAT clause constraints.
   - *Witness*: `Papers.arxiv_2309_01632.appendixD_reduction_counterexample` constructs the exact Appendix D graph (`appDGraph`, with $p = 15$ and path length $p^7 = 170{,}859{,}375$), 7 gradient-free flows (`appDFlows`, verified by `appDFlows_gradFree`), and threshold $\varepsilon = \sqrt{6583}$ (`appDEps`) for the unsatisfiable 3-variable, 3-clause instance $\mathcal{S}_0 = \{(x_0, x_1, x_2), (\overline{x_0}, x_1, x_2), (x_0, \overline{x_1}, \overline{x_2})\}$ (`appDClauses`, which satisfies every standing assumption of `main.tex:851`: `appDClauses_distinct_vars`, `appDClauses_every_literal_occurs`, `appDClauses_unsat`). The explicit 3-cell complex `appDCounterexampleComplex` achieves $\mathrm{loss}^2 \le 6434 < 6583 = \varepsilon^2$ (`appDCounterexample_lossSq_le`), showing that the literal Appendix D map does not preserve non-membership.
   - *Repair*: Theorem 1 (`\label{thm:nph}`, `main.tex:315-317`) itself is true unconditionally and is proved in `ReductionDef.lean` and `NPHardness.lean` via a direct polynomial-time reduction from `Cslib.Complexity.DirHamCycle` to both `DCSLanguage` (`decisionCellSelection_npHard`) and `DCSGradientFreeLanguage` (`decisionCellSelectionGradientFree_npHard`).

2. **Appendix B.1 complete-graph simple cycle count (`main.tex:606-608`, `arXiv:2309.01632`)**
   - *Observation*: The display equation at `main.tex:607` writes
     $$|\mathscr{C}_2'| = \sum_{l=3}^{|\mathscr{C}_0|} \frac{1}{2l} \binom{|\mathscr{C}_0|}{l} = \Omega\left(e^{|\mathscr{C}_0|}\right),$$
     which omits the $l!$ ordering factor for ordered $l$-tuples of distinct vertices before dividing by the $2l$-fold dihedral symmetry (`main.tex:600-603`).
   - *Witness*: `Papers.arxiv_2309_01632.paperLiteralCycleSum_four_ne_cycleCount` shows that at $|\mathscr{C}_0| = 4$ the literal sum evaluates to $19/24 \neq 7$, and `Papers.arxiv_2309_01632.paperLiteralCycleSum_not_omega_exp` proves it is bounded above by $2^{|\mathscr{C}_0|} = o(e^{|\mathscr{C}_0|})$ and hence not $\Omega(e^{|\mathscr{C}_0|})$.
   - *Repair*: Restoring the $l!$ factor yields `completeGraphCycleCount n = ∑_{l=3}^n C(n, l) * (l - 1)! / 2`, proved equal to the exact cardinality of unoriented simple cycles in $K_n$ (`card_completeGraphUnorientedCycles`) and bounded below by $e^n$ for all $n \ge 10$ (`completeGraphCycleCount_ge_exp`), confirming the intended $\Omega(e^{|\mathscr{C}_0|})$ growth rate.

3. **Algorithm 5 cycle-length formula (`alg:eval-tree`, `main.tex:830`) vs. Appendix E (`main.tex:987`, `arXiv:2309.01632`)**
   - *Observation*: Line 830 of Algorithm 5 writes $l \gets d[u] + d[v] - 2 d[\mathrm{lca}(p, u, v)]$, counting only the tree path between $u$ and $v$ and omitting the closing non-tree edge $(u, v)$; Appendix E (`main.tex:987`) gives the exact cycle length $d(u) + d(v) - 2 d(\mathrm{lca}(u, v)) + 1$.
   - *Witness and exact result*: `Papers.arxiv_2309_01632.algorithm5_cycleLength_off_by_one_witness` provides a concrete spanning tree of $K_3$ where $d(1) + d(2) - 2 d(\mathrm{lca}(1, 2)) = 2$ while the induced fundamental cycle has length $3$; `Papers.arxiv_2309_01632.fundamentalCycle_length_eq_lca` proves the exact Appendix E formula $d(u) + d(v) - 2 d(\mathrm{lca}(u, v)) + 1$ in full generality.
