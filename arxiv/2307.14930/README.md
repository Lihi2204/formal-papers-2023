# Evaluating Regular Path Queries on Compressed Adjacency Matrices (`arXiv:2307.14930`)

Lean 4 formalization of the mathematical theory, algorithms, algebraic query-plan equivalences,
and space/work bounds of *Evaluating Regular Path Queries on Compressed Adjacency Matrices*
(`arXiv:2307.14930`). All results are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Evaluating Regular Path Queries on Compressed Adjacency Matrices*
- **Author(s)**: Diego Arroyuelo, Adrián Gómez-Brandón, Gonzalo Navarro
- **Copyright**: Copyright © 2023 Diego Arroyuelo, Adrián Gómez-Brandón, Gonzalo Navarro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14930 (`arXiv:2307.14930`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes every mathematical definition, correctness theorem, algebraic rewrite,
and analytical bound appearing in the compiled source `main.tex`
(lines 1–509, up to `\end{document}`):

- **Boolean matrix algebra & transitive closure** (Sections 3, 4.1–4.6; Appendix B): semiring
  laws, graph-path characterizations via `Relation.RelatesInSteps` / `Relation.RelatesWithinSteps`,
  integer-ring matrix multiplication correspondence, Furman's `⌈log₂ |V|⌉`-step iterative
  squaring with early-stop soundness, block matrix identities (Eq. (1)), restriction pushdown
  laws, and SCC condensation DAG.
- **Two-way regular expressions & 2RPQs** (Section 3, Section 4.6, Appendix A): formal graph
  completion `G↔`, language semantics via Mathlib's `RegularExpression` and `Language`,
  soundness and completeness of the matrix translations `ℳ(E)` and `ℛ(R)`, exact diagonal
  semantics for repeated variables, and correctness of all Section 4.6 query-plan rewrites
  (closure simplification, Huffman-style sum trees, greedy multiplication chains, restricted
  chain products, and fused closure-product iterations).
- **`k²`-trees & compressed matrix operations** (Section 2, Sections 4.1–4.5): canonical
  height-indexed quadtrees, exact bijection with `2^h × 2^h` Boolean matrices, level-order
  bitvector encoding and child navigation, coarse (`4 a log₂ v`) and tight
  (`4 a log₄(v² / a) + 4a/3 - 4/3`) space bounds, structural and `O(1)` lazy transposition,
  tree-level and sequential queue-based level-order sum (`O(a + b)` work), recursive and
  lazy-transposed block multiplication, worst-case and uniform average-case call analyses, and
  pruned row/column/cell-restricted operations.
- **Dual CSR/CSC sparse baseline** (Section 5.1, Appendix B): 3-array CSR/CSC layout,
  `O(1)` view-swap transposition, `O(a + b)` sorted-merge Boolean sum, Schoor's sparse
  multiplication algorithm, and sparse row/column restrictions.
- **Concrete intended-domain witnesses**: end-to-end unconditional witnesses on a 4-vertex,
  4-label NYC-style transit graph (`main.tex:76-78`) exercising `eval2RPQ`, `matrixEval2RPQ`,
  `evalOptimized2RPQ`, Furman iteration, SCC condensation, restricted/fused closures,
  `K2Tree`/`LazyK2Matrix`, and `DualSparseMatrix`.

Empirical benchmark measurements in Section 5.2 (`main.tex:335-419`), Section 6
(`main.tex:420-423`), and Appendix C (`main.tex:472-507`), as well as uncompiled text after
`\end{document}` (`main.tex:509`), are outside formal theorem scope.

## Modules & Source Correspondence

All declarations live in `namespace Papers.arxiv_2307_14930` and are re-exported by
`Papers/arxiv_2307_14930.lean`.

| Module | Compiled source (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `BooleanMatrix.lean` | §§3, 4.1–4.6; App. B (`149-315, 452-470`) | `BoolMatrix`, `bPow_eq_true_iff_relatesInSteps`, `bPow_bId_bAdd_eq_true_iff_relatesWithinSteps`, `bTransClosure_eq_true_iff_transGen`, `toIntMatrix_mul_ne_zero_iff`, `furmanIter_clog_eq_bTransClosure`, `furmanIter_eq_bTransClosure_of_fixed`, `fromBlocks_bMul`, `sccReach_antisymm`, `sccReach_iff_bReflTransClosure` |
| `RestrictedClosures.lean` | §§4.5–4.6 (`273-279, 313-315`) | `exists_cellRestrict_bReflTransClosure_ne`, `exists_cellRestrict_bTransClosure_ne`, `colTransClosureIter_eq_colRestrict_bTransClosure`, `colTransClosureIter_eq_of_fixed`, `rowTransClosureIter_eq_rowRestrict_bTransClosure`, `bTransClosure_of_colTransClosureIter_cell`, `fusedLeftTransColIter_eq`, `fusedRightTransRowIter_eq` |
| `RegularPathQueries.lean` | §3, §4.6; App. A (`149-169, 281-315, 426-447`) | `LabeledGraph`, `TwoWayRegex`, `eval2RE_eq_true_iff_exists_path`, `TwoWayRPQ`, `eval2RPQ`, `matrixEval2RPQ_eq_true_iff_exists_assign`, `diagRestrict_eval2RE_eq_true_iff_same_var`, `same_var_matrixEval2RPQ_counterexample`, `huffmanSumPlan_eq_listBAdd`, `greedyMulPlan_eq_listBMul`, `eval2RE_simplifyClosures`, `evalOptimized2RPQ_eq_matrixEval2RPQ` |
| `K2Tree.lean` | §2 (`135-143`) | `K2Tree`, `K2Tree.toMatrix_ofMatrix`, `K2Tree.ofMatrix_toMatrix`, `K2Tree.nnz_toMatrix_eq_onesCount`, `K2Tree.length_encode`, `K2Tree.k2ChildPos_eq_nodePos`, `literal_rank_formula_counterexample`, `K2Tree.length_encode_le_coarse`, `K2Tree.length_encode_le_tight` |
| `K2TreeOps.lean` | §§4.1–4.3, 4.5 (`178-279`) | `toMatrix_k2Transpose`, `LazyK2Matrix.toMatrix_toggleTranspose`, `toMatrix_k2Add`, `queueSum_eq_encode_k2Add`, `queueSumWork_le`, `LazyK2Matrix.toMatrix_add`, `toMatrix_k2Mul`, `LazyK2Matrix.toMatrix_mul`, `k2MulCalls_le`, `k2MulCalls_worst_case_exceeds_rough_bound`, `balanced_recurrence_product`, `expected_matching_triples_eq`, `toMatrix_k2MulRestricted` |
| `BaselineCSR.lean` | §5.1; App. B (`321-333, 460`) | `CompressedView`, `CompressedView.toThreeArrays`, `DualSparseMatrix`, `DualSparseMatrix.toMatrix_ofMatrix`, `DualSparseMatrix.toMatrix_swapViews`, `DualSparseMatrix.toMatrix_add`, `mergeViewSteps_le`, `mem_schoorPairs_iff`, `length_schoorPairs_le`, `DualSparseMatrix.toMatrix_restrictRow`, `DualSparseMatrix.toMatrix_restrictCol` |
| `Witnesses.lean` | §1 (`76-78`) | `nycGraph`, `nycQuery_joint_witness`, `nycBound_and_inverse_witness`, `furman_scc_and_restricted_closure_witness`, `k2tree_and_csr_joint_witness` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix`, `Matrix.fromBlocks`, `Matrix.transpose`, `RegularExpression`, `Language`, `KStar.kstar`, `Relation.TransGen`, `Relation.ReflTransGen`, `Finset.sort`, `Real.log`, `convexOn_exp`.
- **CSLib**: `Cslib.Computability.Languages.Language` (`Language.mem_singleton`), `Cslib.Foundations.Relation.RelatesInSteps` (`Relation.RelatesInSteps`, `Relation.RelatesWithinSteps`).
- **cslib-frontier**: `CslibFrontier.Foundations.Relation.RelatesWithinSteps` (`Relation.reflTransGen_iff_relatesWithinSteps`, `Relation.relatesWithinSteps_iff_relatesInSteps_reflGen`).

## Formalization Notes

During formalization of `arXiv:2307.14930`, three small statement discrepancies were identified
in the compiled preprint `main.tex`. Each is documented below
together with a compiling counterexample and the exact repaired or clarified theorem proved
under standard Lean axioms:

1. **`k²`-tree child-navigation formula (`main.tex:140`, Section 2)**:
   The text states that the `j`-th child (`0 ≤ j ≤ 3`) of a node starting at 1-based position
   `i` in the level-order bitvector `L` begins at `4 · rank₁(L, i) + 1`, omitting the child
   offset `+ j` inside the `rank₁` argument. On the paper's own root example `0110` (`i = 1`),
   the literal formula yields `4 · rank₁(L, 1) + 1 = 1` for both children `j = 1` and `j = 2`
   instead of positions `5` and `9`. This is witnessed by
   `Papers.arxiv_2307_14930.literal_rank_formula_counterexample`, and the corrected formula
   `4 · rank₁(L, i + j) + 1` is proved in full generality in
   `Papers.arxiv_2307_14930.K2Tree.k2ChildPos_eq_nodePos`.

2. **Repeated-variable 2RPQ evaluation (`main.tex:164-165` vs. `main.tex:443-444`, Section 3 & Appendix A)**:
   Section 3 defines `ℛ(x, E, y) = ℳ(E)` whenever `x` and `y` are both variables, whereas
   Appendix A's assignment semantics `(x, E, x)(G↔)` requires the same vertex for both
   occurrences when `x = y` (restricting to diagonal pairs `(a, a)`). For a repeated variable
   `R = (x, E, x)` on a non-reflexive edge `(0, p, 1)`, `ℳ(E)` has a `1` at `(0, 1)` even
   though `eval2RPQ G R` is empty, as witnessed by
   `Papers.arxiv_2307_14930.same_var_matrixEval2RPQ_counterexample`. We prove exact
   soundness and completeness of `matrixEval2RPQ` for distinct variables in
   `Papers.arxiv_2307_14930.matrixEval2RPQ_eq_true_iff_exists_assign` (under
   `TwoWayRPQ.HasDistinctVars`) and the exact diagonal characterization
   `diagRestrict (eval2RE G e)` for repeated variables in
   `Papers.arxiv_2307_14930.diagRestrict_eval2RE_eq_true_iff_same_var`.

3. **Worst-case recursive-call estimate for `k²`-tree multiplication (`main.tex:248`, Section 4.3)**:
   Section 4.3 gives a rough worst-case estimate of
   `O(min(a, b) √max(a, b) log(v² / max(a, b)))` recursive calls for multiplying two
   `v × v` `k²`-trees with `a` and `b` nonzero entries, derived by assuming balanced
   submatrix splitting. Without a uniform-distribution hypothesis, however, multiplying a
   matrix whose `a = v = 2^h` ones occupy column `0` (`colZeroTree h`) by a matrix whose
   `b = v = 2^h` ones occupy row `0` (`rowZeroTree h`) produces an all-ones output and
   triggers `(4^(h + 1) - 1) / 3 ≥ v² = ab` recursive calls, which exceeds any constant
   multiple of `v^(3/2) · h` for large `h`. This counterexample family is proved in
   `Papers.arxiv_2307_14930.three_mul_k2MulCalls_colZero_rowZero` and
   `Papers.arxiv_2307_14930.k2MulCalls_worst_case_exceeds_rough_bound`. Alongside it, we
   prove the unconditional worst-case upper bound `∑_{ℓ=0}^{h} min(8^ℓ, ab) ≤ (h + 1)ab` in
   `Papers.arxiv_2307_14930.k2MulCalls_le`, the balanced-recurrence algebra in
   `Papers.arxiv_2307_14930.balanced_recurrence_product`, and the uniform average-case
   expectation identities (`ab / v`) in
   `Papers.arxiv_2307_14930.avg_level_summands_eq` and
   `Papers.arxiv_2307_14930.expected_matching_triples_eq`.
