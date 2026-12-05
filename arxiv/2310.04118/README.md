# Enumeration and Updates for Conjunctive Linear Algebra Queries through Expressibility

Lean 4 (`v4.36.0`) formalization of **arXiv:2310.04118**, proving the expressibility, constant-delay enumeration, and dynamic maintenance characterizations for `sum-MATLANG`, `conj-MATLANG`, `fc-MATLANG`, and `qh-MATLANG` queries over commutative semirings via two-variable positive first-order logic and binary conjunctive queries with domain inequalities.

## Source & Attribution

- **Title**: *Enumeration and updates for conjunctive linear algebra queries through expressibility*
- **Author(s)**: Thomas Muñoz Serrano, Cristian Riveros, Stijn Vansummeren
- **Copyright**: Thomas Muñoz Serrano, Cristian Riveros, and Stijn Vansummeren
- **Source**: https://arxiv.org/abs/2310.04118 (`arXiv:2310.04118v1`, submitted October 6, 2023); DOI: https://doi.org/10.46298/lmcs-22(1:1)2025; Logical Methods in Computer Science, Volume 22, Issue 1 (January 1, 2026) lmcs:15142
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2310_04118.SparseBMMConjecture` (`Complexity.lean`) — Sparse Boolean Matrix Multiplication conjecture (used as an explicit `Prop` hypothesis in the `CDoLin` lower bounds `theo_cqNotIneq_free_connex_cde_lower`, `thm_cq_semiring_lower_bound`, `theo_lower_bound_free_connex_body`, `theo_lower_bound_free_connex_matrix`, `cor_lower_bound_free_connex_matrix`).
  - `Papers.arxiv_2310_04118.TriangleDetectionConjecture` (`Complexity.lean`) — Sparse Triangle Detection conjecture (used alongside `SparseBMMConjecture` in the `CDoLin` lower bounds).
  - `Papers.arxiv_2310_04118.HypercliqueConjecture` (`Complexity.lean`) — `(k, k + 1)`-Hyperclique conjecture for `k ≥ 3` (used alongside `SparseBMMConjecture` and `TriangleDetectionConjecture` in the `CDoLin` lower bounds).
  - `Papers.arxiv_2310_04118.OMvConjecture` (`Complexity.lean`) — Online Matrix-Vector Multiplication conjecture (used as an explicit `Prop` hypothesis in the dynamic maintenance lower bounds `theo_cqNotIneq_q_hierarchical_cde_lower`, `thm_qh_cq_semiring_lower_bound`, `theo_lower_bound_q_hierarchical`, `theo_lower_bound_q_hierarchical_strict`, `theo_lower_bound_q_hierarchical_matrix`, `cor_lower_bound_qh_matrix`).

## Main Results

### Section 3 & Appendix A.1–A.3: Matrix/Relational Encodings and `sum-MATLANG` vs. `FO⁺`

| Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `prop:encodings` | `SchemaEncoding.toMatInstance_toDatabase`, `SchemaEncoding.toDatabase_toMatInstance`, `SchemaEncoding.size_toDatabase_bounds` | `Encodings.lean` |
| `prop:welltype-consistent` | `prop_welltype_consistent` | `Encodings.lean` |
| `prop:fo-eq-equiv` | `prop_fo_eq_equiv_conj` | `SumToCQ.lean` |
| `prop:foplusEq-simulates-expression` | `prop_foplusEq_simulates_expression` | `SumToFO.lean` |
| `prop:langsum-to-fo` | `prop_langsum_to_foEq`, `prop_langsum_to_union_fo`, `prop_langsum_to_fo_fixDim` | `SumToFOQuery.lean`, `SumToCQ.lean` |
| `prop:fo-to-langsum` | `prop_fo_to_langsum` | `FOToSum.lean` |
| `cor:langsum-to-cq` | `cor_langsum_to_cq`, `prop_conj_matlang_noRepeat_to_cq` | `SumToCQ.lean` |

### Section 4 & Appendices: Free-Connex Binary CQs, `FO^∧_2`, and `fc-MATLANG`

| Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `prop:free-connex-iff-query-plan` | `prop_free_connex_iff_syntactic_qp` | `QueryPlanEquiv.lean` |
| `prop:from-qp-to-foTwo`, `prop:from-foTwo-to-qp` | `prop_from_qp_to_foTwo`, `prop_from_foTwo_to_qp` | `FreeConnexFO2.lean` |
| `theo:free-connex-binary-cq-equiv-foTwo` | `theo_free_connex_binary_cq_equiv_foTwo` | `FreeConnexFO2.lean` |
| `prop:simplified-fcLang-equals-fcLang` | `simplified_fcLang_equiv_fcLang`, `simplified_fcLang_equiv_fcLang_uniform` | `MatlangFragments.lean`, `FO2ToFcLang.lean` |
| `prop:fcLang-diagonal-expressions` | `MatlangExpr.fcLang_isDiagonal_iff` | `MatlangFragments.lean` |
| `prop:fotwo-to-fc-lang` | `prop_fotwo_to_fc_lang` | `FO2ToFcLang.lean` |
| `prop:from-fcLang-exp-to-foTwo-formulas`, `cor:from-fcLang-to-foTwo-binary-encoding` | `prop_from_fcLang_exp_to_foTwo_formulas`, `cor_from_fcLang_to_foTwo_binary_encoding` | `FcLangToFO2.lean` |
| `theo:fcLang-equiv-foTwo` | `theo_fcLang_equiv_foTwo` | `FreeConnexMatlang.lean` |
| `cor:fcLang-equiv-free-connex-cq` | `cor_fcLang_equiv_free_connex_cq` | `FreeConnexMatlang.lean` |

### Section 5 & Appendices: q-Hierarchical Binary CQs, `h-FO^∧_2`, and `qh-MATLANG`

| Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `prop:q-hierarchical-iff-guarded-query-plan` | `prop_allAtom_q_hierarchical_iff_guarded_qp` | `GuardedQP.lean` |
| `prop:from-query-plans-to-foTwoH-formulas`, `prop:from-foTwoH-formulas-to-query-plans` | `prop_from_query_plans_to_foTwoH_formulas`, `prop_from_foTwoH_formulas_to_query_plans` | `QHierarchicalFO2.lean` |
| `theo:q-hierarchical-binary-cq-equiv-foTwoH` | `theo_q_hierarchical_binary_cq_equiv_foTwoH` | `QHierarchicalFO2.lean` |
| `prop:simpleLang-diagonal-expressions` | `MatlangExpr.simpleLang_isDiagonal_iff_scalarFree`, `MatlangExpr.simpleLang_isDiagonal_sharp` | `MatlangFragments.lean` |
| `prop:from-foSimp-to-simpleLang`, `prop:from-foTwoH-to-qhLang` | `prop_from_foSimp_to_simpleLang`, `prop_from_foTwoH_to_qhLang` | `FO2HToQhLang.lean` |
| `prop:from-simpleLang-to-foSimp`, `prop:from-qhLang-to-foTwoH` | `prop_from_simpleLang_to_foSimp`, `prop_from_qhLang_to_foTwoH` | `SimpleLangToFO2.lean`, `QhLangToFO2H.lean` |
| `theo:qhLang-equiv-foTwoH` | `theo_qhLang_equiv_foTwoH` | `QHierarchicalMatlang.lean` |
| `theo:qhLang-equiv-q-hierarchical-cq` | `theo_qhLang_equiv_q_hierarchical_cq` | `QHierarchicalCQ.lean` |

### Section 6.1 & Appendix B: Constant-Delay Enumeration (`CDoLin`) Upper & Lower Bounds

| Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `theo:cqNotIneq-free-connex-cde` (upper) & `prop:upper-bound-notIneq-for-semi-integral` | `theo_cqNotIneq_free_connex_cde_upper`, `prop_upper_bound_notIneq_for_semi_integral` | `FreeConnexPlanEval.lean` |
| `prop:free-connex-equivalence` | `prop_free_connex_equivalence` | `GuardedQP.lean` |
| `claim:equal-after-reduction`, `claim:cq-is-cart-prod-on-consistent-db` | `claim_equal_after_reduction`, `claim_cq_is_cart_prod_on_consistent_db` | `FreeConnexSplit.lean` |
| `lem:ineq-part-in-cdolin` | `lem_ineq_part_in_cdolin`, `lem_ineq_part_in_cdolin_bool` | `PureIneqEnum.lean` |
| `prop:relational-enum-implies-withIneq-enum` | `prop_relational_enum_implies_withIneq_enum`, `prop_relational_enum_implies_withIneq_enum_bool` | `FreeConnexUpper.lean` |
| `theo:free-connex-upper-bound` | `theo_free_connex_upper_bound`, `theo_free_connex_upper_bound_bool` | `FreeConnexUpper.lean` |
| `theo:free-connex-upper-bound-body` | `theo_free_connex_matlang_upper_bound`, `theo_free_connex_matlang_upper_bound_bool`, `theo_free_connex_upper_bound_body` | `FreeConnexMatlangUpper.lean` |
| `prop:ineq-enum-implies-relational-enum`, `prop:enumeration-of-bool-using-zsf-semiring` | `prop_ineq_enum_implies_relational_enum`, `prop_enumeration_of_bool_using_zsf_semiring` | `URAMTrieAndSim.lean` |
| `theo:cqNotIneq-free-connex-cde` (lower), `thm:cq-semiring-lower-bound`, `theo:lower-bound-free-connex-body` | `theo_cqNotIneq_free_connex_cde_lower`, `thm_cq_semiring_lower_bound`, `theo_lower_bound_free_connex_body` | `FreeConnexLowerCQ.lean` |
| `theo:lower-bound-free-connex-matrix`, `cor:lower-bound-free-connex-matrix` | `theo_lower_bound_free_connex_matrix`, `cor_lower_bound_free_connex_matrix` | `FreeConnexLowerMat.lean` |

### Section 6.2 & Appendix C: Dynamic Maintenance (`Maintainable`) Upper & Lower Bounds

| Paper Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `cor:query-with-ineq-q-hierarhical-if-rel-is` | `cor_query_with_ineq_covered_q_hierarchical_iff`, `cor_query_with_ineq_q_hierarchical_if_rel_is` | `GuardedQP.lean` |
| `prop:notIneq-qh-cq-over-sum-maintainable-and-zdf-semirings-is-maintainable`, `theo:cqNotIneq-q-hierarchical-cde` (upper) | `prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable`, `theo_cqNotIneq_q_hierarchical_cde_upper` | `QHierarchicalPlanEnum.lean` |
| `prop:relational-maintain-implies-withIneq-maintain` | `prop_relational_maintain_implies_withIneq_maintain`, `prop_relational_maintain_implies_withIneq_maintain_bool` | `QHierarchicalIneqLift.lean` |
| `theo:q-hierarchical-upper-bound` | `theo_q_hierarchical_upper_bound_covered`, `theo_q_hierarchical_upper_bound`, `theo_q_hierarchical_upper_bound_covered_bool`, `theo_q_hierarchical_upper_bound_bool` | `QHierarchicalUpper.lean` |
| `theo:upper-bound-q-hierarchical-body` | `theo_upper_bound_q_hierarchical_matlang`, `theo_upper_bound_q_hierarchical_body`, `theo_upper_bound_q_hierarchical_matlang_bool`, `theo_upper_bound_q_hierarchical_body_bool` | `QHierarchicalMatlangUpper.lean` |
| `prop:ineq-maintain-implies-relational-maintain`, `prop:maintenance-of-bool-using-zsf-semiring` | `prop_ineq_maintain_implies_relational_maintain`, `prop_maintenance_of_bool_using_zsf_semiring`, `prop_maintenance_of_bool_using_zsf_semiring_unbounded` | `QHierarchicalLowerReduce.lean` |
| `theo:cqNotIneq-q-hierarchical-cde` (lower) | `theo_cqNotIneq_q_hierarchical_cde_lower` | `QHierarchicalLowerOMvExec.lean` |
| `thm:qh-cq-semiring-lower-bound`, `theo:lower-bound-q-hierarchical` | `thm_qh_cq_semiring_lower_bound`, `theo_lower_bound_q_hierarchical`, `theo_lower_bound_q_hierarchical_strict` | `QHierarchicalLowerCQ.lean` |
| `theo:lower-bound-q-hierarchical-matrix`, `cor:lower-bound-qh-matrix` | `theo_lower_bound_q_hierarchical_matrix`, `cor_lower_bound_qh_matrix` | `QHierarchicalLowerMat.lean` |

## Formalization Notes

During formalization of `arXiv:2310.04118`, several subtle edge cases and side conditions surfaced where the literal wording in the paper admits concrete counterexamples unless sharpened. In each case we ship a compiling Lean witness under standard Lean axioms together with the sharp repaired statement used throughout the downstream proofs.

1. **Equality elimination for non-conjunctive `FO⁺_=` / `sum-MATLANG` queries (`prop:fo-eq-equiv`, `prop:langsum-to-fo`)**:
   - The `sum-MATLANG` query `I^α + A = (Σ v. v · v^T) + A` combines a diagonal term (`x = y`) and a general matrix term (`A(x, y)`) in a single disjunction; because any equality-free `FO⁺` formula without explicit equality atoms cannot identify the diagonal inside a union without collapsing the `A(x, y)` branch, no single equality-free `FO⁺` query with head `H(x, y)` simulates `I^α + A` over a nontrivial commutative semiring (`Papers.arxiv_2310_04118.foplus_no_eq_counterexample` in `SumToFOQuery.lean`).
   - **Sharp repairs**: Equality elimination holds verbatim for conjunctive `FO^∧_=` queries (`prop_fo_eq_equiv_conj`), yielding `cor_langsum_to_cq` for `conj-MATLANG`; for full `sum-MATLANG`, we prove simulation by `FO⁺_=` (`prop_langsum_to_foEq`) and by finite unions of equality-free `FO⁺` queries (`prop_langsum_to_union_fo`).

2. **Syntactic vs. semantic query plans (`prop:free-connex-iff-query-plan`)**:
   - A non-free-connex CQ can be *semantically* equivalent to a query plan (for instance when redundant atoms make the hypergraph cyclic while the semantics simplifies), as witnessed by `Papers.arxiv_2310_04118.semantic_qp_non_free_connex_counterexample` (`QueryPlanEquiv.lean`).
   - **Sharp repair**: Free-connexity is characterized precisely by the existence of a *syntactic* query plan whose underlying atoms match `Q` (`prop_free_connex_iff_syntactic_qp`).

3. **Covered inequalities and uncovered free variables in q-hierarchical CQs (`prop:q-hierarchical-iff-guarded-query-plan`, `theo:q-hierarchical-binary-cq-equiv-foTwoH`, `theo:lower-bound-q-hierarchical`)**:
   - Two subtle interactions arise between domain inequalities `x ≤ c` and the q-hierarchical atom-set order:
     - When `x` is covered by a relational atom and also carries an inequality `x ≤ c`, counting inequality atoms in `atoms(x)` can break the hierarchical inclusion `atoms(x) ⊆ atoms(y)` even though `Q` is relationally q-hierarchical and guarded (`Papers.arxiv_2310_04118.covered_ineq_q_hierarchical_counterexample` in `GuardedQP.lean`).
     - Conversely, a CQ with an uncovered free variable `x ≤ c` and a bound relational variable `y` satisfies `relAtoms(x) = ∅ ⊊ relAtoms(y)`, which violates the strict `IsQHierarchical` condition even though the query is dynamically maintainable and expressible in `h-FO^∧_2` / `qh-MATLANG` (`Papers.arxiv_2310_04118.uncovered_free_q_hierarchical_counterexample` in `GuardedQP.lean`).
   - **Sharp repairs**: We distinguish `CQ.IsAllAtomQHierarchical` (for guarded query plans, `prop_allAtom_q_hierarchical_iff_guarded_qp`, `theo_q_hierarchical_binary_cq_equiv_foTwoH`) and `CQ.IsCoveredQHierarchical` (restricting the `atoms(x) ⊊ atoms(y)` free-variable implication to covered `x`, i.e. `relAtomIndices x ≠ ∅`). Both upper and lower dynamic bounds and the `qh-MATLANG` equivalence hold cleanly for `IsCoveredQHierarchical` (`cor_query_with_ineq_covered_q_hierarchical_iff`, `theo_qhLang_equiv_q_hierarchical_cq`, `theo_q_hierarchical_upper_bound_covered`, `theo_lower_bound_q_hierarchical`), and `theo_lower_bound_q_hierarchical_strict` recovers full `IsQHierarchical` whenever every free variable is covered.

4. **Diagonal expressions and scalar multiplication in `fc-MATLANG` and `simple-MATLANG` (`prop:fcLang-diagonal-expressions`, `prop:simpleLang-diagonal-expressions`, `prop:from-simpleLang-to-foSimp`)**:
   - Over a `1 × 1` scalar size `α = 1`, the identity matrix `I^1` is vacuously diagonal without requiring an explicit `diag(...)` factor (`MatlangExpr.iden_one_not_isDiagonal` in `MatlangFragments.lean`), and scalar-multiplied expressions `s · e` in `simple-MATLANG` can be diagonal or fall outside single-formula `simple-FO^∧_2` (`MatlangExpr.simpleLang_diagonal_counterexample` in `MatlangFragments.lean`, `simpleLang_smul_not_simpleFO2_counterexample` in `SimpleLangToFO2.lean`).
   - **Sharp repairs**: `MatlangExpr.fcLang_isDiagonal_iff` (for `α ≠ 1`), `MatlangExpr.simpleLang_isDiagonal_sharp`, and `prop_from_simpleLang_to_foSimp` handle scalar factors and `1 × 1` dimensions cleanly without affecting the headline equivalences `theo_fcLang_equiv_foTwo` and `theo_qhLang_equiv_foTwoH`.

5. **In-place atomic reduction with self-joins (`claim:equal-after-reduction`)**:
   - Filtering a relation in place against the domain bounds of one occurrence can discard tuples needed by a second occurrence of the same relation symbol (`Papers.arxiv_2310_04118.atomicReduction_selfJoin_counterexample` in `FreeConnexSplit.lean`).
   - **Sharp repair**: Splitting each relational atom occurrence into its own relation symbol before atomic reduction yields an unconditional equivalence (`claim_equal_after_reduction`) and preserves both free-connexity and q-hierarchicality.

6. **Semiring `URAM` operations (`lem:ineq-part-in-cdolin`, `theo:free-connex-upper-bound`, `theo:q-hierarchical-upper-bound`, lower-bound simulation)**:
   - Evaluating pure-inequality queries `Q_ineq` over a general commutative semiring `K` outputs the product `∏_x (c_x : K)` over bound pure-inequality variables `x`; on a black-box semiring URAM lacking `Nat → K` casting (`ops.allowNatCast = false`), computing `(c : K)` for an arbitrary constant `c : ℕ+` in constant time is impossible (`Papers.arxiv_2310_04118.ineq_part_no_natCast_impossibility` in `PureIneqEnum.lean`).
   - **Sharp repairs**: General-semiring upper bounds take `ops.allowNatCast = true` (and `SumMaintainable ops` for dynamic maintenance, instantiated by `sumMaintainable_boolSemiring`, `sumMaintainable_commRing`, and `sumMaintainable_nat` in `Complexity.lean`), while Boolean semiring companions (`*_bool`) require neither `allowNatCast` nor subtraction. For the lower-bound reduction from `K` to `BoolSemiring`, `ops.extraBin = []` ensures all semiring operations factor through the prime-subsemiring homomorphism to `BoolSemiring`.

7. **Uniform-in-`M` vs. fixed-`M` bounded dynamic maintainability (`theo:cqNotIneq-q-hierarchical-cde`)**:
   - If the dynamic algorithm and its constant bounds are allowed to depend on a fixed active-domain bound `M : ℕ+` (`CQBoundedMaintainable`), then every CQ over `BoolSemiring` is trivially maintainable in `O(1)` time by enumerating the finite domain `{1, ..., M}` (`Papers.arxiv_2310_04118.bounded_nonuniform_maintainable_counterexample` in `QHierarchicalLowerWitness.lean`).
   - **Sharp repair**: The OMv lower bound holds for uniform-in-`M` bounded maintainability (`CQParamBoundedMaintainable`, where one algorithm and constants work across all `M : ℕ+`) and hence for unbounded maintainability (`CQMaintainable`), proved in `theo_cqNotIneq_q_hierarchical_cde_lower`, `thm_qh_cq_semiring_lower_bound`, and `theo_lower_bound_q_hierarchical`.

8. **Explicit matrix-query lower-bound conditions (`theo:lower-bound-free-connex-matrix`, `theo:lower-bound-q-hierarchical-matrix`)**:
   - The reductions from `conj-MATLANG` to self-join-free domain-bounded CQs (`cq_domIneq_completion`, `cq_domIneq_completion_coveredQH` in `MatEncReduction.lean`) explicitly record `mQ.HasGuardedDims` (so output dimensions are guarded by matrix expressions) and `mQ.NoRepeatMat` (so the translated CQ is self-join-free).

## Module Overview

- **Core Semantics & Complexity**: `Semiring.lean`, `Matlang.lean`, `MatlangFragments.lean`, `FirstOrder.lean`, `Encodings.lean`, `RAM.lean`, `Complexity.lean`.
- **`sum-MATLANG` ↔ `FO⁺` / `CQ`**: `PrenexEq.lean`, `SumToFO.lean`, `SumToFOQuery.lean`, `SumToCQ.lean`, `FOToSum.lean`, `MatEncReduction.lean`.
- **Query Plans, `FO^∧_2`, `fc-MATLANG`, `h-FO^∧_2`, `qh-MATLANG`**: `ChordalDirac.lean`, `FreeConnexHypergraph.lean`, `JoinTreeSurgery.lean`, `QueryPlans.lean`, `QueryPlanEquiv.lean`, `GuardedQP.lean`, `FreeConnexFO2.lean`, `FO2ToFcLang.lean`, `FcLangToFO2.lean`, `FreeConnexMatlang.lean`, `QHierarchicalFO2.lean`, `SimpleLangToFO2.lean`, `FO2HToQhLang.lean`, `QhLangToFO2H.lean`, `QHierarchicalMatlang.lean`, `QHierarchicalCQ.lean`.
- **`URAM` Data Structures & Static Enumeration (`CDoLin`)**: `RAMDataStructures.lean`, `RAMIterators.lean`, `RAMTableOps.lean`, `RAMTableAlgebra.lean`, `RAMTableEnum.lean`, `RAMBoxCombinators.lean`, `BagTableEval.lean`, `PureIneqEnum.lean`, `FreeConnexFilter.lean`, `FreeConnexSplit.lean`, `FreeConnexPhase1.lean`, `FreeConnexYannakakis.lean`, `FreeConnexPlanEval.lean`, `FreeConnexCombine.lean`, `FreeConnexUpper.lean`, `FreeConnexMatlangUpper.lean`.
- **Static Lower Bounds (`CDoLin`)**: `URAMTrieAndSim.lean`, `URAMTrieDedup.lean`, `FreeConnexLowerBase.lean`, `FreeConnexLowerGadgets.lean`, `FreeConnexLowerTri.lean`, `FreeConnexLowerHyper.lean`, `FreeConnexLowerCQ.lean`, `FreeConnexLowerMat.lean`.
- **Dynamic Maintenance (`Maintainable`) Upper & Lower Bounds**: `QHierarchicalVTree.lean`, `QHierarchicalVTreeFactor.lean`, `QHierarchicalVTreeDyn.lean`, `QHierarchicalDynCore.lean`, `QHierarchicalDynFree.lean`, `QHierarchicalPlanDyn.lean`, `QHierarchicalPlanEnum.lean`, `QHierarchicalCombine.lean`, `QHierarchicalIneqLift.lean`, `QHierarchicalUpper.lean`, `QHierarchicalMatlangUpper.lean`, `QHierarchicalLowerWitness.lean`, `QHierarchicalLowerReduce.lean`, `QHierarchicalLowerOMv.lean`, `QHierarchicalLowerOMvProg.lean`, `QHierarchicalLowerOMvUpd.lean`, `QHierarchicalLowerOMvExec.lean`, `QHierarchicalLowerCQ.lean`, `QHierarchicalLowerMat.lean`.
- **Root Umbrella**: `Papers/arxiv_2310_04118.lean`.
