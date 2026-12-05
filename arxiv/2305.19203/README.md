# Colored E-Graph: Equality Reasoning with Conditions (`arXiv:2305.19203`)

This package formalizes the mathematical framework, data-structure invariants, clone-semantics
equivalences, optimization theorems, combinatorial identities, and worked examples of Eytan Singher
and Shachar Itzhaky, *Colored E-Graph: Equality Reasoning with Conditions* (`arXiv:2305.19203`).

All declarations reside in `namespace Papers.arxiv_2305_19203`, are re-exported by
[`Papers/arxiv_2305_19203.lean`](Papers/arxiv_2305_19203/), and are proved completely without
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope:** Sections 1–4 of `main.tex` present all definitions,
invariants, clone-semantics claims, optimizations, combinatorial counts, and worked examples in
prose (the source paper contains no numbered theorem environments); all of these mathematical
results—together with the relative e-node overhead formula from Section 5 (`main.tex:859-860`) and
the exponential binary case-split count (`main.tex:189, 385`)—are formalized and verified. The
empirical benchmark measurements in Section 5 (Table 1 and Figures 3–4: wall-clock timings,
timeouts, and out-of-memory counts across `egg` and `colored-egg` implementations) are experimental
evaluation data rather than mathematical claims and are outside the scope of formal proof.

## Source & Attribution

- **Title**: *Colored E-Graph: Equality Reasoning with Conditions*
- **Author(s)**: Eytan Singher, Shachar Itzhaky
- **Copyright**: Copyright © 2023 Eytan Singher, Shachar Itzhaky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19203 (`arXiv:2305.19203`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **First-order terms & semantics (`Mathlib`):** `FirstOrder.Language`,
  `FirstOrder.Language.Term`, `FirstOrder.Language.Term.subst`,
  `FirstOrder.Language.Structure`, and `FirstOrder.Language.Term.realize` from
  `Mathlib.ModelTheory.Syntax` and `Mathlib.ModelTheory.Semantics`.
- **Equivalence relations (`Mathlib`):** `Setoid`, `Setoid.ker`, and `Setoid.completeLattice` from
  `Mathlib.Order.Setoid.Basic`.
- **Finite partitions & verified union-find (`CslibFrontier`):**
  `Cslib.DataStructure.DisjointSet.Partition` (`Partition.discrete`, `Partition.merge`,
  `Partition.classOf`, `Partition.components`, `Partition.numComponents`, `Partition.toSetoid`)
  from `CslibFrontier.DataStructure.DisjointSet.Spec`, and
  `Cslib.DataStructure.DisjointSet.UnionFind` (`UnionFind.State`, `UnionFind.init`,
  `UnionFind.step`, `UnionFind.Rep`, `UnionFind.impl`, `UnionFind.stepBound`) from
  `CslibFrontier.DataStructure.DisjointSet.UnionFind`.

## Modules

| Module | Summary |
| :--- | :--- |
| [`TermCongruence.lean`](Papers/arxiv_2305_19203/TermCongruence.lean) | First-order term congruences, congruence closure, root-assumption reuse, multi-color & binary case-split soundness, conditional rewrite rules. |
| [`PartitionOps.lean`](Papers/arxiv_2305_19203/PartitionOps.lean) | Coarsening order (`PartitionLe`), canonical representatives (`partitionRep`), partition joins (`partitionJoin`), and extension operations on `Partition n`. |
| [`EGraph.lean`](Papers/arxiv_2305_19203/EGraph.lean) | E-nodes, e-graphs, parent sets, hashcons lookup, canonicality, congruence invariants, computable rebuilding & rebuild depth, insertion, e-matching soundness & completeness, and `UnionFindEGraph` realization. |
| [`ColoredEGraph.lean`](Papers/arxiv_2305_19203/ColoredEGraph.lean) | Clone-family semantics (`CloneFamily`), multi-level union-find order isomorphism (`coarseningEquivRepPartition`), `ColoredEGraph`, clone-equivalence across all operations, sibling e-matching, and monochrome insertion soundness. |
| [`Optimizations.lean`](Papers/arxiv_2305_19203/Optimizations.lean) | Combinatorial black-canonical node count, `OptColoredEGraph` with unique colored canonicalization, deferred pruning (`pruneColor`), colored class minimization (`minimizeColorClasses`), black-reuse rebuilding (`rebuildColorReuseBlack`), forked e-matching bijection (`colorMatchPathEquivBlackSumForked`), and overhead identities. |
| [`Examples.lean`](Papers/arxiv_2305_19203/Examples.lean) | Worked examples from Sections 1–4 (`a · (b + c)`, `max`/`min`/`|x - y|`, 16-case `filter`, `1 · ?v` duplicate matches, `f(f(x)) = f(g(y))` rebuild depth 2 vs 1) and unconditional joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All line references below point to `main.tex` (`arXiv:2305.19203`).

| Source reference (`main.tex`) | Topic in paper | Lean declaration(s) in `Papers.arxiv_2305_19203` |
| :--- | :--- | :--- |
| §1 (`L102–104`), §3 (`L413–431`) | Exhaustive multi-color & binary case-split soundness | `caseSplit_sound`, `binaryCaseSplit_sound` |
| §1 (`L162–208`) | `filter` case split & 16-case commutativity | `example_filter_comm_16cases`, `nested_binary_splits_clone_count` |
| §2 (`L241–295`) | Congruence relation, e-nodes, e-classes, parents, canonicality & congruence invariants | `TermCongruence`, `CongruenceClosure`, `ENode`, `EGraph`, `EGraph.parents`, `EGraph.IsCanonical`, `EGraph.IsCongruent`, `EGraph.represents_unique_of_isCongruent`, `EGraph.termEquiv_congr_of_isCongruent` |
| §2 (`L266–278`) | Worked 5-e-class e-graph for `a · (b + c)` | `arithMulAddEGraph`, `example_abc_canonical_and_congruent`, `example_abc_parents`, `example_abc_represents` |
| §2 (`L283–296`) | Union-find backing & `O(log n)` operations | `UnionFindEGraph`, `unionFindEGraph_init`, `unionFindEGraph_union_correct`, `unionFindEGraph_same_correct` |
| §2 (`L297–340`) | Hashcons lookup, rebuilding, insertion, e-matching & conditional rewrites | `EGraph.hashconsLookup_eq_some_of_mem`, `EGraph.rebuild_isCongruent`, `EGraph.rebuild_minimal`, `EGraph.insertENode_spec`, `EGraph.insertTerm_sound`, `EGraph.matches_sound`, `EGraph.matches_complete`, `CondRewriteRule`, `condRewriteStep_sound` |
| §3 (`L383–440`) | Clone-family semantics & black-to-color monotonicity | `CloneFamily`, `CloneFamily.coloredClass_eq_biUnion_black`, `CloneFamily.blackRepresents_imp_colorRepresents`, `CloneFamily.blackTermEquiv_imp_colorTermEquiv` |
| §3 (`L394–431`, Figs. 1–2) | `max(x, y)` and `max(x, y) - min(x, y) = \|x - y\|` | `maxMinColoredEGraph`, `example_max_min_colored_proof`, `example_max_min_abs_sound` |
| §3.1 (`L446–467`) | Multi-level union-find bijection on black representatives | `BlackRep`, `RepPartition`, `coarseningEquivRepPartition`, `coarseningEquivRepPartition_le_iff` |
| §3.1–3.2 (`L456–560`) | Colored e-graph operations equivalent to clone semantics | `ColoredEGraph`, `ColoredEGraph.toCloneFamily_blackUnion`, `ColoredEGraph.toCloneFamily_coloredUnion`, `ColoredEGraph.toCloneFamily_rebuildAll`, `ColoredEGraph.toCloneFamily_addFreshENode`, `ColoredEGraph.siblingMatches_iff_cloneMatches` |
| §3.2 (`L516–518`) | Monochrome insertion + colored union soundness | `ColoredEGraph.monochromeInsert_and_coloredUnion_conservative_black`, `ColoredEGraph.monochromeInsert_and_coloredUnion_conservative_other_color`, `ColoredEGraph.monochromeInsert_and_coloredUnion_termEquiv_sound` |
| §4 (`L597–611`) | Duplicate matching & combinatorial black-canonical node count `∏ i, \|[xᵢ]_c\|` | `blackCanonNodesFor`, `card_blackCanonNodesFor`, `blackCanonNodesFor_isCanonical_and_col_congr`, `example_mulOne_matches_3_vs_2` |
| §4.1 (`L617–646`) | Colored e-node storage, unique colored canonicalization & deferred pruning | `OptColoredEGraph`, `OptColoredEGraph.insertColoredENode_preserves_uniqueColoredCanon`, `OptColoredEGraph.card_colored_entries_with_canon_le_one`, `OptColoredEGraph.pruneColor_represents_iff`, `OptColoredEGraph.pruneColor_matches_iff`, `OptColoredEGraph.pruneColor_isCongruent`, `OptColoredEGraph.pruneColor_totalColoredNodes_lt` |
| §4.1 (`L649–654`) | Colored e-class minimization (at most one dedicated black class) | `OptColoredEGraph.IsColorDedicated`, `OptColoredEGraph.minimizeColorClasses_colorEGraph_self`, `OptColoredEGraph.minimizeColorClasses_at_most_one_black_class`, `OptColoredEGraph.minimizeColorClasses_preserves_black_represents` |
| §4.2 (`L657–665`) | Rebuilding colored e-graphs by reusing black rebuilds | `OptColoredEGraph.rebuildColorReuseBlack_eq_naive`, `OptColoredEGraph.rebuildDepth_reuseBlack_le_naive`, `example_fg_rebuildDepth_strict_reduction` |
| §4.3 (`L668–678`) | Forked colored e-matching soundness, disjointness & completeness | `ColorMatchPath`, `BlackMatchPath`, `ForkedMatchPath`, `colorMatchPathEquivBlackSumForked`, `colorMatches_iff_black_or_forked` |
| §5 (`L859–860`) | Relative e-node overhead per assumption & clone-vs-colored saving | `relativeENodeOverhead`, `clone_vs_colored_overhead_saving` |
| Verification | Unconditional non-degenerate joint witnesses | `witness_optColoredEGraph_pruning_minimization_forking`, `witness_unionFindEGraph_realization` |
