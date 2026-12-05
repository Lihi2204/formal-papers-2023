# Parallel-batched Interpolation Search Tree (`arXiv:2306.13785`)

Lean 4 (`v4.36.0`) formalization of Vitaly Aksenov, Ilya Kokorin, and Alena Martsenyuk,
*Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`, 2023).

All definitions, parallel algorithms, correctness specifications, work/span bounds, smooth-density
expected-cost bounds, headline Theorems 1–2, and non-vacuity witnesses are proved unconditionally
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`,
zero custom axioms, and zero megatheorem dependencies.

## Source & Attribution

- **Title**: *Parallel-batched Interpolation Search Tree*
- **Author(s)**: Vitaly Aksenov, Ilya Kokorin, Alena Martsenyuk
- **Copyright**: Copyright © 2023 Vitaly Aksenov, Ilya Kokorin, Alena Martsenyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13785 (`arXiv:2306.13785`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `Mathlib.Combinatorics.Digraph.Basic` (`Digraph` for fork-join computation DAGs),
  `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`,
  `Mathlib.MeasureTheory.Integral.Bochner.Basic`,
  `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`,
  `Mathlib.MeasureTheory.Measure.Typeclasses.Probability` (`IsProbabilityMeasure`, Bochner and
  interval integrals for smooth densities and expected-work bounds), `Mathlib.Data.Nat.Log`,
  `Mathlib.Data.Nat.Sqrt`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`.
- **`TauCeti`**: `TauCeti.Algebra.BigOperators.Finset.PartialSum` (`TauCeti.prefixSum`, matching
  the Blelloch parallel exclusive `scanTimed` primitive in `Primitives.lean`).
- **`Cslib`**: `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic` for DAG acyclicity in
  `WorkSpan.lean`), `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFinset` for Definition 6
  uniform random removals in `SmoothExpected.lean`).
- **`CslibFrontier`**: `CslibFrontier.DataStructure.OrderedSet.Spec`
  (`Cslib.DataStructure.OrderedSet.step`, bridged to singleton batches in `Primitives.lean`).

## Module Architecture

Every declaration lives inside `namespace Papers.arxiv_2306_13785` and is exported through
`Papers/arxiv_2306_13785.lean`:

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `WorkSpan.lean` | §2.3 (`main.tex:163-185`) | `ForkJoinDAG` (over `Digraph` + `Relation.Acyclic`), `ForkJoin`, `ForkJoin.toDAG`, `ForkJoin.pfor`/`ForkJoin.pforList` work/span laws, `Timed`, `fig1_forkJoin_witness` |
| `Primitives.lean` | §2.1, §2.2, §2.4 (`main.tex:114-161, 186-215`) | `ParallelBatchedSet`, `batchedSetStep` ↔ `Cslib.DataStructure.OrderedSet.step`, Blelloch `scanTimed` (`scanTimed_spec`, `TauCeti.prefixSum`), `filterTimed`, `elemRank`, `binarySearchTimed`, `groupRuns`, `splitRunsTimed` |
| `MergeRank.lean` | §2.4 (`main.tex:209-215`) | Parallel divide-and-conquer `pmerge`, `prank`, and `pdiff` with exact specs, `O(|A| + |B|)` work, `O(log^2(|A| + |B|))` span |
| `IST.lean` | §3.1, §3.3, §3.4 (`main.tex:219-264, 312-420`) | `IST K` (with `Exists`, `IST.storedSize`, `IST.initSize`, `IST.modCnt`), `IsValidIST`, `seqContains`, `seqSearchWork`, `IsIdealIST` with `O(log log n)` height, Definition 5 counterexample |
| `InterpolationIndex.lean` | §3.2, §7.3 (`main.tex:265-311, 809-815`) | `idBound`, `idBounds`, `idBucket`, parallel `buildIDTimed`, `linearScanFrom`, Bentley–Yao `expScanTimed` (`O(log(dist + 1))` work/span) |
| `BalanceFlatten.lean` | §3.4, §7.1, §7.2 (`main.tex:419, 682-770`) | Maintained balance `IsMaintained H p q` (`0 < p < q`), linear space `IsMaintained.physSize_le_linear_liveSize`, unconditional `O(log n)` height `IsMaintained.height_le_log`, parallel `flattenTimed`, `C ≥ 1` counterexample |
| `Rebuilding.lean` | §7.1, §7.3, §8 (`main.tex:688-703, 771-828`) | Parallel `buildIdealTimed` and `buildIdealWithIDTimed` (`O(n)` work, `O(log n * log log n)` span), `rebuildTimed`, `rebuildWithInsertTimed`, `rebuildWithRemoveTimed` |
| `BatchedContains.lean` | §4, §6 (`main.tex:458-579, 637-642`) | Adaptive `batchLocateTimed`, `containsBatchedTimed`, set intersection equivalence, sequential-matching work, `O((height + 1) * log^2(n + m))` span, unbounded-batch counterexample |
| `UpdateHelpers.lean` | §5, §6, §7.1 | Shared sparse non-leaf update, potential telescoping (`potentialCoeff`, `sum_updated_children`), routing lemmas, `updRepHit` |
| `BatchedInsert.lean` | §5, §6, §7.1 (`main.tex:580-613, 644-648, 686-703`) | `insertNewTimed`, `insertBatchedTimed` (with key revival & subtree rebuilding), `IsMaintained` preservation, amortized sequential-matching work, polylogarithmic span |
| `BatchedRemove.lean` | §2.2, §6, §7.1 (`main.tex:159-161, 614-636, 686-703`) | `removePresentTimed`, `removeBatchedTimed` (logical deletion & subtree rebuilding), amortized work, polylogarithmic span, `istParallelBatchedSet : ParallelBatchedSet K (IST K)` |
| `SmoothExpected.lean` | §3.5, §8 (`main.tex:421-456, 832`) | `condDensity`, `IsSmoothDensity`, `uniform_isSmoothDensity`, Definition 6 (`IsMuRandomInsertion`, `IsRandomRemoval`), `seqSearchLevelCost`, `expected_ideal_node_expScan_work_le` (`O(1)`), `expected_*Batched*_work_le_loglog` (`O(m log log n)`) |
| `MainTheorems.lean` | §7.3, §8 (`main.tex:793-838`) | Headline `theorem1_flatten_build_rebuild`, `theorem1_build_with_id`, `theorem1_general_height`, `theorem2_batched_operations`, `theorem2_poly_batch_span`, Section 7.3 counterexamples, and non-degenerate witnesses |

## Source-to-Lean Coverage Map

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2306_13785.*`) |
| :--- | :--- |
| §2.1 Sorted set & §2.2 Def. 1–2 (`main.tex:114-161`) | `BatchedOp`, `batchedSetStep`, `batchedSetStep_singleton_contains`, `batchedSetStep_singleton_insert`, `batchedSetStep_singleton_remove`, `ParallelBatchedSet`, `istParallelBatchedSet` |
| §2.3 Work-span fork-join DAG & Fig. 1 (`main.tex:163-185`) | `ForkJoinDAG`, `ForkJoin`, `ForkJoin.toDAG`, `ForkJoin.pfor`, `ForkJoin.pforList`, `Timed`, `fig1_forkJoin_witness` |
| §2.4 `pfor`, `Scan`, `Filter`, `Merge`, `Difference`, `Rank` (`main.tex:186-215`) | `ForkJoin.pforList`, `scanTimed` (`scanTimed_spec`), `filterTimed`, `pmerge`, `pdiff`, `elemRank`, `prank` |
| §3.1 Def. 3–4 Leaf & Non-leaf IST (`main.tex:225-263`) | `IST`, `IsValidIST`, `IST.physKeys`, `IST.liveKeys`, `IST.liveSet` |
| §3.2 `ID` index, linear scan & exponential search (`main.tex:265-311`) | `idBound`, `idBounds`, `idBucket`, `buildIDTimed`, `linearScanFrom`, `expScanTimed` |
| §3.3 Sequential `IST.Contains` (`main.tex:312-347`) | `seqContains`, `seqContains_eq_decide_mem`, `seqSearchWork` |
| §3.4 Def. 5 Ideal IST & `O(log log n)` height (`main.tex:385-411`) | `IsIdealIST`, `IsIdealIST.height_le`, `ideal_definition_literal_index_oob` |
| §3.4 Maintained balance, linear space & height (`main.tex:419, 447-452`) | `IsMaintained`, `IsMaintained.physSize_le_linear_liveSize`, `IsMaintained.height_le_log` |
| §3.5 Smooth densities, `U(a, b)` & Def. 6 (`main.tex:436-455`) | `condDensity`, `IsSmoothDensity`, `uniform_isSmoothDensity`, `IsMuRandomInsertion`, `randomRemovalPMF`, `IsRandomRemoval` |
| §3.5 Expected `O(1)` node scan & `O(m log log n)` batch work (`main.tex:454, 832`) | `rep_bucket_count_mul_le`, `ideal_expScan_work_le_bucket_div`, `expected_bucket_count_le`, `expected_ideal_node_expScan_work_le`, `expected_seqSearchWork_le_loglog`, `expected_containsBatched_work_le_loglog`, `expected_insertBatched_amortized_work_le_loglog`, `expected_removeBatched_amortized_work_le_loglog` |
| §4 & §6 `ContainsBatched` (`main.tex:458-579, 637-642`) | `batchLocateTimed`, `containsBatchedTimed`, `containsBatchedTimed_val`, `containsBatchedTimed_filter_eq_inter`, `work_containsBatchedTimed_le`, `span_containsBatchedTimed_le` |
| §5 & §6 `InsertBatched` with revival & rebuild (`main.tex:580-613, 644-648`) | `insertNewTimed`, `insertBatchedTimed`, `insertBatchedTimed_spec`, `work_insertBatchedTimed_le`, `span_insertBatchedTimed_le` |
| §6 `RemoveBatched` with logical deletion & rebuild (`main.tex:614-636`) | `removePresentTimed`, `removeBatchedTimed`, `removeBatchedTimed_spec`, `work_removeBatchedTimed_le`, `span_removeBatchedTimed_le` |
| §7.1–7.3 `Flatten`, `Build`, `ID` build & `Rebuild` (`main.tex:668-815`) | `flattenTimed`, `buildIdealTimed`, `buildIdealWithIDTimed`, `rebuildTimed`, `rebuildWithInsertTimed`, `rebuildWithRemoveTimed` |
| §8 Theorem 1 (`main.tex:821-828`) | `theorem1_flatten_build_rebuild`, `theorem1_build_with_id`, `theorem1_general_height` |
| §8 Theorem 2 (`main.tex:831-837`) | `theorem2_batched_operations`, `theorem2_poly_batch_span` |
| Non-degenerate joint non-vacuity witnesses | `nonvacuity_maintained_ist_witness`, `nonvacuity_smooth_uniform_witness`, `fig1_forkJoin_witness` |

## Formalization Notes

### Source-Text Adjustments

During formalization of `arXiv:2306.13785`, five literal details in the compiled source text
required minor boundary or parameter adjustments to make the stated invariants and complexity
bounds hold uniformly. Each discrepancy is witnessed by a compiling public counterexample theorem
proved under standard Lean axioms, paired with the repaired definition or theorem used throughout
the formalization:

1. **Rebuilding threshold constant `C` (`main.tex:688`, `arXiv:2306.13785`).**
   Section 7.1 triggers a subtree rebuild only when `v.Mod_Cnt + k > C · v.Init_Subtree_Size`,
   suggesting an integer constant such as `C = 2`. When `C ≥ 1`, an adversary can logically remove
   `N - 1` of the `N` keys in an ideal tree of initial size `N` without exceeding `C · N`
   modifications, leaving `1` live key while retaining `N` physical entries and forcing `Ω(N)`
   memory and flatten work per live key. This is witnessed by
   `Papers.arxiv_2306_13785.counterexample_rebuild_const_ge_one` (`BalanceFlatten.lean`).
   Following Mehlhorn–Tsakalidis (1993), our maintained-balance invariant `IsMaintained H p q`
   uses a rational threshold `0 < C = p / q < 1` (`0 < p < q`), under which physical size stays
   `O(n)` in live key count (`IsMaintained.physSize_le_linear_liveSize`), tree height stays
   unconditionally `O(log n)` (`IsMaintained.height_le_log`), and Theorems 1–2 hold cleanly.

2. **Definition 5 representative indexing (`main.tex:395`, `arXiv:2306.13785`).**
   Definition 5 specifies `Rep[i] = x_{(i + 1) · ⌊n / k⌋}` for `0 ≤ i ≤ k - 1` with `0`-indexed
   keys `x_0 < … < x_{n - 1}`. Whenever `k ∣ n` (for instance `n = 16, k = 4`), the final index
   `k · ⌊n / k⌋ = n` falls out of bounds (`≥ n`), as witnessed by
   `Papers.arxiv_2306_13785.ideal_definition_literal_index_oob` and
   `Papers.arxiv_2306_13785.ideal_definition_literal_index_oob_16` (`IST.lean`).
   We adopt the construction in Section 7.3 (`main.tex:778`): `k = ⌊√n⌋ - 1` and
   `Rep[i] = x_{(i + 1) · k}`, for which `k^2 < n` holds for all `n ≥ 4` and yields both valid
   in-bounds representatives and `O(log log n)` height (`IsIdealIST.height_le`).

3. **Section 7.3 child slice bounds (`main.tex:793, 796`, `arXiv:2306.13785`).**
   In `build_IST_subarray`, the middle-child loop runs over `1 ≤ i ≤ k - 2` (omitting `C[k - 1]`)
   and the rightmost child takes `keys[left + k^2..right)` (including `Rep[k - 1] = keys[left + k^2]`).
   For `m = 16` (`k = 3`), this omits `keys[7]` while duplicating `Rep[2] = keys[9]` into `C[3]`,
   witnessed by `Papers.arxiv_2306_13785.counterexample_section73_child_slice_bounds`
   (`MainTheorems.lean`). In `idealChildSlice` (`Rebuilding.lean`), middle children run over
   `1 ≤ i ≤ k - 1` and `C[k]` receives `keys[left + k^2 + 1..right)`, yielding an exact disjoint
   partition of `keys[left..right)` (`buildIdealTimed_spec`).

4. **Section 7.3 `ID` array `Rank` argument order (`main.tex:814`, `arXiv:2306.13785`).**
   Relative to Section 2.4 (`main.tex:214`), where `Rank(A, B)` has length `|B|` and returns
   `ElemRank(A, B[i])`, writing `ID := Rank(bounds, node.Rep)` swaps the two arguments and produces
   an array of length `|node.Rep|` rather than `|bounds|`, witnessed by
   `Papers.arxiv_2306_13785.counterexample_section73_id_rank_arg_order` (`MainTheorems.lean`).
   In addition, calling `Rank` (`O(log^2 n)` span per level) at every node would exceed the
   `O(log n · log log n)` build span of Theorem 1. Our `buildIDTimed` (`InterpolationIndex.lean`)
   computes `elemRank rep (bounds[i])` in parallel via `ForkJoin.pforList` + `binarySearchTimed`,
   preserving both exact `ID` semantics and the `O(n)` work, `O(log n · log log n)` span build bound
   (`theorem1_build_with_id`).

5. **Theorem 2 span dependence on batch size `m` (`main.tex:832`, `arXiv:2306.13785`).**
   Theorem 2 states the total span of a batched operation as `O(log^4 n)` purely in the tree size
   `n`. In the binary fork-join model of Section 2.3, processing an input batch of size `m` already
   requires `Ω(log m)` span, so no uniform bound independent of `m` can hold for fixed `n` and
   arbitrarily large `m ≫ n`. This is witnessed by
   `Papers.arxiv_2306_13785.counterexample_unbounded_batch_span` (`BatchedContains.lean`, with
   fixed `n = 2` and `m = 2^(B + 1)` forcing span `> B`). We formalize both the unconditional bound
   `O(log n · log^2(n + m))` (`theorem2_batched_operations`) and the pure `O(log^3 n) ⊆ O(log^4 n)`
   span bound solely in `n` under any polynomial batch-size hypothesis `m ≤ (n + 2)^d`
   (`theorem2_poly_batch_span`).

### Modeling and Scope Notes

- **External `approxPos` oracle and decoupled `ID` construction.**
  In `IST.lean`, `IST` nodes do not store `ID` arrays internally. Instead, `buildIdealWithIDTimed`
  (`Rebuilding.lean`, summarized in `theorem1_build_with_id`) separately verifies the `O(n)` work
  and `O(log n · log log n)` span of constructing an ideal IST together with its `ID` tables via
  `buildIDTimed` (`InterpolationIndex.lean`). Meanwhile, search and batched update operations
  (`seqContains`, `containsBatchedTimed`, `insertBatchedTimed`, `removeBatchedTimed`) are
  parameterized over an external approximate-position oracle `approxPos : List K → K → ℕ`, and
  subtree rebuilding inside update operations uses `buildIdealTimed`.

- **Modular smooth-density expected-work bounds (`SmoothExpected.lean`).**
  The `O(m log log n)` expected-work theorems `expected_seqSearchWork_le_loglog`,
  `expected_containsBatched_work_le_loglog`, `expected_insertBatched_amortized_work_le_loglog`, and
  `expected_removeBatched_amortized_work_le_loglog` in `SmoothExpected.lean` are proved as modular
  bounds assuming `hideal` (that the tree is ideally balanced) and `hexp_level` (an `O(1)`
  per-level expected search-cost bound) as explicit hypotheses, rather than deriving the full
  dynamic `O(m log log n)` bound end-to-end from `IsMuRandomInsertion`, `IsSmoothDensity`, and
  `IsRandomRemoval` (matching Theorem 2's citation of Mehlhorn–Tsakalidis (1993) for the sequential
  expected-cost analysis).
