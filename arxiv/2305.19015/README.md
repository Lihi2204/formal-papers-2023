# Optimal Energetic Paths for Electric Cars (`arXiv:2305.19015`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dani Dorfman, Haim Kaplan, Robert E. Tarjan, and Uri Zwick,
*Optimal energetic paths for electric cars* (`arXiv:2305.19015`). Every compiled definition,
lemma, theorem, corollary, figure counterexample, and algorithmic complexity bound in
`main.tex` (`arXiv:2305.19015v1`) is formalized in `namespace Papers.arxiv_2305_19015`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with a documented repair and compiling counterexample for Corollary 3.2
(see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Optimal energetic paths for electric cars*
- **Author(s)**: Dani Dorfman, Haim Kaplan, Robert E. Tarjan, Uri Zwick
- **Copyright**: Copyright © 2023 Dani Dorfman, Haim Kaplan, Robert E. Tarjan, Uri Zwick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19015 (`arXiv:2305.19015v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2305_19015/Defs.lean` — Weighted digraphs (`WeightedDigraph`), walks, battery
  clamping and energetic addition `⊕_B`, operational battery semantics, Definition 2.1,
  Lemma 2.2, Definition 2.3, negative-cycle predicates, valid potentials, and minimum
  energetic path trees (`IsMinEnergeticTree`).
- `Papers/arxiv_2305_19015/Properties.lean` — Simple-path shortening and attainment of
  `δ_B(s, t)`, capacity monotonicity, initial-charge non-monotonicity witnesses, arbitrary
  initial-charge source-addition reduction, arc-cost clamping invariance, comparison with
  standard shortest paths, and the Figure 1 single-target tree counterexample.
- `Papers/arxiv_2305_19015/Verification.lean` — Corollary 3.2 (repaired with `d s ≤ 0`),
  compiling counterexample without `d s ≤ 0`, and the shared predecessor-tree invariant
  `PredInv` (producing a spanning out-arborescence via `Digraph.IsOutArborescence`).
- `Papers/arxiv_2305_19015/BellmanFord.lean` — Queue-based energetic Bellman–Ford algorithm
  `e-BF`, pass invariants, termination, predecessor tree, and Theorem 3.1 with `O(mn)`
  operation bound.
- `Papers/arxiv_2305_19015/Dijkstra.lean` — Valid potential existence via upstream
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`, `A*`-style `e-Dijkstra`, the key
  invariant (Lemma 4.1), correctness with an `O(m + n log n)` Fibonacci-heap bound and
  non-negative arc-cost special case (Theorem 4.2), and the `O(mn + n^2 log n)` all-pairs
  algorithm (Corollary 4.3).
- `Papers/arxiv_2305_19015/MinInitCharge.lean` — Maximum final charge
  `α_B(s, t) = B - δ_B(s, t)` (using `WithTop.toEReal` from `TauCeti.Data.EReal.Operations`),
  Lemma 5.1, Corollary 5.2 (`β_B^G(s, t) = δ_B^{G←}(t, s)`), single-target and all-pairs
  minimum initial-charge algorithms, and concrete joint-hypothesis non-vacuity witnesses
  (`nonvacuity_main_theorems`).

## Upstream Libraries Reused

- **Mathlib**: `Digraph`, `Quiver.Path` (walks, vertices, additive weights), `WithTop`
  (`WithTop.isGLB_sInf'`, `WithTop.sInf_empty`), `EReal`, `Asymptotics.IsBigO`, `Nat.log`.
- **TauCeti**: `WithTop.toEReal` and extended-real order/arithmetic API from
  `TauCeti.Data.EReal.Operations`.
- **CslibFrontier**:
  - `Digraph.reverse`, `Digraph.IsInArborescence`, `Digraph.IsOutArborescence`,
    `Digraph.outParentDigraph`, `Digraph.isOutArborescence_outParentDigraph_iff`,
    `Digraph.IsBranching`, `Digraph.branchingDigraph`, `Digraph.isBranching_branchingDigraph_iff`
    (`CslibFrontier.Foundations.Combinatorics.Digraph.{Arborescence,Branching}`);
  - `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`, `bellmanFord_eq_none_iff`,
    `bellmanFord_eq_some`, `check_distances`, `distances_self_le`
    (`CslibFrontier.Algorithms.Lean.BellmanFord.Basic`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_19015` | Notes |
| :--- | :--- | :--- |
| §1–2 `⊕_B` non-associativity (`main.tex:210`) | `eAdd_not_assoc_of_pos`, `eAdd_not_assoc_neg_example` | `Defs.lean` |
| Definition 2.1 (`main.tex:200-203`) | `traverseCharge`, `pathEnergeticCostFrom`, `pathEnergeticCost` | `Defs.lean` |
| Lemma 2.2 (`main.tex:213-219`) | `pathEnergeticCost_nil`, `pathEnergeticCost_cons`, `pathEnergeticCost_eq_foldl` | `Defs.lean` |
| Definition 2.3 (`main.tex:230-234`) | `energeticCostFrom`, `energeticCost`, `IsMinEnergeticPath` | `Defs.lean` |
| §2 simple path attainment (`main.tex:236`) | `exists_isSimple_walk_le`, `exists_isSimple_isMinEnergeticPath` | `Properties.lean` |
| §1–2 initial-charge reduction & clamping (`main.tex:155, 224-228`) | `energeticCostFrom_eq_addInitSource`, `energeticCostFrom_clampGraph` | `Properties.lean` |
| §1–2 capacity monotonicity & initial-charge non-monotonicity (`main.tex:161-162`) | `energeticCostFrom_anti_capacity`, `energeticCostFrom_can_decrease_with_init`, `energeticCostFrom_can_increase_with_init` | `Properties.lean` |
| §2 comparison with standard shortest paths (`main.tex:239, 360`) | `stdDist_le_energeticCostFrom`, `energeticCostFrom_of_nonneg`, `energeticCostFrom_eq_stdDist_iff` | `Properties.lean` |
| Figure 1 (`main.tex:240-250`) | `figureOneGraph`, `figureOneGraph_hasNoNegativeCycles`, `no_single_target_min_energetic_tree` | `Properties.lean` |
| Theorem 3.1 (`main.tex:268-271`) | `eBF`, `eBF_queue_empty`, `eBF_correct`, `eBF_isBigO_mn` | `BellmanFord.lean` |
| Corollary 3.2 (`main.tex:353-356`) | `energeticCost_eq_of_relax_le`, `corollary_verify_counterexample_without_source_zero` | Repaired with `d s ≤ 0`; see Formalization Notes |
| §4 valid potentials ↔ no negative cycles (`main.tex:362, 397`) | `hasNoNegativeCycles_of_isValidPotential`, `computePotential_spec`, `exists_isValidPotential_iff_hasNoNegativeCycles` | Uses `Cslib.Algorithms.Lean.BellmanFord` |
| Lemma 4.1 (`main.tex:374-376`) | `eDijkstra_key_invariant` | `Dijkstra.lean` |
| Theorem 4.2 (`main.tex:386-389`) | `eDijkstra`, `eDijkstra_correct`, `eDijkstra_nonneg_correct`, `eDijkstra_isBigO_linearithmic` | `Dijkstra.lean` |
| Corollary 4.3 (`main.tex:401-403`) | `allPairsEnergeticPaths`, `allPairsEnergeticPaths_correct`, `allPairsEnergeticPaths_isBigO` | `Dijkstra.lean` |
| §5 maximum final charge (`main.tex:409, 411`) | `maxFinalCharge`, `maxFinalCharge_eq_sub` | `MinInitCharge.lean` |
| Lemma 5.1 (`main.tex:416-423`) | `pathMinInitCharge_nil`, `pathMinInitCharge_prepend`, `pathMinInitCharge_eq_foldr`, `pathMinInitCharge_eq_reverse_pathEnergeticCost` | `MinInitCharge.lean` |
| Corollary 5.2 (`main.tex:425-427`) | `minInitCharge`, `minInitCharge_eq_sInf_energeticCostFrom`, `minInitCharge_eq_reverse_energeticCost` | `MinInitCharge.lean` |
| §5 single-target & all-pairs min initial charge (`main.tex:429-430`) | `singleTargetMinInitCharge_correct`, `allPairsMinInitCharge_correct` | `MinInitCharge.lean` |
| Joint non-vacuity witness | `nonvacuity_main_theorems` | `MinInitCharge.lean` |

## Formalization Notes

1. **Source-initialization hypothesis in Corollary 3.2 (`main.tex:353-356`, `arXiv:2305.19015v1`)**:
   The printed statement of Corollary 3.2 assumes that every finite `d(v)` equals the energetic
   cost of some path from `s` to `v` and that `d(v) ≤ d(u) ⊕_B c(uv)` for every arc `uv ∈ A`,
   and concludes `d(v) = δ_B(s, v)` for all `v ∈ V`, omitting the initialization condition
   `d(s) = 0` (or `d(s) ≤ 0`). Without `d(s) ≤ 0`, the literal statement does not hold even on
   a loopless 3-vertex graph with non-negative arc costs and no negative cycles: in
   `Verification.lean`, `Papers.arxiv_2305_19015.corollary_verify_counterexample_without_source_zero`
   constructs a concrete 3-vertex graph (`0 → 1` cost `1`, `1 → 0` cost `0`, `0 → 2` cost `1`)
   with battery capacity `B = 3` and distance map `d = (1, 2, 2)` where every `d(v)` is
   realized by a walk from `0` and every arc satisfies `d(v) ≤ d(u) ⊕_3 c(uv)`, yet
   `d(v) ≠ δ_3(0, v)` for every vertex `v`. Adding `d(s) ≤ 0` repairs the statement cleanly
   (`Papers.arxiv_2305_19015.energeticCost_eq_of_relax_le`, which in fact needs no
   negative-cycle assumption), and suffices for Theorem 4.2 (`eDijkstra_correct`), where
   `d(s) = 0` holds throughout execution.

2. **Pseudocode variable typos in Figure 2 `e-Dijkstra` (`main.tex:327, 333, 339-340`, `arXiv:2305.19015v1`)**:
   In the right-hand pseudocode listing of Figure 2, line 327 writes
   `b(s) ← 0` in place of `d(s) ← 0`, line 333 writes `v ← H.delete-min()` in place of
   `u ← H.delete-min()`, and lines 339–340 write `H.insert(u, d(v)+p(v))` /
   `H.decrease-key(u, d(v)+p(v))` in place of `v`. The prose specification of `e-Dijkstra` in
   Section 4 (`main.tex:366-370`) and the proof of Lemma 4.1 (`main.tex:378-380`) give the
   intended variable bindings unambiguously; our formalization (`eDijkInit`, `eDijkRelaxArc`,
   `eDijkStep` in `Dijkstra.lean`) follows the Section 4 prose specification.

3. **Heap operation-count model and Bellman–Ford potential preprocessing (`main.tex:388-394, 397-403`, `arXiv:2305.19015v1`)**:
   Because heap keys `d(v) + p(v)` take values in `WithTop ℝ`, `eDijkstra` (`Dijkstra.lean`)
   maintains the active heap as an abstract `Finset V` while recording exact per-vertex and
   total `insert`, `delete-min`, `decrease-key`, and arc-scan counts (`EDijkState`), and prices
   those operation counts under parameterized Fibonacci-heap charges (`eDijkCost_le_fibBudget`,
   `eDijkstra_isBigO_linearithmic`). In `allPairsEnergeticPaths`, the valid potential is
   computed explicitly by running standard Bellman–Ford (`Cslib.Algorithms.Lean.BellmanFord.bellmanFord`)
   on the super-source graph `(potentialAdj G A vs, potentialVerts vs)` over a duplicate-free
   vertex list `vs` (`vs.Nodup`), and `allPairsCost` sums the actual preprocessing pass/vertex/arc
   operation count (`potentialPreprocOps G A vs`) with the `n` single-source `e-Dijkstra` costs.
