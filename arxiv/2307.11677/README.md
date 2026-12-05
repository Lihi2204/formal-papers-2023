# Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs

Lean 4 (`v4.36.0`) formalization of Bilò, Chechik, Choudhary, Cohen, Friedrich, and Schirneck,
*"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs"*
(`arXiv:2307.11677`, version `v1`), proved unconditionally with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs*
- **Author(s)**: Davide Bilò, Shiri Chechik, Keerti Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck
- **Copyright**: Copyright © 2023 Davide Bilò, Shiri Chechik, Keerti Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11677 (`arXiv:2307.11677`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the distance-oracle constructions, stretch analyses, probabilistic pivot
sampling, path reporting, and space/query-time trade-offs of Sections 3–5 of `arXiv:2307.11677`
in `namespace Papers.arxiv_2307_11677`:

- **Section 4 (Near-Exact Path-Reporting Distance Oracle):** `NearExactOracle` achieves stretch
  `(1 + ε, 2W)` (and the sharpened path-weight footnote bound `2 · max_{e ∈ P} w(e)`), path
  reconstruction returning an explicit `G.Walk s t` of exact weight equal to the distance estimate,
  explicit and asymptotic space `O((n² / K) log n)`, and query work `O(K ^ ⌈1 / ε⌉)` (Lemma 5,
  Lemma 6, Algorithm 1, Theorem 1, Corollary 2).
- **Section 5 (Hierarchy Distance Oracle & Subset Thorup–Zwick Oracle):** Unconditional proof of
  the `(B × B)`-subset Thorup–Zwick distance oracle (`SubsetThorupZwickOracle`, Theorem 7) with
  multiplicative stretch `2k - 1`, space `O_k(|B|^{1 + 1/k})`, and `≤ k` query steps, combined with
  a sharp repair of Algorithm 2 (`HierarchyOracle.queryDist`) achieving stretch `(2k - 1 + ε, 4kW)`,
  space `O_k((n / K)^{1 + 1/k} log^{1 + 1/k} n)`, and query work `O_k(K ^ (2 ⌈4k / ε⌉))` (repaired
  Lemma 8, Theorem 3, Corollary 4), together with a concrete 14-vertex counterexample refuting the
  literal `if-else` branch of Algorithm 2 (`literal_algorithm2_counterexample`).
- **Joint Non-Vacuity:** `nondegenerate_oracles_witness` exhibits a concrete 6-vertex connected
  graph with non-constant weights in `[1, 3]` simultaneously inhabiting `NearExactOracle`,
  `HierarchyOracle`, and `SubsetThorupZwickOracle` with verified stretch and path-reporting
  guarantees.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms or external black boxes.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2307_11677.lean` | Root export importing all submodules |
| `Papers/arxiv_2307_11677/Defs.lean` | Weighted distances (`graphEDist`), `HasStretch`, `HasSubsetMultStretch`, `K`-vicinities (`IsKClosest`), small-ball vertices (`IsSmallBallVertex`), directed auxiliary graph `H` (`AuxAdj`, `AuxWalk`), and layered emulated BFS (`bfsLayer`, `bfsEst`, `bfsWork`) |
| `Papers/arxiv_2307_11677/HopPathLemma.lean` | Greedy-jump engine, Lemma 5 (`lem:property-H`) parts (i)–(iii) in sharpened and global-`W` forms with exact `bfsEst` equality, and the Section 5 endpoint-prefix lemma (`exists_closest_not_small_endpoints`) |
| `Papers/arxiv_2307_11677/PivotSampling.lean` | Independent Bernoulli pivot sampling (`pivotSamplePMF`), miss-probability and Chernoff bounds, `pivotSampling_whp`, and deterministic existence (`exists_good_pivot_set`) |
| `Papers/arxiv_2307_11677/NearExactOracle.lean` | `NearExactOracle`, Algorithm 1 (`queryDist`, `queryWork`), Lemma 6, SPT/pivot path reconstruction (`exists_reported_walk`), Theorem 1 (`theorem_distance_oracle_explicit`, `theorem_distance_oracle`), and Corollary 2 (`corollary_distance_oracle`) |
| `Papers/arxiv_2307_11677/ThorupZwick.lean` | `SubsetThorupZwickOracle`, `tzQueryLoop`, exact `2k - 1` stretch (`hasSubsetMultStretch`), probabilistic-method bunch bound (`exists_hierarchy_bunch_sum_le`), and Theorem 7 (`theorem_lean_thorupZwick`) |
| `Papers/arxiv_2307_11677/HierarchyOracle.lean` | `HierarchyOracle`, literal vs. repaired Algorithm 2, counterexample (`literal_algorithm2_counterexample`), repaired Lemma 8 (`lemma_correctness_hierarchy`), Theorem 3 (`theorem_hierarchy_DO_explicit`, `theorem_hierarchy_DO`), Corollary 4 (`corollary_hierarchy_DO`), and `nondegenerate_oracles_witness` |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2307_11677` |
| :--- | :--- |
| Section 3 edge weights & `(α, β)`-stretch (`main.tex:419-456`) | `BoundedPosWeights`, `UnitBoundedWeights`, `graphEDist`, `HasStretch`, `HasSubsetMultStretch` |
| Section 4 vicinities `K[v]`, `V_r`, auxiliary graph `H`, BFS (`main.tex:466-519`) | `IsKClosest`, `exists_isKClosest`, `IsSmallBallVertex`, `isSmallBallVertex_iff_card_metricBall_le`, `AuxAdj`, `AuxWalk`, `bfsLayer`, `bfsEst`, `bfsWork`, `card_bfsLayer_le`, `bfsWork_le` |
| Section 4 pivot sampling (`main.tex:487-491, 623-629`) | `pivotSamplePMF`, `IsGoodPivotSet`, `pivotSampling_whp`, `exists_good_pivot_set`, `exists_pivot_in_metricBall_of_not_small` |
| Lemma 5 (`lem:property-H`, `main.tex:545-619`) | `lemma_property_H_part_i_sharp`, `lemma_property_H_part_i`, `lemma_property_H_part_ii_sharp`, `lemma_property_H_part_ii`, `lemma_property_H_part_iii_sharp`, `lemma_property_H_part_iii` |
| Algorithm 1 (`alg:query_DO`, `main.tex:504-511`) | `NearExactOracle.queryEstimate1`, `NearExactOracle.queryEstimate2`, `NearExactOracle.queryDist`, `NearExactOracle.queryWork`, `NearExactOracle.queryWork_le` |
| Lemma 6 (`lem:correctness-weighted`, `main.tex:634-660`) | `lemma_correctness_weighted_sharp`, `lemma_correctness_weighted` |
| Path reporting (`main.tex:662-693`) | `mem_isKClosest_of_mem_shortest_walk`, `NearExactOracle.exists_reported_walk` |
| Theorem 1 (`thm:distance_oracle`, `main.tex:194-203`) | `theorem_distance_oracle_explicit`, `theorem_distance_oracle` |
| Corollary 2 (`cor:distance_oracle`, `main.tex:215-220`) | `corollary_distance_oracle` |
| Theorem 7 (`thm:lean_ThorupZwick`, `main.tex:709-716`) | `SubsetThorupZwickOracle`, `SubsetThorupZwickOracle.hasSubsetMultStretch`, `exists_hierarchy_bunch_sum_le`, `theorem_lean_thorupZwick` |
| Algorithm 2 (`alg:query_hierarchy`, `main.tex:728-741`) | `HierarchyOracle.literalQueryDist` (literal, refuted by `literal_algorithm2_counterexample`); `HierarchyOracle.queryDist`, `HierarchyOracle.queryWork`, `HierarchyOracle.queryWork_le` (repaired) |
| Lemma 8 (`lem:correctness-hierarchy`, `main.tex:769-800`) | `exists_closest_not_small_endpoints`, `lemma_correctness_hierarchy` (repaired) |
| Theorem 3 (`thm:hierarchy_DO`, `main.tex:222-229`) | `theorem_hierarchy_DO_explicit`, `theorem_hierarchy_DO` |
| Corollary 4 (`cor:2k-1+eps-oracle`, `main.tex:236-241`) | `corollary_hierarchy_DO` |

## Upstream Dependencies Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Connected`, `WithTop`, `Finset`,
  `PMF`, real logarithms and powers.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`:
    `SimpleGraph.walkLength`, `SimpleGraph.vertexDist`, triangle inequality, symmetry, and
    shortest-path existence (`SimpleGraph.exists_isPath_walkLength_eq_vertexDist`).
  - `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`, `pi_apply`),
    `CslibFrontier.Probability.Chernoff` (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`),
    `CslibFrontier.Probability.PMF.Event`, and `CslibFrontier.Probability.PMF.ToReal`.

## Formalization Notes

1. **Algorithm 2 (`alg:query_hierarchy`, `main.tex:728-741`) and Lemma 8
   (`lem:correctness-hierarchy`, `main.tex:769-800`) in `arXiv:2307.11677`:**
   Two discrepancies arise in the literal presentation of Section 5:
   - *Early return on `t ∈ A_{4k/ε}(s)` (`main.tex:733-734, 751-756, 776-788`):* Literal Algorithm 2
     returns `d_{4k/ε}(s, t)` whenever `t ∈ A_{4k/ε}(s)` and evaluates the pivot-bridged minimum
     only in the `else` branch. However, when a shortest `s`-`t`-path `P` contains a vertex outside
     `V_{(δ/2)d + W}`, `t` can still belong to `A_{4k/ε}(s)` via a detour in `H` whose weight
     exceeds `(2k - 1 + ε) d(s, t) + 4kW`.
     The public theorem `Papers.arxiv_2307_11677.literal_algorithm2_counterexample` proves this
     on a concrete 14-vertex unweighted connected graph (`W = 1`, `K = 4`, `k = 1`, `ε = 1/10`,
     `⌈4k/ε⌉ = 40`, `B = V`), satisfying `UnitBoundedWeights`, `G.Connected`, `IsKClosest`,
     `IsGoodPivotSet`, and `HierarchyOracle`, where `d(s, t) = 2` while `O.literalQueryDist 40 s t`
     equals `8 > 6.2 = (2k - 1 + ε) d(s, t) + 4kW`.
   - *Unstored vertex-to-pivot distances (`main.tex:723-725, 734, 755`):* Section 5 stores only
     `K[v]`, `(p(v), d(v, p(v)))`, and the inner `(B × B)`-oracle (omitting the `O(n |B|)` table of
     Section 4), yet the `else` branch evaluates `d(s, p(u))` and `d(p(v), t)`.
   - *Sharp repair:* `HierarchyOracle.queryDist` takes the minimum of both branches (`queryEstimate1`
     and `queryEstimate2`) and replaces `d(s, p(u))` and `d(p(v), t)` with
     `d_{4k/ε}(s, u) + d(u, p(u))` and `d(p(v), v) + d_{4k/ε}(t, v)`, which are computed solely
     from the stored tables in `O_k(K^{2⌈4k/ε⌉})` work (`HierarchyOracle.queryWork_le`). Because
     `exists_closest_not_small_endpoints` establishes exact bounded-hop distances
     `d_{2/δ}(s, v_s) = d(s, v_s)` and `d_{2/δ}(t, v_t) = d(t, v_t)`, repaired Lemma 8
     (`lemma_correctness_hierarchy`), Theorem 3 (`theorem_hierarchy_DO_explicit`,
     `theorem_hierarchy_DO`), and Corollary 4 (`corollary_hierarchy_DO`) hold with the exact
     stated stretch, space, and query-time bounds.

2. **Auxiliary graph orientation and Lemma 5(ii) (`main.tex:472, 514-517, 605-609`):**
   To execute layered BFS from `s` and `t` in `O(K^h)` time using only the stored `K[v]` lists,
   `H` is formalized as the directed graph `AuxAdj` with edges `u → v` for `v ∈ K[u] \ {u}`. In
   the proof of Lemma 5(ii) (`main.tex:605-609`), hopping directly from `y_{ℓ-1}` to `x_k` could
   move backwards along the shortest path `P` if `d(s, y_{ℓ-1}) < d(s, x_k)`. In
   `lemma_property_H_part_ii_sharp`, we instead hop from the largest index `j < ℓ` with
   `d(t, y_j) ≤ d(t, x_k)`, yielding exact equality `d_{⌈1/ε⌉}(s, v) = d(s, v)` and
   `d_{⌈1/ε⌉}(t, v) = d(t, v)` simultaneously.

3. **Theorem 7 (`thm:lean_ThorupZwick`, `main.tex:709-716`) and cost model:**
   `theorem_lean_thorupZwick` proves Theorem 7 unconditionally under standard Lean axioms via the
   Thorup–Zwick (2005) subset hierarchy on `(B, d_G)`, giving exact multiplicative stretch
   `2k - 1`, word space `≤ (4k + 1) |B|^{1 + 1/k}`, and `≤ k` query steps. The source cites
   Chechik (2014, 2015) to eliminate the `k` factor from space/query constants and achieve
   `O(n² + m√n)` RAM preprocessing time; for every fixed positive integer `k`, the unconditional
   Thorup–Zwick oracle yields the full asymptotic space and query-time bounds of Theorem 3 and
   Corollary 4. Space and query time are modeled via value-coupled machine-word counts (`wordSpace`)
   and exact query-operation counts (`queryWork`, `querySteps`); preprocessing-time statements
   ("APSP time" / `O(n² + m√n)`) are computational-model runtime statements outside the static
   data-structure and query-work formalization.
