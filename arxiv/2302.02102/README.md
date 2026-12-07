# Formalization of `arXiv:2302.02102`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled-source statement discrepancies identified while formalizing
Xiaotong Guo, Baichuan Mo, and Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using
Hierarchical TSP with Customized Cost Matrix* (`arXiv:2302.02102`, source dated `2023-02-04` in
`SOURCE_LICENSE.txt`), together with formal Lean 4 counterexamples
and amended formulations.

### 1. Unconstrained Subtour-Elimination Cutsets in Intra-Zone Path-TSP

- **Source location**: `main.tex`, Section 3.2, Equations (3f)–(3g) (`lines 193–208`, specifically `lines 203–204`).
- **Note**: The intra-zone Path-TSP formulation defines degree constraints (3b)–(3e) for a
  directed path from start stop $v_o$ to end stop $v_d$:
  $$\sum_{j \in V} x_{v_o j} = \sum_{i \in V} x_{i v_d} = 1, \qquad
    \sum_{j \in V} x_{v_d j} = \sum_{i \in V} x_{i v_o} = 0.$$
  However, Equations (3f)–(3g) copy the closed Tour-TSP subtour-elimination cutsets verbatim:
  $$\sum_{i \in S}\sum_{j \notin S} x_{ij} \geq 1, \quad
    \sum_{i \notin S}\sum_{j \in S} x_{ij} \geq 1 \qquad
    \forall S \subset V,\; S \neq \emptyset, V.$$
  When $|V| \geq 2$, taking $S = \{v_d\}$ violates Eq. (3f) since $\sum_{j \neq v_d} x_{v_d j} = 0$,
  and taking $S = \{v_o\}$ violates Eq. (3g) since $\sum_{i \neq v_o} x_{i v_o} = 0$. When
  $|V| = 1$ (forcing $v_o = v_d$), Eqs. (3d) and (3e) directly conflict ($1 = 0$). Consequently, the
  literal Eq. (3) feasible set is empty for every finite vertex set $V$ and every choice of $v_o, v_d$.
- **Verified Lean disproof (`Papers/arxiv_2302_02102/IntraZonePath.lean`)**:
  - `Papers.arxiv_2302_02102.not_exists_literal_eq3_feasible`: proves for every finite type `V`, every
    `v₀ v_d : V`, and every linearly ordered commutative ring `R`, no matrix `x : Matrix V V R`
    satisfies `IsLiteralEq3PathTSPFeasible v₀ v_d x`.
  - `Papers.arxiv_2302_02102.literal_eq3_fin3_counterexample`: exhibits the concrete 3-stop Hamiltonian
    path `[0, 1, 2]` (`pathToMatrix`) on `Fin 3`, proving that it is Path-ILP feasible from `0` to
    `2` and achieves optimal cost `2` under `fin3PathCostMatrix`, while having zero outgoing flow
    from `S = {2}` and zero incoming flow to `S = {0}` and thus failing
    `IsLiteralEq3PathTSPFeasible 0 2`.
- **Formalized statement**: Restrict outgoing cutsets (3f) to proper nonempty subsets $S$ with
  $v_d \notin S$ and incoming cutsets (3g) to nonempty subsets $S$ with $v_o \notin S$
  (`Optimization.TravelingSalesman.IsPathILPFeasible` and `Papers.arxiv_2302_02102.IsIntraZonePathFeasible`),
  and handle singleton zones (`|s_i| = 1`) directly as single-stop paths `[v]`. Under `v₀ ≠ v_d`,
  repaired feasibility bijects with spanning directed `(v₀, v_d)`-paths and always attains an optimal
  intra-zone path (`Papers.arxiv_2302_02102.exists_optimal_intraZonePath`).

### 2. Unfiltered Cartesian Product $M \times N$ and $k^2$ Subproblems in Algorithm 1

- **Source location**: `main.tex`, Section 3.2, Algorithm 1 (`CompletePathGeneration`, lines 6–8 at
  `lines 222–224`, with finalized parameter `k = 3` at `line 211`).
- **Note**: Lines 6–8 of Algorithm 1 select $k$ nearest entry stops $M \subseteq s_i$ and
  $k$ nearest exit stops $N \subseteq s_i$, and solve $k^2$ Path-TSP instances across all endpoint
  pairs $(v_o, v_d) \in M \times N$. Two edge cases make unconstrained iteration over $M \times N$
  impossible or infeasible:
  1. **Singleton zones ($|s_i| = 1$)**: If $s_i = \{v\}$, then $M = N = \{v\}$, so $|M \times N| = 1$
     rather than $k^2$ (for $k \geq 2$), and the only candidate pair $(v, v)$ has $v_o = v_d$, which
     has no Path-TSP solution.
  2. **Pigeonhole and geometry overlap ($|s_i| \geq 2$ with $M \cap N \neq \emptyset$)**: Whenever
     $|s_i| < 2 \min(k, |s_i|)$—in particular, for the paper's finalized value $k = 3$, on every
     zone containing $2 \leq |s_i| \leq 5$ stops—the pigeonhole principle guarantees
     $M \cap N \neq \emptyset$. Even when $|s_i| \geq 2k$, a stop close to both neighboring zones
     can belong to $M \cap N$. Every shared stop $v \in M \cap N$ creates a diagonal pair
     $(v, v) \in M \times N$ for which Path-TSP is infeasible (`not_isPathILPFeasible_of_eq`).
- **Verified Lean disproof (`Papers/arxiv_2302_02102/IntraZonePath.lean`)**:
  - `Papers.arxiv_2302_02102.alg1_singleton_failure`: proves that whenever `I.zoneStopSet z = {v}` and
    `1 ≤ k`, both candidate sets equal `{v}`, `(M ×ˢ N).card = 1`, and every pair in `M ×ˢ N` fails
    `IsIntraZonePathFeasible`.
  - `Papers.arxiv_2302_02102.alg1_pigeonhole_overlap`: proves that whenever
    `(I.zoneStopSet z).card < 2 * min k (I.zoneStopSet z).card`, the intersection `M ∩ N` is
    nonempty and produces a diagonal pair `(v, v) ∈ M ×ˢ N` failing `IsIntraZonePathFeasible`.
  - `Papers.arxiv_2302_02102.sampleDeliveryInstance_alg1_overlap_witness`: verifies this explicitly on
    every zone of the non-degenerate 3-zone, 6-stop instance `sampleDeliveryInstance` with
    `k = paperDefaultK = 3`: each 2-stop zone has `M = N`, `(M ∩ N).Nonempty`, diagonal
    infeasibility in `M ×ˢ N`, and `2` feasible distinct off-diagonal pairs.
- **Formalized statement**: Filter candidate pairs to `Papers.arxiv_2302_02102.distinctEndpointPairs M N`
  ($v_o \neq v_d$), optimizing over all distinct endpoint pairs whenever
  `distinctEndpointPairs M N` is nonempty (`alg1ZoneStopSequence_optimal_of_nonempty`, covering
  every $|s_i| \geq 2$, $k \geq 2$ via `alg1_distinctEndpointPairs_nonempty` as well as $k = 1$ with
  $M \neq N$, witnessed by `sampleDeliveryInstance_alg1_k1_distinct_witness`), and returning
  `(I.zoneStopSet z).toList` (`[v]` for singleton zones, `alg1ZoneStopSequence_singleton`) when
  `distinctEndpointPairs M N` is empty.

### 3. Routine Modeling & Domain-Guard Choices

Where Section 3 of `main.tex` leaves operational details implicit, the formalization makes explicit
choices:
- **Depot-to-zone Euclidean distance (Section 3.2, `line 182`)**: Heuristic 1 checks the `h` closest
  zones by Euclidean distance from the depot (`stopCoord 0`) to each zone's centroid `zoneCentroid z`
  (`zoneCentroidDistFromDepot`).
- **Multi-package stop volumes (Section 3.3, `line 256`)**: `DeliveryInstance.packageDims` records
  a `List (ℝ × ℝ × ℝ)` of `(depth, width, height)` triples per stop and `DeliveryInstance.stopVolume`
  sums `depth × width × height` across all packages at the stop (`multiPackage_volume_reversal_witness`).
- **Algorithm 1 boundary wrap-around (Section 3.2, `line 220`)**: `nextLocation` wraps the final
  zone `s_n` back to depot `0` (`INIT`) along the anchored zone tour `(0, s_1, ..., s_n)`.
- **Tie-breaking, rounding, and division guards**: `nearestLabeledStop` and `kSmallestFinset`
  break ties deterministically; `prefixCount` rounds `p%` of stops via ceiling `min n ⌈n * p / 100⌉`;
  and Eqs. (4)–(5) include explicit denominator positivity guards `0 < pPlus` and `0 < vPlus`
  (`shouldReverseByServiceTime_iff_mul`, `shouldReverseByVolume_iff_mul`) to guard Lean totalized
  division.

## Source & Attribution

- **Title**: *Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical TSP with Customized Cost Matrix*
- **Authors**: Xiaotong Guo, Baichuan Mo, Qingyi Wang
- **Copyright**: Copyright © 2023 Xiaotong Guo, Baichuan Mo, Qingyi Wang (retained under CC BY 4.0; no separate verbatim copyright notice is printed in the LaTeX source)
- **Source**: [https://arxiv.org/abs/2302.02102](https://arxiv.org/abs/2302.02102) (`arXiv:2302.02102v1`, source dated `2023-02-04` in `SOURCE_LICENSE.txt`; no DOI or external journal reference is supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2302_02102/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, integer linear programming formulations, heuristics, algorithms, and route-processing properties from the source preprint into Lean 4, including repaired constraints for the two source discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All formal mathematical definitions, optimization problems, cost-matrix heuristics, algorithmic pipelines, and structural theorems in Section 3 (Data, Tour-TSP, customized zone cost heuristics 1–3, Path-TSP, Algorithm 1, and Section 3.3 post-processing) of `main.tex` are formalized faithfully on canonical `EuclideanSpace ℝ (Fin 2)`, `Matrix`, `Finset`, `List`, and `Digraph` carriers.
- **Repairs for Source Discrepancies**: Literal Eqs. (3f)–(3g) and the unfiltered `M × N` loop of Algorithm 1 in Section 3.2 admit no feasible solutions in general; both are formally disproved and repaired cleanly (see `## Formalization Notes`).
- **Empirical & Implementation Prose**: Sections 1, 2, 3.1 (`lines 130–136`), and 4 present empirical Amazon Challenge dataset frequencies, Cython/Julia/JuMP/GLPK engineering notes, and experimental benchmarks containing no formal definitions or theorem/lemma statements; the `%`-commented draft lines `270–274` of `main.tex` are absent from the compiled manuscript.

## Section-to-Module Mapping

| Paper section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| General Tour-TSP & Path-TSP cutset/cycle/path foundations | `PaperLib.Optimization.Combinatorial.TravelingSalesman.Tour`, `PaperLib.Optimization.Combinatorial.TravelingSalesman.Path` | `tourCost`, `IsTourILPFeasible`, `isTourILPFeasible_iff_exists_directedCycle_head`, `exists_optimal_anchored_directedCycle`, `IsPathILPFeasible`, `isPathILPFeasible_iff_exists_directedPathFromTo`, `exists_optimal_directedPathFromTo` |
| Section 3.1 (`lines 105–137`), Zone IDs, Eq. (1), Figure 1, missing ID imputation | `Papers.arxiv_2302_02102.Zones` | `MajorZone`, `HasMajorDiffOne`, `InnerZone`, `innerZoneDist`, `HasInnerDiffOne`, `ZoneId`, `IsSameMajorZone`, `IsInnerAdjacent`, `IsMajorAdjacent`, `SatisfiesAdjacentRule`, `firstAppearanceZones`, `nearestLabeledStop`, `fillMissingZoneId`, `DeliveryInstance`, `zoneStopSet`, `zoneCentroid`, `sampleDeliveryInstance` |
| Section 3.2 Tour-TSP (`lines 146–190`) & Heuristics 1–3 (`(h, α, β, γ) = (9, 1.04, 3.8, 2.5)`) | `Papers.arxiv_2302_02102.ZoneTSP` | `IsAmongKClosestBy`, `IsKSmallestSubset`, `kSmallestFinset`, `DeliveryInstance.avgPairTravelTime`, `DeliveryInstance.zoneAvgTravelTime`, `ZoneHeuristicParams`, `paperDefaultZoneParams`, `DeliveryInstance.InDepotTopH`, `DeliveryInstance.modifiedZoneTravelTime`, `IsZoneTourFeasible`, `IsValidZoneSequence`, `exists_optimal_zoneSeq`, `optimalZoneSequence`, heuristic witnesses |
| Section 3.2 Intra-Zone Path-TSP (`lines 190–210`) & Algorithm 1 (`lines 211–234`, `k = 3`) | `Papers.arxiv_2302_02102.IntraZonePath` | `IsLiteralEq3PathTSPFeasible`, `not_exists_literal_eq3_feasible`, `literal_eq3_fin3_counterexample`, `IsIntraZonePathFeasible`, `optimalIntraZonePath`, `paperDefaultK`, `entryCandidateSet`, `exitCandidateSet`, `distinctEndpointPairs`, `alg1_singleton_failure`, `alg1_pigeonhole_overlap`, `alg1_distinctEndpointPairs_nonempty`, `alg1ZoneStopSequence`, `alg1ZoneStopSequence_optimal_of_nonempty`, `completeStopSequence`, `firstAppearanceZones_completeStopSequence_eq`, `hierarchicalRouteStops` |
| Section 3.3 Post-Processing (`lines 240–264`), Eqs. (4)–(5) (`p = 15, θ = 1.22, η = 3`), Validity & Fallback, Full Pipeline | `Papers.arxiv_2302_02102.PostProcess` | `PostProcessParams`, `paperDefaultPostParams`, `DeliveryInstance.stopVolume`, `customerStops`, `reverseCustomerStops`, `naive_reverse_fails_validity`, `prefixCount`, `ShouldReverseByServiceTime`, `ShouldReverseByVolume`, `postProcessReversal`, `IsValidRouteSequence`, `zoneIdCmp`, `zoneIdLe`, `zoneSortedFallbackSequence`, `zoneSortedFallbackSequence_contiguous`, `applyPostProcessing`, `hierarchicalTSPPipeline`, `hierarchicalTSPPipeline_spec` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2302_02102.PostProcess'
```
