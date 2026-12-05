# The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs (`arXiv:2307.14663`)

Lean 4 formalization of Haim Kaplan, Matthew J. Katz, Rachel Saban, and Micha Sharir,
*"The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs"* (`arXiv:2307.14663`),
covering all 14 numbered theorems, lemmas, and claims in `main.tex`
together with the Section 5 approximation-grid bounds and intended-domain non-vacuity witnesses.
Every theorem is proved under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs*
- **Author(s)**: Haim Kaplan, Matthew J. Katz, Rachel Saban, Micha Sharir
- **Copyright**: Copyright © 2023 Haim Kaplan, Matthew J. Katz, Rachel Saban, Micha Sharir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14663 (`arXiv:2307.14663`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2307_14663` and are exported via
`Papers/arxiv_2307_14663.lean`:

- **`Papers/arxiv_2307_14663/Defs.lean`** — Planar points (`Point2D = EuclideanSpace ℝ (Fin 2)`),
  disks (`Disk`), proximity/intersection/unit-disk graphs (`SimpleGraph (Fin n)`), edge weight
  functions, `optDist`, minimum-hop shortest paths (`exists_minHop_shortest_walk`), finite
  minimizers (`minByFinset`), and `O*` / subpolynomial asymptotics (`IsSubpoly`, `IsOStar`).
- **`Papers/arxiv_2307_14663/UnweightedDisk.lean`** — Dynamic additively-weighted nearest-neighbor
  state-transition specification (`dynAWNNSpec`), unweighted disk BFS (`unweightedDiskBFS`), and
  **Theorem 1** (`dec_gen2`, `O(n log^4 n)`).
- **`Papers/arxiv_2307_14663/ParametricSearch.lean`** — Critical value sets for proximity,
  additive scaling, multiplicative scaling, and unit disks; 3D conical shells; parametric
  comparison trees (`ParamProg`); and Chan–Zheng bifurcation (`runBifurcation`).
- **`Papers/arxiv_2307_14663/RspOptimization.lean`** — Las Vegas `PMF` interval shrinker
  (`IntervalShrinker`), combined algorithm (`rspCombined`), master `O*(n^{5/4})` and `O*(n^{6/5})`
  balancing theorems, parametric BFS compilers, and **Theorem 2** (`gen_unweighted2`).
- **`Papers/arxiv_2307_14663/WeightedInterDisk.lean`** — **Lemma 1** (`lem6`), dynamic BCP
  specification (`dynBCPSpec`), inter-disk weighted Dijkstra (`dijkstraInterDisk`), **Theorem 3**
  (`weight1`, `O(n log^4 n)` under `IsPairwiseDisjoint`), and overlapping-disk counterexample
  `interDisk_counterexample_nonDisjoint`.
- **`Papers/arxiv_2307_14663/WeightedInterCenter.lean`** — Balanced binary search trees `T_U` and
  `T_R` (`DiskTree`, `queryUTree`, `queryRTree`), **Lemma 2** (`lem_Utree`), **Lemma 3**
  (`lem_Rtree`), constrained BCP specification (`constrainedBCPSpec`), inter-center weighted
  Dijkstra (`dijkstraInterCenter`), and **Theorem 4** (`weight2`, `O(n log^6 n)`).
- **`Papers/arxiv_2307_14663/WeightedRSP.lean`** — Parametric weighted Dijkstra compilers and
  **Theorem 5** (`gen_uweighted2`, `O*(n^{5/4})` for arbitrary disks and `O*(n^{6/5})` for unit
  disks).
- **`Papers/arxiv_2307_14663/UnitDiskBFS.lean`** — Grid geometry (`GridCell`, `gridNeighbors`,
  `gridNeighborsStrict`), static planar Voronoi specification (`staticVorSpec`), two-consecutive-
  levels BFS (`unitDiskGridBFS`), **Theorem 6** (`dec_udg_unweighted`, `O(n log n)`), and
  Section 5 optimization-grid invariance (`optThreshold_bounds_unweighted`,
  `optThreshold_bounds_weighted`, `approx_grid_preserves_properties`).
- **`Papers/arxiv_2307_14663/UnitDiskDijkstraTree.lean`** — **Lemma 4** (`lem_near`,
  `lem_near_ennreal`), exact `UPDATE(B, C)` (`updateDist`), Step (2) Voronoi relaxation
  (`step2VorUpdate_eq_updateDist`), and Step (3) balanced binary tree `Q` (`QTree`, `queryQTree`,
  `buildBalancedQ`).
- **`Papers/arxiv_2307_14663/UnitDiskDijkstra.lean`** — Simultaneous loop invariant
  (`UnitDiskDijkInv`), unconditional proofs of **Claims 1–3** (`claim1`, `claim2`, `claim3`),
  cell-by-cell weighted unit-disk Dijkstra (`unitDiskGridDijkstra`), and **Theorem 7** (`dec`,
  `O(n log^2 n)`).
- **`Papers/arxiv_2307_14663/Witnesses.lean`** — Concrete 4-point and 4-disk non-collinear
  Euclidean joint non-vacuity witnesses for Theorems 1–7, Lemmas 1–4, Claims 1–3, and Section 5
  grid bounds.

## Coverage of Source Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2307_14663.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`thm:dec-gen2`, lines 327–330) | `dec_gen2` (`UnweightedDisk.lean`) | `O(n log^4 n)` `CostHoare` BFS via `dynAWNNSpec` |
| Theorem 2 (`thm:gen-unweighted2`, lines 567–571) | `gen_unweighted2` (`RspOptimization.lean`) | `O*(n^{5/4})` (3 disk variants) and `O*(n^{6/5})` (unit disks) |
| Lemma 1 (`lem6`, lines 641–643) | `lem6`, `lem6_unitDisk` (`WeightedInterDisk.lean`) | Exact BCP threshold cutoff lemma |
| Theorem 3 (`thm:weight1`, lines 697–700) | `weight1` (`WeightedInterDisk.lean`) | `O(n log^4 n)` inter-disk SPT under `IsPairwiseDisjoint` (see Formalization Notes) |
| Lemma 2 (`lem:Utree`, lines 760–762) | `lem_Utree`, `queryUTree_spec` (`WeightedInterCenter.lean`) | Canonical suffix dominance for `T_U` |
| Lemma 3 (`lem:Rtree`, lines 807–809) | `lem_Rtree`, `queryRTree_spec` (`WeightedInterCenter.lean`) | Canonical suffix dominance for `T_R` |
| Theorem 4 (`thm:weight2`, lines 846–849) | `weight2` (`WeightedInterCenter.lean`) | `O(n log^6 n)` inter-center SPT for arbitrary disks |
| Theorem 5 (`thm:gen-uweighted2`, lines 871–875) | `gen_uweighted2` (`WeightedRSP.lean`) | `O*(n^{5/4})` arbitrary disks / `O*(n^{6/5})` unit disks |
| Theorem 6 (`dec_udg_unweighted`, lines 962–965) | `dec_udg_unweighted` (`UnitDiskBFS.lean`) | `O(n log n)` grid-based unweighted UDG BFS |
| Claim 1 (`claim1`, lines 1050–1052) | `claim1` (`UnitDiskDijkstra.lean`) | Exact labels on `R` |
| Claim 2 (`claim2`, lines 1056–1059) | `claim2` (`UnitDiskDijkstra.lean`) | Minimum-label vertex `v ∈ U` exact; closer vertices in `R` |
| Claim 3 (`claim3`, lines 1063–1066) | `claim3` (`UnitDiskDijkstra.lean`) | Predecessors of `τ_v` exact (unconditional via min-hop paths) |
| Lemma 4 (`lem:near`, lines 1146–1150) | `lem_near`, `lem_near_ennreal` (`UnitDiskDijkstraTree.lean`) | Distance-`≤ r` preservation for additively-weighted Voronoi NN |
| Theorem 7 (`thm:dec`, lines 1215–1218) | `dec` (`UnitDiskDijkstra.lean`) | `O(n log^2 n)` cell-by-cell weighted UDG Dijkstra |
| Section 5 optimization grid (lines 1221–1246) | `optThreshold_bounds_unweighted`, `optThreshold_bounds_weighted`, `approx_grid_preserves_properties` (`UnitDiskBFS.lean`) | Fixed-size `(1 + ε)`-approximate grid invariance |

## Formalization Notes

1. **Pairwise disjointness for inter-disk Dijkstra (`main.tex:594, 598, 633, 658, 697–700`, `arXiv:2307.14663`)**:
   Section 4.1(a) defines edge weights for intersecting disks as `0` (`max(0, ‖c_D - c_{D'}‖ - ρ_D - ρ_{D'})`) while defining the bichromatic closest-pair cost in Eq. (2) (`main.tex:633`) with the signed quantity `dist(D, D') = ‖c_D - c_{D'}‖ - ρ_D - ρ_{D'}` and updating `δ(D_j) := δ(D_i) + dist(D_i, D_j)` (`main.tex:658`). When two disks overlap strictly (`dist(D_i, D_j) < 0`), Eq. (2) adds a negative edge weight and underestimates the true nonnegative shortest-path distance.
   - **Witness**: `Papers.arxiv_2307_14663.interDisk_counterexample_nonDisjoint` (`WeightedInterDisk.lean`) constructs three concrete disks `D₀ = ((0, 0), 0)`, `D₁ = ((1, 0), 1/2)`, `D₂ = ((2, 0), 3/4)` at threshold `r = 1` where `optDist 0 2 = 1/2` while the signed Eq. (2) recurrence assigns `δ(2) = 1/4 ≠ 1/2`.
   - **Repair**: Adding `IsPairwiseDisjoint D` (`∀ i ≠ j, 0 ≤ Disk.diskDist (D i) (D j)`) aligns signed and clamped inter-disk distances on every pair of distinct disks; Theorem 3 (`weight1`) is proved in full under `IsPairwiseDisjoint D`, while Theorem 4 (`weight2`, inter-center weights) holds for arbitrary possibly overlapping disks.
2. **Notation typo in Lemma 3 proof (`main.tex:816`, `arXiv:2307.14663`)**:
   In the proof of Lemma 3 (`lem:Rtree`), `main.tex:816` writes `U_{w_0}^+` where the subset of leaves of `T_R` at or to the right of `w_0` is `R_{w_0}^+` (as stated on line 803). Our formalization `lem_Rtree` and `queryRTree_spec` uses `R_{w_0}^+`.
3. **Lower-bound typo in Section 5 weighted grid paragraph (`main.tex:1233–1234`, `arXiv:2307.14663`)**:
   Lines 1228–1230 correctly note `‖t - s‖ / n ≤ r* ≤ ‖t - s‖` in the weighted case (proved as `optThreshold_bounds_weighted`), whereas lines 1233–1234 write `r₁ = (1/k)‖t - s‖` and `μ = O((1/ε) log k)` from the unweighted case (the weighted case uses `1/n` and `O((1/ε) log n)`). Both `optThreshold_bounds_unweighted` (`1/k`) and `optThreshold_bounds_weighted` (`1/n`) are formalized with the exact denominator.
4. **General position in Claim 3 (`main.tex:1115`, `arXiv:2307.14663`)**:
   The source proof of Claim 3 invokes general position to obtain strict triangle inequality `‖y'' - y‖ < ‖y'' - y'‖ + ‖y' - y‖`. Selecting a minimum-hop shortest path (`exists_minHop_shortest_walk`) establishes `r < ‖y'' - y'‖ + ‖y' - y‖` directly even for collinear points, so `claim3` and Theorem 7 (`dec`) hold unconditionally without any general-position assumption.
