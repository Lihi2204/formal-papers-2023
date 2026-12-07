# An Evaluation of GPU Filters for Accelerating the 2D Convex Hull (`arXiv:2303.10581`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the geometric correctness, parallel scan compaction,
bounded-fan-in circuit complexity, and geometric study-case results from Roberto Carrasco, Héctor
Ferrada, Cristóbal A. Navarro, and Nancy Hitschfeld, *"An Evaluation of GPU Filters for
Accelerating the 2D Convex Hull"* (`arXiv:2303.10581`, 2023). All theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Evaluation of GPU Filters for Accelerating the 2D Convex Hull*
- **Author(s)**: Roberto Carrasco, Héctor Ferrada, Cristóbal A. Navarro, Nancy Hitschfeld
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.10581 (`arXiv:2303.10581v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical and algorithmic claims in Sections 3, 4, and 5 of
`main.tex`:

1. **Eight-vertex Manhattan octagon geometry (Section 3.1–3.3, `main.tex:240–270`)**:
   equivalence between minimizing Manhattan (`ℓ₁`) distance to the four bounding-box corners and
   maximizing the four diagonal linear functionals `±x ± y`; unconditional counterclockwise
   convexity of `(right, c₁, top, c₂, left, c₃, down, c₄)` under arbitrary tie-breaking; exact
   half-plane characterization of the closed octagon (covering both non-degenerate and collinear
   point sets); strict-interior exclusion from `frontier (convexHull ℝ S)` and
   `(convexHull ℝ S).extremePoints ℝ`; and exact preservation of `convexHull ℝ S` and
   `(convexHull ℝ S).extremePoints ℝ` under both closed-octagon and strict-interior filtering.
2. **Algorithm 1, parallel scan compaction, and equivalence of all four GPU variants
   (Sections 3.2, 4, Algorithm 1, `main.tex:261–358`)**: conflict-free bijectivity of exclusive
   prefix-sum scatter (`TauCeti.prefixSum`), the exact two-level tensor-core scan identity
   `segment[pos] + global[pos / segSize] = exclusiveScan[pos]` (`main.tex:325`), exact output
   equivalence of all four variants (`proposed-filter`, `thrust-scan`, `thrust-copy`,
   `cub-flagged`), and end-to-end Algorithm 1 convex-hull preservation with `n' ≤ n`.
3. **Parallel circuit depth and work complexity (Sections 3.1, 3.4, 4.1.1,
   `main.tex:242, 265, 271–273, 306`)**: explicit bounded-fan-in `Cslib.Circuits.Circuit`
   realizations establishing `depth ≤ 2 * ⌈log₂ n⌉ + 1` and `size = 8 * (n - 1) + 4` for Stage 1
   (`findingPolygonCircuit`), `depth ≤ 6` (`O(1)`) and `size = 32 * n` for Stage 2a
   (`buildingFilterCircuit`), `depth ≤ 2 * ⌊log₂ n⌋ + 1` and `size ≤ 2 * n` (`n ≥ 1`) for Stage 2b
   (`blellochScanCircuit`), and the combined `O(log n)` depth / `O(n)` work theorem.
4. **Geometric study cases and non-degenerate witnesses (Section 5, `main.tex:360–375`)**:
   worst-case theorem proving every point on `Metric.sphere c r` is an extreme point of
   `convexHull ℝ S` and zero points are filtered (`selectedCount = n`); displaced-circumference
   annulus and inscribed regular-octagon inradius filtering guarantee (`dist q c < R * √(2 + √2) /
   2`); and explicit 10-point planar and 9-point Pythagorean-circle non-vacuity witnesses.

Section 6 (`Experiments and Results`, `main.tex:429–528`) reports empirical CUDA/Thrust/CUB/CGAL
execution timings and speedup plots on an Nvidia A100 GPU rather than mathematical theorems, and is
not formalized. Note also that line 2 of Algorithm 1 (`main.tex:288`) contains a minor pseudocode
omission of `down` in the argument list of `buildingFilter`; the formalization uses the full
eight-vertex polygon specified in Section 3.1 and line 1 of Algorithm 1 (`main.tex:242, 287`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2303_10581.Defs` | 2D Euclidean helpers, `manhattanDist`, `cross2D`, `IsManhattanOctagon`, `findingPolygon`, `buildingFilter`, `exclusiveScan`, `segmentedScan`, four compaction variants |
| `Papers.arxiv_2303_10581.OctagonGeometry` | Corner Manhattan linearity, counterclockwise convexity, exact half-plane characterization, interior exclusion, convex-hull preservation |
| `Papers.arxiv_2303_10581.ScanCompaction` | Exclusive-scan bijectivity, segmented + global scan identity, equivalence of all four GPU variants, end-to-end Algorithm 1 correctness |
| `Papers.arxiv_2303_10581.ParallelComplexity` | `Cslib.Circuits.Circuit` constructions for Stage 1, Stage 2a, and Stage 2b (Blelloch scan) with `O(log n)` depth and `O(n)` work bounds |
| `Papers.arxiv_2303_10581.StudyCases` | Circumference worst-case theorem, displaced-circumference inradius bound, concrete non-degenerate witnesses |
| `Papers.arxiv_2303_10581` | Top-level re-export umbrella |

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2303_10581.*`) | Summary |
| :--- | :--- | :--- |
| §3.1 (`main.tex:242, 252`) | `manhattanDist_eq_piLp_one_dist`, `dist_le_manhattanDist`, `manhattanDist_le_sqrt_two_mul_dist` | Manhattan (`ℓ₁`) metric properties and Euclidean equivalence |
| §3.1 (`main.tex:242`), Alg. 1 (`main.tex:287`) | `findingPolygon_isManhattanOctagon`, `isManhattanOctagon_iff_octScore_max` | Stage 1 produces a valid Manhattan octagon; equivalence with `±x ± y` functionals |
| §3.1–3.2 (`main.tex:242, 263`) | `IsManhattanOctagon.cross2D_edge_nonneg`, `IsManhattanOctagon.mem_convexHull_iff_inOctagonHalfPlanes` | Unconditional CCW convexity and exact half-plane test for the 8-vertex octagon |
| §3.1–3.3 (`main.tex:242, 269`) | `IsManhattanOctagon.not_mem_frontier_convexHull_of_strictlyInOctagon`, `IsManhattanOctagon.not_mem_extremePoints_convexHull_of_discarded`, `IsManhattanOctagon.convexHull_candidates_eq`, `IsManhattanOctagon.convexHull_strictCandidates_eq` | Discarded points are never extreme points; candidate filter preserves `convexHull ℝ` |
| §3.2, §4.1.1 (`main.tex:265, 306, 325`) | `exclusiveScan_bijOn`, `segmentedScan_add_globalScan_eq_exclusiveScan` | Conflict-free scan scatter and `segment[pos] + global[pos / segSize] = exclusiveScan[pos]` |
| §4 (`main.tex:275–358`), Alg. 1 (`main.tex:281–293`) | `proposedFilterCompact_eq_thrustScanCompact`, `ofFn_thrustScanCompact_eq_thrustCopyCompact`, `ofFn_proposedFilterCompact_eq_thrustCopyCompact`, `cubFlaggedCompact_length_eq_numSelected`, `convexHull_filterPipeline_eq` | Exact equivalence of all four GPU variants and end-to-end Algorithm 1 hull preservation |
| §3.1, §3.4 (`main.tex:242, 271–273`) | `findingPolygonCircuit_isManhattanOctagon`, `findingPolygonCircuit_depth_le`, `findingPolygonCircuit_size`, `buildingFilterCircuit_eval`, `buildingFilterCircuit_depth_le`, `blellochScanCircuit_eval`, `blellochScanCircuit_depth_le`, `blellochScanCircuit_size_le`, `filtering_parallel_complexity` | `O(log n)` parallel depth and `O(n)` total work across all filtering stages on `Cslib.Circuits.Circuit` |
| §5 (`main.tex:370–375`) | `extremePoints_convexHull_of_subset_sphere`, `circumference_selectedCount_eq`, `circumference_filterPipeline_eq`, `regularOctagon_isManhattanOctagon`, `regularOctagon_strictlyInOctagon_of_dist_lt`, `nondegenerate_filter_witness`, `circumference_nonvacuity_witness` | Circumference worst-case zero filtering, regular-octagon inradius bound, and non-vacuity witnesses |

## Upstream Library Reuse

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `PiLp.dist_eq_of_L1` (`Mathlib.Analysis.Normed.Lp.PiLp`), `Polygon` (`Mathlib.Geometry.Polygon.Basic`), `convexHull` (`Mathlib.Analysis.Convex.Hull`), `Set.extremePoints` (`Mathlib.Analysis.Convex.Extreme`), `Metric.sphere` and `convex_closedBall` (`Mathlib.Topology.MetricSpace.Pseudo.Defs`, `Mathlib.Analysis.Normed.Module.Convex`).
- **TauCeti**: `TauCeti.prefixSum` and its partial-sum lemmas (`TauCeti.Algebra.BigOperators.Finset.PartialSum`).
- **Cslib**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Signature`, `Cslib.Circuits.Interpretation`, `Cslib.Circuits.Circuit.depth`, `Cslib.Circuits.Circuit.comp`, `Cslib.Circuits.Circuit.append`, `Cslib.Circuits.Circuit.FanInAtMost` (`Cslib.Computability.Circuit.{Basic,Depth,Signature,Composition}`).
- **CslibFrontier**: `Cslib.Circuits.Formula`, `Cslib.Circuits.Formula.balanced`, `Cslib.Circuits.Formula.toCircuit`, `Cslib.Circuits.Circuit.pi`, `Cslib.Circuits.Circuit.depth_comp_le`, `Cslib.Circuits.Circuit.depth_append_le`, `List.balancedFold`, `List.apply_balancedFold_le` (`CslibFrontier.Computability.Circuit.{Formula,Pi,Depth,CompositionDepth}`, `CslibFrontier.Foundations.Data.List.BalancedFold`).
