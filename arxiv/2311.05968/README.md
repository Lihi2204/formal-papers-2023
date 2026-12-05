# Geometries on Polygons in the Unit Disc (`arXiv:2311.05968`)

Formalization in Lean 4 of *Geometries on Polygons in the unit disc* by Charalampos Charitos,
Ioannis Papadoperakis, and Georgios Tsapogas (`arXiv:2311.05968`).

## Source & Attribution

- **Title**: *Geometries on Polygons in the unit disc*
- **Author(s)**: Charalampos Charitos, Ioannis Papadoperakis, Georgios Tsapogas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2311.05968 (`arXiv:2311.05968`); arXiv math.MG (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, claims, and generalizations in `polygon_metic_charitos_etal_final.tex` (Sections 2–5, including Subsections 4.1 and 4.2) with zero `sorry`s.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2311_05968`.

| Paper item (`polygon_metic_charitos_etal_final.tex`) | Lean declaration(s) | Module |
|---|---|---|
| Section 2: Curve system `(C1)–(C3)`, properties `(C4)–(C5)`, boundary cross-ratio | `ProperDiskCurve`, `CurveSystem`, `CurveSystem.property_C5`, `CurveSystem.property_C4`, `boundaryCrossRatio`, `arcCrossRatioDist` | `CircleOrder`, `CurveSystem`, `CurveSeparation`, `CurveTransversality`, `CurveModels` |
| Section 2, Lemma 2.1 | `continuous_projMap`, `projAtHomeomorph` | `ProjectionContinuity` |
| Section 2, Lemma 2.2 | `ConvexPolygonInDisk`, `continuous_supportRight`, `continuous_supportLeft` | `ProjectionContinuity` |
| Section 3, Lemma 3.1 | `thetaPseudoDist`, `thetaPseudoDist_nonneg`, `thetaPseudoDist_self`, `thetaPseudoDist_symm`, `thetaPseudoDist_triangle`, `thetaPseudoDist_add_of_mem_seg`, `continuous_thetaPseudoDist` | `PrescribedGeodesicMetric` |
| Section 3, Definition 3.2 | `WeightedBoundarySet`, `nonempty_weightedBoundarySet`, `PolyPoint`, `polyDist` | `PrescribedGeodesicMetric` |
| Section 3, Proposition 3.3 | `instMetricSpacePolyPoint`, `dist_polyPoint_eq` | `PrescribedGeodesicMetric` |
| Section 3, Proposition 3.4 | `polyPointHomeomorph` | `PrescribedGeodesicMetric` |
| Section 3, Theorem 3.5 | `polySegment`, `isGeodesicSegment_polySegment`, `range_polySegment_eq_seg`, `isGeodesicSpace_polyPoint`, `isUniquelyGeodesicSpace_polyPoint`, `range_isGeodesicSegment_polyPoint_eq_seg` | `PrescribedGeodesics` |
| Section 3, Lemma 3.6 & geodesic completeness remark | `tendsto_polyDist_atTop_of_tendsto_frontier`, `exists_isIsometricRay_to_frontier`, `exists_isIsometricLine_through`, `isStraightSpace_polyPoint`, `isGeodesicallyComplete_polyPoint`, `isIsometricLine_polyPoint_range_eq_curve_inter` | `PrescribedGeodesics` |
| Section 4: Geodesic planes satisfying `(G1)–(G3)` & visual compactification | `GeodesicPlaneG123`, `GeodesicPlaneG123.toCurveSystem`, `kleinDiskPlane`, `PlanePolyPoint`, `planePolyPointHomeomorph`, `isGeodesicSpace_planePolyPoint`, `isUniquelyGeodesicSpace_planePolyPoint`, `isStraightSpace_planePolyPoint`, `isGeodesicallyComplete_planePolyPoint`, `isIsometricLine_planePolyPoint_iff_inter` | `SurroundingPolygon`, `KleinDiskPlane`, `Generalizations` |
| Subsection 4.1, Lemma (surrounding convex polygon) | `exists_surrounding_convexPolygon`, `GeodesicPlaneG123.exists_surrounding_convexPolygon`, `exists_surrounding_polygon_in_geodesicPlane` | `SurroundingPolygon`, `Generalizations` |
| Subsection 4.1: Piecewise-geodesic boundary `ρ`-arc-length & scale-invariant cross-ratio | `GeodesicPolygonBoundary`, `GeodesicPolygonBoundary.toCircle`, `GeodesicPolygonBoundary.geoBoundaryCrossRatio_eq_boundaryCrossRatio`, `GeodesicPolygonBoundary.geoArcCrossRatioDist_eq_arcCrossRatioDist`, `SurroundingPolygonChart`, `SurroundingPolyPoint`, `isGeodesicallyComplete_surroundingPolyPoint`, `isIsometricLine_surroundingPolyPoint_iff_inter` | `GeodesicPolygonBoundary`, `Generalizations` |
| Subsection 4.2: Parallel-strip metric on strictly convex Euclidean polygons | `StripPolyPoint`, `stripDist`, `isGeodesicSegment_euclideanSegment_strip`, `range_isGeodesicSegment_strip_eq_segment`, `stripLine_isIsometricLine`, `isGeodesicallyComplete_stripPolyPoint`, `isIsometricLine_strip_range_eq_openSegment` | `EuclideanStripMetric`, `EuclideanStripGeodesics` |
| Section 5, Claim | `polyDist_bounded_of_same_height`, `parallel_rays_polyDist_bounded`, `isBounded_parallel_rays_polyDist` | `ParallelRaysSetup`, `ParallelRaysBound` |
| Section 5, Theorem 5.1 | `BoundedOpenConvexDomain`, `HilbertPoint`, `hilbertDist`, `not_isometric_hilbertDomain`, `not_exists_isometryEquiv_hilbertDomain` | `HilbertGeometry`, `HilbertBoundary`, `HilbertNonIsometry` |

## Module Overview

- `Papers/arxiv_2311_05968.lean`: Public umbrella module re-exporting all 19 leaf modules.
- `Papers/arxiv_2311_05968/CircleOrder.lean`: Unit disk/circle types (`Disk2D`, `CirclePt`), clockwise arc length `cwArcLen`, cyclic order, `boundaryCrossRatio`, and `arcCrossRatioDist`.
- `Papers/arxiv_2311_05968/CurveSystem.lean`: `ProperDiskCurve`, `CurveSystem` (`(C1)–(C3)`), `(C5)`, boundary projection `projPt`, segments, rays, and convexity.
- `Papers/arxiv_2311_05968/CurveSeparation.lean`: Crosscut separation (`cwSide`, `ccwSide`) and existence of intersections for alternating endpoints.
- `Papers/arxiv_2311_05968/CurveTransversality.lean`: Transverse intersection, `(C4)`, alternation equivalence, and projection cyclic-order preservation.
- `Papers/arxiv_2311_05968/CurveModels.lean`: `euclideanCurveSystem` and homeomorphism transport of curve systems.
- `Papers/arxiv_2311_05968/ProjectionContinuity.lean`: Continuity of the projection map (`contin`), `ConvexPolygonInDisk`, and continuity of the two supporting maps (`continn`).
- `Papers/arxiv_2311_05968/PrescribedGeodesicMetric.lean`: Directional pseudometrics `thetaPseudoDist` (`dTHETA`), `WeightedBoundarySet` (`defd`), `PolyPoint` metric space (`6one`), and topological equivalence (`equivTOP`).
- `Papers/arxiv_2311_05968/PrescribedGeodesics.lean`: Strict triangle inequality off segments, prescribed unique geodesics (`basicmetric`), boundary divergence and rays (`rayINF`), straightness, and geodesic completeness.
- `Papers/arxiv_2311_05968/EuclideanStripMetric.lean` and `EuclideanStripGeodesics.lean`: Parallel-strip metric and geodesics on strictly convex Euclidean polygons (`Polygon ℂ n`, Subsection 4.2), plus non-vacuity witness `nonempty_stripPolyPoint_square`.
- `Papers/arxiv_2311_05968/HilbertGeometry.lean` and `HilbertBoundary.lean`: Hilbert metric on bounded open convex planar domains, boundary divergence, and failure of unique geodesics when the boundary contains two non-collinear line segments.
- `Papers/arxiv_2311_05968/SurroundingPolygon.lean`: Existence of a surrounding convex polygon (Section 4.1 Lemma) and `GeodesicPlaneG123`.
- `Papers/arxiv_2311_05968/KleinDiskPlane.lean`: Klein hyperbolic disk witness (`kleinDiskPlane`) for `GeodesicPlaneG123`.
- `Papers/arxiv_2311_05968/GeodesicPolygonBoundary.lean` and `Generalizations.lean`: Transported polygon metric in `(G1)–(G3)` geodesic planes (Section 4), piecewise-geodesic boundary `ρ`-arc-length rescaling and cross-ratio scale-invariance (Subsection 4.1), and non-vacuity witnesses (`kleinSquarePolygon`, `nonempty_planePolyPoint_kleinDiskPlane`, `squareGeodesicBoundary`, `euclideanSquarePolygon`, `nonempty_polyPoint_euclideanSquare`).
- `Papers/arxiv_2311_05968/ParallelRaysSetup.lean` and `ParallelRaysBound.lean`: Inscribed-angle geometry and bounded distance between parallel rays terminating on an open side of `P` (Section 5 Claim).
- `Papers/arxiv_2311_05968/HilbertNonIsometry.lean`: Proof that `(P, d)` with Euclidean chords is not isometric to any planar Hilbert geometry (Theorem `nonisometric`).

## Formalization Notes

Source: Charalampos Charitos, Ioannis Papadoperakis, Georgios Tsapogas,
*Geometries on Polygons in the unit disc*, `arXiv:2311.05968`
(`polygon_metic_charitos_etal_final.tex`).
