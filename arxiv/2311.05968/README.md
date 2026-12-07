# Geometries on Polygons in the Unit Disc (`arXiv:2311.05968`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Geometries on Polygons in the unit disc* by Charalampos Charitos,
Ioannis Papadoperakis, and Georgios Tsapogas (`arXiv:2311.05968`).

## Source & Attribution

- **Title**: *Geometries on Polygons in the unit disc*
- **Author(s)**: Charalampos Charitos, Ioannis Papadoperakis, Georgios Tsapogas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2311.05968 (`arXiv:2311.05968v1`); arXiv math.MG (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, claims, and generalizations in `polygon_metic_charitos_etal_final.tex` (Sections 2–5, including Subsections 4.1 and 4.2) with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2311_05968`.

| Paper item (`polygon_metic_charitos_etal_final.tex`) | Lean declaration(s) | Module |
|---|---|---|
| Section 2: Curve system `(C1)–(C3)`, properties `(C4)–(C5)`, boundary cross-ratio | `ProperDiskCurve`, `CurveSystem`, `CurveSystem.property_C5`, `CurveSystem.property_C4`, `boundaryCrossRatio`, `arcCrossRatioDist` | `CircleOrder`, `CurveSystem`, `CurveSeparation`, `CurveTransversality`, `CurveModels` |
| Section 2, Lemma 2 (`contin`) | `continuous_projMap`, `projAtHomeomorph` | `ProjectionContinuity` |
| Section 2, Lemma 3 (`continn`) | `ConvexPolygonInDisk`, `continuous_supportRight`, `continuous_supportLeft` | `ProjectionContinuity` |
| Section 3, Lemma 4 (`dTHETA`) | `thetaPseudoDist`, `thetaPseudoDist_nonneg`, `thetaPseudoDist_self`, `thetaPseudoDist_symm`, `thetaPseudoDist_triangle`, `thetaPseudoDist_add_of_mem_seg`, `continuous_thetaPseudoDist` | `PrescribedGeodesicMetric` |
| Section 3, Definition 5 (`defd`) | `WeightedBoundarySet`, `nonempty_weightedBoundarySet`, `PolyPoint`, `polyDist` | `PrescribedGeodesicMetric` |
| Section 3, Proposition 6 (`6one`) | `instMetricSpacePolyPoint`, `dist_polyPoint_eq` | `PrescribedGeodesicMetric` |
| Section 3, Proposition 7 (`equivTOP`) | `polyPointHomeomorph` | `PrescribedGeodesicMetric` |
| Section 3, Theorem 8 (`basicmetric`) | `polySegment`, `isGeodesicSegment_polySegment`, `range_polySegment_eq_seg`, `isGeodesicSpace_polyPoint`, `isUniquelyGeodesicSpace_polyPoint`, `range_isGeodesicSegment_polyPoint_eq_seg` | `PrescribedGeodesics` |
| Section 3, Lemma 9 (`rayINF`) & geodesic completeness remark | `tendsto_polyDist_atTop_of_tendsto_frontier`, `exists_isIsometricRay_to_frontier`, `exists_isIsometricLine_through`, `exists_isIsometricLine_between_frontier`, `isStraightSpace_polyPoint`, `isGeodesicallyComplete_polyPoint`, `isIsometricLine_polyPoint_range_eq_curve_inter` | `PrescribedGeodesics` |
| Section 4: Geodesic planes satisfying `(G1)–(G3)` & visual compactification | `GeodesicPlaneG123`, `GeodesicPlaneG123.toCurveSystem`, `kleinDiskPlane`, `PlanePolyPoint`, `planePolyPointHomeomorph`, `isGeodesicSpace_planePolyPoint`, `isUniquelyGeodesicSpace_planePolyPoint`, `isStraightSpace_planePolyPoint`, `isGeodesicallyComplete_planePolyPoint`, `isIsometricLine_planePolyPoint_iff_inter` | `SurroundingPolygon`, `KleinDiskPlane`, `Generalizations` |
| Subsection 4.1, Lemma 10 (surrounding convex polygon) | `exists_surrounding_convexPolygon`, `exists_surrounding_convexPolygon_disjoint_sides`, `GeodesicPlaneG123.exists_surrounding_convexPolygon`, `exists_surrounding_polygon_in_geodesicPlane` | `SurroundingPolygon`, `Generalizations` |
| Subsection 4.1: Piecewise-geodesic boundary `ρ`-arc-length & surrounding-polygon metric | `GeodesicPolygonBoundary`, `GeodesicPolygonBoundary.toCircle`, `GeodesicPolygonBoundary.geoArcCrossRatioDist_eq_arcCrossRatioDist`, `SurroundingPolygonData`, `SurroundingPolygonData.geoThetaPseudoDist`, `SurroundingWeightedBoundarySet`, `SurroundingPolyPoint`, `surroundingPolyPointHomeomorph`, `surroundingSegment`, `instIsUniquelyGeodesicSpaceSurroundingPolyPoint`, `instIsStraightSpaceSurroundingPolyPoint`, `isStraightSpace_surroundingPolyPoint`, `isGeodesicallyComplete_surroundingPolyPoint`, `isIsometricLine_surroundingPolyPoint_iff_inter`, `toSurroundingPolygonData`, `exists_surroundingPolygonMetric_of_geodesicPlane`, `isEmpty_surroundingPolygonChart` | `GeodesicPolygonBoundary`, `SurroundingPolygonGeometry`, `SurroundingPolygonProjections`, `SurroundingPolygonHalfSpaces`, `SurroundingPolygonSupport`, `SurroundingPolygonMetric`, `SurroundingPolygonGeodesics`, `Generalizations` |
| Subsection 4.2: Parallel-strip metric on strictly convex Euclidean polygons | `StripPolyPoint`, `stripDist`, `isGeodesicSegment_euclideanSegment_strip`, `range_isGeodesicSegment_strip_eq_segment`, `stripLine_isIsometricLine`, `isGeodesicallyComplete_stripPolyPoint`, `isIsometricLine_strip_range_eq_openSegment` | `EuclideanStripMetric`, `EuclideanStripGeodesics` |
| Section 5, Claim | `polyDist_bounded_of_same_height`, `parallel_rays_polyDist_bounded`, `isBounded_parallel_rays_polyDist` | `ParallelRaysSetup`, `ParallelRaysBound` |
| Section 5, Theorem 11 (`nonisometric`) | `BoundedOpenConvexDomain`, `HilbertPoint`, `hilbertDist`, `not_isometric_hilbertDomain`, `not_exists_isometryEquiv_hilbertDomain` | `HilbertGeometry`, `HilbertBoundary`, `HilbertNonIsometry` |

## Module Overview

- `Papers/arxiv_2311_05968/CircleOrder.lean`: Unit disk/circle types (`Disk2D`, `CirclePt`), clockwise arc length `cwArcLen`, cyclic order, `boundaryCrossRatio`, and `arcCrossRatioDist`.
- `Papers/arxiv_2311_05968/CurveSystem.lean`: `ProperDiskCurve`, `CurveSystem` (`(C1)–(C3)`), `(C5)`, boundary projection `projPt`, segments, rays, and convexity.
- `Papers/arxiv_2311_05968/CurveSeparation.lean`: Crosscut separation (`cwSide`, `ccwSide`) and existence of intersections for alternating endpoints.
- `Papers/arxiv_2311_05968/CurveTransversality.lean`: Transverse intersection, `(C4)`, alternation equivalence, and projection cyclic-order preservation.
- `Papers/arxiv_2311_05968/CurveModels.lean`: `euclideanCurveSystem` and homeomorphism transport of curve systems.
- `Papers/arxiv_2311_05968/ProjectionContinuity.lean`: Continuity of the projection map (`Lemma 2`), `ConvexPolygonInDisk`, and continuity of the two supporting maps (`Lemma 3`).
- `Papers/arxiv_2311_05968/PrescribedGeodesicMetric.lean`: Directional pseudometrics `thetaPseudoDist` (`Lemma 4`), `WeightedBoundarySet` (`Definition 5`), `PolyPoint` metric space (`Proposition 6`), and topological equivalence (`Proposition 7`).
- `Papers/arxiv_2311_05968/PrescribedGeodesics.lean`: Strict triangle inequality off segments, prescribed unique geodesics (`Theorem 8`), boundary divergence and rays (`Lemma 9`), straightness, and geodesic completeness.
- `Papers/arxiv_2311_05968/EuclideanStripMetric.lean` and `EuclideanStripGeodesics.lean`: Parallel-strip metric and geodesics on strictly convex Euclidean polygons (`Polygon ℂ n`, Subsection 4.2), plus non-vacuity witness `nonempty_stripPolyPoint_square`.
- `Papers/arxiv_2311_05968/HilbertGeometry.lean` and `HilbertBoundary.lean`: Hilbert metric on bounded open convex planar domains, boundary divergence, and failure of unique geodesics when the boundary contains two non-collinear line segments.
- `Papers/arxiv_2311_05968/SurroundingPolygon.lean`: Existence of a surrounding convex polygon (`Lemma 10`) and `GeodesicPlaneG123`.
- `Papers/arxiv_2311_05968/KleinDiskPlane.lean`: Klein hyperbolic disk witness (`kleinDiskPlane`) for `GeodesicPlaneG123`.
- `Papers/arxiv_2311_05968/GeodesicPolygonBoundary.lean`: Piecewise-geodesic boundary `ρ`-arc-length rescaling and cross-ratio scale-invariance (`Subsection 4.1`).
- `Papers/arxiv_2311_05968/SurroundingPolygonGeometry.lean`, `SurroundingPolygonProjections.lean`, `SurroundingPolygonHalfSpaces.lean`, `SurroundingPolygonSupport.lean`, `SurroundingPolygonMetric.lean`, and `SurroundingPolygonGeodesics.lean`: Direct surrounding-polygon `∂K` `ρ`-arc-length construction in `(G1)` geodesic planes (`Subsection 4.1`, `SurroundingPolygonData`, `SurroundingPolyPoint`), proving `Lemma 2`–`Lemma 4`, `Definition 5`, `Proposition 6`–`Proposition 7`, `Theorem 8`, `Lemma 9`, `(G1)` straightness, `(G2)` geodesic completeness, and geodesic line classification without assuming `(C2)` on `∂K`.
- `Papers/arxiv_2311_05968/Generalizations.lean`: Transported polygon metric in `(G1)–(G3)` geodesic planes (`Section 4`), `isEmpty_surroundingPolygonChart` documenting the `(C2)`-on-`∂K` obstruction, `toSurroundingPolygonData` wiring `GeodesicPlaneG123` + `Lemma 10` into `SurroundingPolygonData`, and non-vacuity witnesses (`kleinSquarePolygon`, `nonempty_planePolyPoint_kleinDiskPlane`, `squareGeodesicBoundary`, `euclideanSquarePolygon`, `nonempty_polyPoint_euclideanSquare`, `kleinSurroundingData`, `nonempty_surroundingPolyPoint_klein`, `euclideanSurroundingData`, `nonempty_surroundingPolyPoint_euclidean`).
- `Papers/arxiv_2311_05968/ParallelRaysSetup.lean` and `ParallelRaysBound.lean`: Inscribed-angle geometry and bounded distance between parallel rays terminating on an open side of `P` (`Section 5` Claim).
- `Papers/arxiv_2311_05968/HilbertNonIsometry.lean`: Proof that `(P, d)` with Euclidean chords is not isometric to any planar Hilbert geometry (`Theorem 11`).

## Formalization Notes

Source: Charalampos Charitos, Ioannis Papadoperakis, Georgios Tsapogas,
*Geometries on Polygons in the unit disc*, `arXiv:2311.05968`
(`polygon_metic_charitos_etal_final.tex`).

- **Subsection 4.1 (`(C2)` on `∂K` and direct surrounding-polygon construction)**: At `polygon_metic_charitos_etal_final.tex:915-920`, the paper states that geodesic segments of `(X, ρ)` with endpoints on `∂K` satisfy properties `(C1)–(C4)` so Section 2 applies verbatim. However, because `∂K` is a piecewise-geodesic polygon boundary with finitely many (`m ≥ 3`) geodesic sides, property `(C2)` on `∂K` fails in every uniquely geodesic metric space `(X, ρ)`: any two distinct points on the same geodesic side of `∂K` are joined uniquely by a subsegment of that side lying in `∂K = frontier K`, rather than by an interior chord meeting `K` (`isEmpty_surroundingPolygonChart`). The conclusion of Subsection 4.1 remains completely true: instead of assuming `(C2)` on `∂K`, `SurroundingPolygonGeometry`–`SurroundingPolygonGeodesics` work directly with `SurroundingPolygonData` from the `(G1)` geodesic lines of `(X, ρ)` meeting `K` and side-line disjointness `σ_i ∩ P = ∅`, establishing `geoThetaPseudoDist`, `surroundingDist`, `surroundingPolyPointHomeomorph`, unique geodesics, boundary divergence, `(G1)` straightness, `(G2)` geodesic completeness, and the geodesic line characterization `{Set.range σ ∩ P | σ geodesic line in (X, ρ)}`, wired to `GeodesicPlaneG123` + `Lemma 10` via `toSurroundingPolygonData` and witnessed non-vacuously on both `kleinDiskPlane` and `ℂ`.
