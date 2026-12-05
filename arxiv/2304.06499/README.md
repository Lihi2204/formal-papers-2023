# Formalization of `arXiv:2304.06499v1`

## Source & Attribution

- **Title**: *Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground Obstacles and Wind*
- **Author(s)**: Daniel Segal, Aharon Bar-Gill, Nahum Shimkin
- **Copyright**: Copyright © 2023 Daniel Segal, Aharon Bar-Gill, Nahum Shimkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.06499 (`arXiv:2304.06499v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, aerodynamic derivations, optimization
theorems, discrete-map propositions, and A* graph-search correctness results in Sections II–IV and
Appendices A–C of `arXiv:2304.06499v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with formal Case-2 counterexamples for the unrestricted
multi-obstacle / largest-tangent-count claims of Theorem 3 (`thrm:TangentCountToObstacle`).
Numerical simulations, GPOPS comparisons, cockpit displays, and flight-test reports (Section V,
Appendix C plots, and Appendix D) are empirical material outside the formalized mathematical
statements.

## Refuted Key Results

Under Definition 6 (`def:EssentialFTP`, `ForArXiv_9.4.23.tex:525`, `arXiv:2304.06499v1`) and the
associated reduction of Theorem 3 (`thrm:TangentCountToObstacle`, `ForArXiv_9.4.23.tex:532`,
`arXiv:2304.06499v1`), the paper's unrestricted claim that an essential FTP pair of a single
obstacle (or of the obstacle with the largest FTP count) always governs all ALO trajectories in
multi-obstacle scenes is refuted in Lean under standard Lean axioms:

- **Non-existence of any essential FTP pair in multi-obstacle scenes**
  (`ForArXiv_9.4.23.tex:525,532`, `arXiv:2304.06499v1`):
  `Papers.arxiv_2304_06499.twoObs_no_essential_pair`,
  `Papers.arxiv_2304_06499.twoObs_no_essential_pair_standardFTPs`, and
  `Papers.arxiv_2304_06499.twoObs_contDTM_no_essential_pair` prove on two disjoint rectangular
  obstacles `(100, 150) × (-30, 10) ∪ (200, 220) × (5, 30)` with Cessna 172S that `FREE` is
  non-pinched polygonal (`IsNonPinchedPolygonal`), `P_B = (300, 0)` is not directly reachable from
  `P_A = (0, 0)`, a feasible trajectory (`twoObsBypassTrajectory`) exists, and yet **no** pair of
  standard FTPs in `{P | IsStandardFTP FREE P_A P}` satisfies `IsEssentialFTPPair`.
- **Failure of the single-obstacle / largest-tangent-count rule**
  (`ForArXiv_9.4.23.tex:525,532`, `arXiv:2304.06499v1`):
  `Papers.arxiv_2304_06499.staggeredObs_no_O1_ALO` and
  `Papers.arxiv_2304_06499.staggeredObs_refutes_largest_tangent_count` prove on staggered
  obstacles `O₁ = (100, 110) × (-40, 5)` and `O₂ = (140, 180) × (-35, 25)` that `O₁` alone
  admits `((100, -40), (100, 5))` as an essential FTP pair enclosing `P_B = (250, 0)`
  (`Papers.arxiv_2304_06499.staggeredObs_O1_has_two_essential_FTPs`) and contributes 2 standard
  FTPs while `O₂` contributes only 1 (`(140, 25)`), yet every ALO trajectory (witnessed by
  `Papers.arxiv_2304_06499.staggeredObsBypassTrajectory_isALO`) begins with a fixed-heading
  segment to `O₂`'s `(140, 25)` and never to either FTP of `O₁`.
Downstream results not formalized (depend on refuted multi-obstacle / largest-tangent-count
extension of `thrm:TangentCountToObstacle`): None. Theorems 4 and 5 in `SearchAlgorithm.lean`
and `SafeSquaresSearch.lean` search over all FTPs rather than restricting expansion to a single
obstacle's essential FTP pair. Theorem 3 itself (`theorem3_tangentCountToObstacle`,
`theorem3_tangentCountToObstacle_of_interior_exit`) holds faithfully whenever a global enclosing
pair `IsEssentialFTPPair` over the full free space `FREE` is supplied (`twoRect_*`, `cShape_*`,
`nonvacuity_rectMountain_theorem3`).

## Formalization Notes

- **Multi-obstacle / single-obstacle scope of Theorem 3 (`ForArXiv_9.4.23.tex:525,532`,
  `arXiv:2304.06499v1`)**: While `theorem3_tangentCountToObstacle` holds whenever a global
  `IsEssentialFTPPair` over the entire free space `FREE` is present, the paper's unrestricted
  multi-obstacle and single-obstacle / largest-FTP-count claims are false on non-pinched polygonal
  scenes, as proved under standard Lean axioms by
  `Papers.arxiv_2304_06499.twoObs_no_essential_pair`,
  `Papers.arxiv_2304_06499.twoObs_no_essential_pair_standardFTPs`, and
  `Papers.arxiv_2304_06499.twoObs_contDTM_no_essential_pair` (two disjoint obstacles with no
  essential FTP pair at all) and by
  `Papers.arxiv_2304_06499.staggeredObs_O1_has_two_essential_FTPs`,
  `Papers.arxiv_2304_06499.staggeredObsBypassTrajectory_isALO`,
  `Papers.arxiv_2304_06499.staggeredObs_no_O1_ALO`, and
  `Papers.arxiv_2304_06499.staggeredObs_refutes_largest_tangent_count` (every ALO trajectory
  bypasses via `O₂`'s single FTP rather than either of `O₁`'s two enclosing FTPs).
- **Ray extensions `E_i` in Definition 6 (`IsEnclosedSector`, `IsEssentialFTPPair`)**: In
  `ForArXiv_9.4.23.tex:525–536`, enclosing a sector using only the initial segments `[P_A, P_i]`
  without extending each ray past `P_i` until obstacle re-entry (`ftpExtension` / `ftpBarrier`)
  fails to disconnect non-essential FTPs from `P_B`, as verified in
  `Papers.arxiv_2304_06499.twoRect_unextended_segments_not_clopen`. `EssentialFTPs.lean`
  formalizes Definition 6 with full `ftpBarrier` walls (`segment ℝ P_A P_T ∪ ftpExtension FREE P_A P_T`),
  making `theorem3_nonEssential_impossible` and `theorem3_tangentCountToObstacle` sound.
- **Scale parameterization of boundary-source FTPs (`IsBoundaryPosFTP`, `IsBoundaryNegFTP`)**: In
  Definition 5 (`def:FTP`, `ForArXiv_9.4.23.tex:436`), boundary-tangent FTPs for `P_A ∈ ∂O`
  depend on a small positive parameter `ε₂ > 0` when the tangent ray immediately leaves `∂FREE`
  (e.g. strictly convex curved obstacles). `ObstacleGeometry.lean` makes `ε₂ > 0` an explicit
  parameter bounded by `sInf` / `sSup` of the boundary-exit set, witnessed on both flat-edge and
  curved (`unitDisk`) obstacles as well as overshoot impossibility in `EssentialFTPsWitnesses.lean`.
- **Geometric regularity in Theorems 2 and 3**: The paper's tacit polygonal / no-pinch assumption
  is captured by the purely local polygonal condition `IsNonPinchedPolygonal` (proved
  unconditionally for every `DiscreteDTM` satisfying `NoCheckerboardPinch` in
  `SafeSquaresRegularity.lean`), while `theorem2_interior_exit` and
  `theorem3_tangentCountToObstacle_of_interior_exit` remove `IsNonPinchedPolygonal` entirely under
  `Continuous DTM` and interior exit of `directlyReachableSet`.
- **Finite candidate pool `S` and continuous realization in Theorems 4 and 5**: In
  `SearchAlgorithm.lean`, `theorem4_aloTrajectoryExistence` and `theorem5_algoObtainsALOTrajectory`
  take an explicit finite candidate pool `S : Finset` closed under `IsStandardFTP` along bounded
  altitude loss. In `SafeSquaresSearch.lean`, `theorem5_safeSquares_aStar` establishes discrete A*
  termination and optimality unconditionally for every `DiscreteDTM`, while
  `safeValidAStarPath_to_realizedTrajectory` and `theorem5_safeSquares_realizesTrajectory` lift any
  safe-squares A* solution to a continuous `FeasibleTrajectory` whenever `G.safeSquaresFree`
  conservatively inner-approximates `p.freeSpace W DTM`.
- **Aerodynamic domain guards**: In `TurnAnalysis.lean`, standard non-degeneracy hypotheses
  (`Real.cos φ ≠ 0`, `Real.tan φ ≠ 0`, `Real.cos γ ≠ 0`, `V ≠ 0`) are included explicitly where
  ratios appear in the derivations of Appendices A–B.

## Section-to-Module Map

| Paper Section / Statement | Lean Module | Key Declarations |
|---|---|---|
| Section II.A–C, Assumption 1, Eq. `(3)` | `Papers/arxiv_2304_06499/Defs.lean` | `AircraftParams`, `groundHeading`, `crosswind`, `inPlaneWind`, `groundSpeed`, `minFeasibleSpeed`, `AircraftParams.glideSlope`, `AircraftParams.speedToFlyExpr`, `FreeSpaceTrajectory`, `FeasibleTrajectory`, `IsALOTrajectory` |
| Section II.D, Theorem 1, Eqs. `(8)–(9)` | `Papers/arxiv_2304_06499/FreeSpaceGlide.lean` | `AircraftParams.existsUnique_speedToFly_root`, `AircraftParams.vStar`, `AircraftParams.vOpt`, `theorem1_freeSpace_lower_bound`, `theorem1_freeSpace_attained`, `theorem1_freeSpace_unique_optimal` |
| Section III.A, ALO Manifold Eq. `(10)` | `Papers/arxiv_2304_06499/FreeSpaceGlide.lean` | `AircraftParams.aloManifold`, `AircraftParams.aloManifold_smul`, `AircraftParams.aloManifold_add_le`, `AircraftParams.aloManifold_add_lt_of_not_posCollinear`, `AircraftParams.continuous_aloManifold` |
| Section III.A–B, Definitions 1–3, Trajectory Splicing | `Papers/arxiv_2304_06499/TrajectoryCalculus.lean` | `AircraftParams.localObstacleFn`, `AircraftParams.freeSpace`, `AircraftParams.localObstaclesSet`, `convexCombFrom`, `DirectlyReachable`, `directlyReachable_iff_visibleIn`, `straightFeasibleTrajectory`, `IsALOTrajectory.suffix_isALO`, `theorem2_of_crosses_chordExtension` |
| Section III.B, Definition 5, Theorem 2 | `Papers/arxiv_2304_06499/ObstacleGeometry.lean` | `HasObstacleBoundaryTangents`, `IsStandardFTP`, `IsBoundaryPosFTP`, `IsBoundaryNegFTP`, `IsFTP`, `ftpExtension`, `ftpBarrier`, `IsNonPinchedPolygonal`, `IsNonPinchedPolygonal.boundary_separation`, `theorem2_tangentToObstacle`, `theorem2_interior_exit`, `theorem2_localFreeSpace` |
| Section III.B, Definition 6, Theorem 3 | `Papers/arxiv_2304_06499/EssentialFTPs.lean` | `IsEnclosedSector`, `IsEssentialFTPPair`, `isEssentialFTPPair_of_open_closure_subset`, `isEssentialFTPPair_of_open_frontier_subset`, `theorem3_nonEssential_impossible`, `theorem3_tangentCountToObstacle`, `theorem3_tangentCountToObstacle_of_interior_exit`, `theorem3_tangentCountToObstacle_isFTP`, `theorem3_localFreeSpace` |
| Section III.B, Boundary FTP & Shared Witnesses | `Papers/arxiv_2304_06499/EssentialFTPsWitnesses.lean` | `flatRect_isBoundaryPosFTP`, `flatRect_isBoundaryNegFTP`, `flatRect_isBoundaryPosFTP_overshoot_impossible`, `unitDisk_isBoundaryPosFTP`, `unitDisk_isBoundaryNegFTP`, `mkContDTM_freeSpace_eq` |
| Section III.B, Polygonal Theorem 3 Instantiations | `Papers/arxiv_2304_06499/EssentialFTPsPolygonal.lean` | `twoRect_isNonPinchedPolygonal`, `twoRect_isEssentialFTPPair`, `twoRectBypassTrajectory_isALO`, `twoRect_theorem3_tangentCountToObstacle`, `twoRect_unextended_segments_not_clopen`, `cShape_isConnected`, `cShape_isEssentialFTPPair`, `cShapeBypassTrajectory_isALO`, `cShape_theorem3_tangentCountToObstacle` |
| Section III.B, Multi-Obstacle Counterexample | `Papers/arxiv_2304_06499/EssentialFTPsCounterexamples.lean` | `twoObs_isNonPinchedPolygonal`, `twoObs_standardFTPs`, `twoObs_standardFTP_subset`, `twoObs_no_essential_pair`, `twoObs_no_essential_pair_standardFTPs`, `twoObsContDTM`, `twoObs_contDTM_no_essential_pair` |
| Section III.B, Staggered Counterexample | `Papers/arxiv_2304_06499/EssentialFTPsStaggered.lean` | `staggeredObs_isNonPinchedPolygonal`, `staggeredObs_standardFTPs`, `staggeredObs_standardFTP_subset`, `staggeredObsBypassTrajectory_isALO`, `staggeredObs_no_O1_ALO`, `staggeredObs_refutes_largest_tangent_count`, `staggeredObs_O1_has_two_essential_FTPs` |
| Section III.C, Triangulation & Safe Squares, Propositions 1–2 | `Papers/arxiv_2304_06499/DiscreteMap.lean` | `DiscreteDTM`, `DiscreteDTM.discreteLO`, `triBaryInterp`, `triEdgeCrosses_at_most_two`, `DiscreteDTM.IsSafeCell`, `DiscreteDTM.safeSquaresObst`, `DiscreteDTM.safeSquaresFree`, `HasPolygonalBoundary`, `proposition1_polygonalFTP`, `DiscreteDTM.safeSquares_ftp_subset_grid`, `proposition2_finite_bounded_nodes`, `DiscreteDTM.proposition2_discrete_grid_finite` |
| Section III.C, Safe-Squares Regularity & Monotonicity | `Papers/arxiv_2304_06499/SafeSquaresRegularity.lean` | `DiscreteDTM.NoCheckerboardPinch`, `DiscreteDTM.safeSquares_isNonPinchedPolygonal`, `DiscreteDTM.safeSquares_boundary_separation`, `DiscreteDTM.safeSquares_mono_alt`, `DiscreteDTM.safeSquares_subset_of_add` |
| Section III.D, Graph `G`, Theorem 4, A* Engine, Theorem 5 | `Papers/arxiv_2304_06499/SearchAlgorithm.lean` | `SearchVertex`, `expandSuccs`, `SearchEdge`, `instQuiverSearchVertex`, `theorem4_aloTrajectoryExistence`, `aloHeuristic`, `aloHeuristic_consistent`, `neg_aloHeuristic_isFeasiblePotential`, `AStarInstance`, `aStarStep`, `aStarRun`, `reconstructPath`, `aStar_terminates`, `aStar_sound_and_optimal`, `aStar_complete`, `RealizesSearchPath`, `proposition2_searchAStar_finite`, `theorem5_algoObtainsALOTrajectory` |
| Section III.C–D, Safe-Squares A* Graph (Alg. 2, Props. 1–2, Thm. 5) | `Papers/arxiv_2304_06499/SafeSquaresSearch.lean` | `SafeSearchVertex`, `safeExpandSuccs`, `safeExpandSuccs_subset_grid`, `safeSearchAStarInstance`, `proposition2_safeSquares_graph_finite`, `theorem5_safeSquares_aStar`, `safeValidAStarPath_to_realizedTrajectory`, `theorem5_safeSquares_realizesTrajectory` |
| Section IV, Appendices A–C | `Papers/arxiv_2304_06499/TurnAnalysis.lean` | `loadFactor_from_gammaDot_zero`, `AircraftParams.sinkRate_from_steadyGlide`, `AircraftParams.turnAltLossRate_min_at_stall_pi_div_four`, `AircraftParams.turnAltLossRate_eq_min_at_stall_pi_div_four_iff`, `AircraftParams.turnRadius_strictMonoOn_V`, `AircraftParams.totalTurnAltLoss_min_at_pi_div_four`, `cessna172Params` |
| Concrete Cessna 172S Obstacle Witnesses | `Papers/arxiv_2304_06499/NonVacuity.lean` | `rectMountainDTM`, `not_directlyReachable_rectMountain`, `rectBypassTrajectory_isALO`, `nonvacuity_rectMountain_theorems4_and_5`, `nonvacuity_rectMountain_theorem3`, `safeSquaresDemoDTM`, `nonvacuity_safeSquares_cessna172` |
