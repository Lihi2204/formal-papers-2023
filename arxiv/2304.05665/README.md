# Dynamic Discretization Discovery for the Multi-Depot Vehicle Scheduling Problem with Trip Shifting (`arXiv:2304.05665`)

Lean 4 formalization of the mathematical model, time-space network reductions, Dynamic Discretization Discovery (DDD) algorithm, refinement strategies, residual trip re-optimization, and timetable post-processing formulations from van Lieshout and van der Schaft (`arXiv:2304.05665`).

## Formalization Notes

All citations refer to the compiled LaTeX source of `arXiv:2304.05665` (staged 2023-04-12 snapshot, the source archive).

### 1. Section 4.1 & Algorithm 1 (`4DDD.tex:14, 27-45, 95`): Directed Cycles in `G_T`

- **Source statement**: Algorithm 1 solves `MDVSP-TS(G_T)` (Problem (1) on the partially time-expanded network `G_T`), and Section 4.2.1 decomposes the resulting network flow into vehicle duties, assuming solutions of `MDVSP-TS(G_T)` decompose into depot-to-depot vehicle routes without internal cycles.
- **Note**: In `4DDD.tex:27-45`, trip arcs `(l_m^s, t_m^s + δ) → (l_m^e, ρ_{l_m^e}(t_m^e + δ))` can decrease or keep time stationary whenever a trip duration or deadheading travel time does not strictly exceed `2 * δ^max` (because `t_m^e - δ^max` lies in `initialNodes`). A unit circulation around a non-depot directed cycle satisfies flow conservation (Section 3.1, eq. (1b)) at every non-depot node and covers trips (eq. (1c)) with total flow cost `0` using zero vehicles.
- **Compiled Lean counterexamples (`PartialCycles.lean`)**:
  - `selfLoopSampleInstance` / `erratum_partialCycle_selfLoop`: a 1-location, 1-depot, 1-trip instance with strictly positive trip duration `2 = 2 * δ^max` (`δ^max = 1`) admits a 1-arc self-loop `(0, 11) → (0, 11)` and a valid `IsNetworkFlow` of cost `0` under every `DhScheme` (`short`, `medium`, `long`), whereas every feasible full schedule has cost at least `1000`.
  - `twoCycleSampleInstance` / `erratum_partialCycle_twoCycle`: a 2-location, 1-depot, 2-trip instance whose trips travel between distinct locations (`0 → 1` and `1 → 0`) with strictly positive duration `4 = 2 * δ^max` (`δ^max = 2`) and strictly positive distinct-location travel time `τ = 2` admits a directed 2-cycle `(0, 12) → (1, 12) → (0, 12)` and a valid `IsNetworkFlow` of cost `0` under every `DhScheme`, whereas every feasible full schedule has cost at least `1000`.
- **Adjusted formulation (`PartialCycles.lean`)**: Under `DhScheme.medium` or `DhScheme.long`, if `2 * δ^max < (inst.trip m).duration` for every trip `m` and `2 * δ^max < inst.tau k l` whenever `k ≠ l`, every non-depot arc strictly increases time (`partialNetworkLayer_arc_time_lt_of_medium_long`), so `partialNetworkLayer` is acyclic (`partialNetworkLayer_no_cycle_of_medium_long`) and every partial-network flow decomposes into depot-to-depot duties (`partialNetworkFlow_acyclic_to_duties`).

### 2. Section 4.2.1, Proposition 1 (`4DDD.tex:101-108`): Multi-Hop Deadheading After Duty Refinement

- **Source statement**: Proposition 1 (Section 4.2.1) states that if `p` is a non-implementable duty, then after applying Duty Refinement, `p` cannot be represented in the partially time-expanded network `G_T`. Its proof (`4DDD.tex:107`) concludes that the deadheading arc from `(l_{j*-1}^e, π_{j*-1} + τ_{j*-1})` to `l_{j*}^s` connects to `(l_{j*}^s, π_{j*})`, which exceeds `t_{j*}^s + δ^max`.
- **Note**: The proof implicitly considers only direct single-arc transitions between consecutive trips, whereas `partialNetworkLayer` allows chains of two or more deadheading arcs through intermediate locations (`k → k₁ → ⋯ → l`). Even when all trip durations and distinct-location travel times strictly exceed `2 * δ^max` and the triangle inequality holds, Duty Refinement inserts nodes only for the start and end locations of trips in `p`. Unrefined earlier time points at an intermediate location can therefore be used by a 2-hop deadheading path to underestimate the travel time twice and reach a feasible shifted start time for bottleneck trip `j*`.
- **Compiled Lean counterexample (`RefinementConvergence.lean`)**:
  - `multiHopSampleInstance` / `erratum_dutyRefinement_multiHopDh`: a 3-location, 1-depot, 4-trip instance with `δ^max = 1`, `τ k l = 3 * |k - l|` (so all trip durations and inter-location travel times are at least `3 > 2 * δ^max`, and `τ 0 2 = τ 0 1 + τ 1 2 = 6`). The duty `p = [1, 2]` is non-implementable (`earliestDep ... ⟨1, _⟩ = 8 > 7`), yet after inserting all Duty Refinement nodes (`insertDutyRefineNodes`) for `[1, 2]`, for every `DhScheme` (`short`, `medium`, `long`), `partialNetworkLayer` still admits a depot-to-depot walk traversing `[1, 2]` via the 2-hop deadhead `(0, 2) → (1, 3) → (2, 5)`.
- **Adjusted formulation (`Refinement.lean`, `RefinementConvergence.lean`)**: Restricting to walks satisfying the direct-transition condition `NoMultiHopDh` (at most one deadheading arc between consecutive trips), Duty Refinement eliminates every non-implementable duty `p` (`dutyRefinement_eliminates_direct`, `dutyRefinement_eliminates_partialNetwork`, `dutyRefinement_eliminates_aggregated`, `dutyRefinement_eliminates_tripAggregated`), establishing the finite iteration bound `ddd_iteration_bound` and `ddd_no_infinite_direct_refinement`.

### 3. Section 4.5.2 (`4DDD.tex:194, 239-242`): Cost Increase in Unguarded Post-Processing Decomposition

- **Source statement**: Section 4.5 (`4DDD.tex:194`) states that post-processing minimizes timetable deviations *"keeping the costs of the solution fixed"*, and Section 4.5.2 (`4DDD.tex:240-242`) replaces the objective of Problem (2) (Section 4.2.2) by `∑_{p ∈ P} δ_p z_p` over duties `p ∈ P` supported by a weakly connected component of the partial-network solution, subject to trip coverage (eq. (2b)) and binary selection (eq. (2c)).
- **Note**: Because Problem (2) constrains only binary selection and exact trip coverage over `P`, without either an explicit operating-cost bound or arc-flow conservation against the optimal flow `x`, switching duties inside a component can increase the number of active vehicles (pull-out/pull-in pairs) and strictly raise total operating cost above the optimal objective while achieving zero timetable deviation.
- **Compiled Lean counterexample (`PostProcessingDecomp.lean`)**:
  - `postProcessDecompSampleInstance` / `erratum_postProcessDecomp_costIncrease`: a 2-location, 1-depot, 7-trip instance with `δ^max = 1`, strictly positive trip durations, and `τ = 1` between distinct locations. Every continuous-time feasible full schedule has operating cost at least `4001` (`ppSample_opt_lower_bound`), achieved by an optimal 4-vehicle flow `x` supported in a single weakly connected component `W`, and every optimal schedule of cost `≤ 4001` has strictly positive timetable deviation (`ppSample_zeroDev_impossible_at_opt`). Yet minimizing `postProcessDecompObj` under `IsDutyDecompCover` over feasible duties `P` supported in `W` selects the zero-deviation 5-vehicle schedule `[[0, 3], [1, 6], [2], [4], [5]]` of operating cost `5003 > 4001`.
- **Adjusted formulations (`PostProcessing.lean`)**:
  - *Operating-cost bound* (`IsCostPreservingPostProcessDecomp`, `isCostPreservingPostProcessDecomp_preserves_opt`): explicitly adding `∑_{p ∈ P} cost(p) * z_p ≤ costBound` ensures the selected full schedule preserves operating cost `≤ costBound`.
  - *Arc-flow conservation* (`isFlowConservingPostProcessDecomp_preserves_cost`): enforcing `∑_{p ∈ P : p.depot = d, z_p = 1} walkAssignment(w_p, 1) ≤ x_d` for each depot `d` ensures total selected duty cost does not exceed `networkFlowCost inst layer x`.

## Source & Attribution

- **Title**: *Dynamic Discretization Discovery for the Multi-Depot Vehicle Scheduling Problem with Trip Shifting*
- **Author(s)**: R.N. van Lieshout, D.T.J. van der Schaft
- **Copyright**: Copyright © 2023 R.N. van Lieshout, D.T.J. van der Schaft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05665v1 (`arXiv:2304.05665v1`); arXiv math.OC (2023), staged snapshot dated 2023-04-12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, formulations, diagrams, optimality arguments, and convergence theorems in Sections 1–4 (`3problem.tex`, `4DDD.tex`, `Tikz/{tripArcsPartial,deadHeadArcs1..3,refinePath2,whyDecomp}.tex`), together with the exact integer-gap termination criterion in Section 5.1 (`5results.tex:24`).
- **Computational benchmarks (out of scope)**: Sections 5.2–5.5 (`Tables 1–4`, `Tikz-results/{compareDH,compareRS,bounds,gains}.tex`) and Section 6 summarize CPLEX computational experiments on synthetic Carpaneto test instances rather than mathematical theorems and are not formalized.
- **Statement discrepancies**: Three mathematical edge cases in the compiled preprint—zero-vehicle partial-network cycles when durations/travel times do not exceed `2 * deltaMax`, multi-hop deadheading persistence after Duty Refinement in Proposition 1, and operating-cost increases under unguarded post-processing duty decomposition—are documented with compiling counterexamples and proved adjusted formulations in `## Formalization Notes`.

## Module & Source Correspondence

| Module | Source section(s) | Key declarations |
|:--- |:--- |:--- |
| [`Problem.lean`](Papers/arxiv_2304_05665/Problem.lean) | Sec. 3.1 (`3problem.tex:1-53`), Problem (1) | `Trip`, `MDVSPTS`, `VehicleDuty`, `IsContinuousDutySchedule`, `IsIntDutySchedule`, `isContinuousFeasibleDuty_iff_isIntFeasibleDuty`, `exists_intFullSchedule_of_continuous`, `TimeSpaceLayer`, `IsNetworkFlow`, `networkFlowCost`, `rerouteAssignment` |
| [`Aggregation.lean`](Papers/arxiv_2304_05665/Aggregation.lean) | Sec. 3.2 (`3problem.tex:54-71`), Sec. 4.1 (`4DDD.tex:54`) | `firstMatchDh`, `latestFirstMatchDh`, `aggregatedLayer`, `aggregatedLayer_flow_cost_equiv`, `latestTripStart`, `tripAggregatedLayer`, `tripAggregatedLayer_flow_cost_equiv` |
| [`FullNetwork.lean`](Papers/arxiv_2304_05665/FullNetwork.lean) | Sec. 3.1 (`3problem.tex:6-53`) | `fullNodes`, `fullNetworkLayer`, `fullNetworkLayer_no_cycle`, `fullSchedule_to_networkFlow`, `networkFlow_to_fullSchedule`, `optimal_networkFlow_to_fullSchedule`, `nondegenerateSampleInstance_joint_feasible` |
| [`PartialNetwork.lean`](Papers/arxiv_2304_05665/PartialNetwork.lean) | Sec. 4.1 (`4DDD.tex:25-80`), Alg. 1 | `initialNodes`, `IsPartialNodeSet`, `rhoTime`, `sigmaTime`, `roundUpAfter`, `DhScheme`, `partialDhTarget`, `partialNetworkLayer`, `fullSchedule_to_partialNetworkFlow`, `fullNetworkFlow_to_partialNetworkFlow` |
| [`PartialSchemes.lean`](Papers/arxiv_2304_05665/PartialSchemes.lean) | Sec. 4.1 (`4DDD.tex:39-80`) | `partialNetworkFlow_long_to_medium`, `partialNetworkFlow_medium_to_short`, `partialNetworkLayer_aggregated_equiv`, `partialNetworkLayer_tripAggregated_equiv` |
| [`PartialCycles.lean`](Papers/arxiv_2304_05665/PartialCycles.lean) | Sec. 4.1, Figs. 2–3, Alg. 1 (`4DDD.tex:14, 27-80`) | `tikZTripArcsPartial_verified`, `tikZDhSchemes_verified`, `erratum_partialCycle_selfLoop`, `erratum_partialCycle_twoCycle`, `partialNetworkLayer_no_cycle_of_medium_long`, `partialNetworkFlow_acyclic_to_duties` |
| [`Refinement.lean`](Papers/arxiv_2304_05665/Refinement.lean) | Sec. 4.2.1 (`4DDD.tex:93-108`), Prop. 1 | `earliestDep`, `isIntFeasibleDuty_iff_earliestDep_le`, `firstBottleneck`, `dutyRefineNodes`, `insertDutyRefineNodes`, `NoMultiHopDh`, `dutyRefinement_eliminates_direct`, `dutyRefinement_eliminates_partialNetwork`, `dutyRefinement_eliminates_aggregated`, `dutyRefinement_eliminates_tripAggregated` |
| [`RefinementConvergence.lean`](Papers/arxiv_2304_05665/RefinementConvergence.lean) | Alg. 1, Sec. 4.2.1 (`4DDD.tex:109-133`), Fig. 5, Sec. 4.4, Sec. 5.1 (`5results.tex:24`) | `multiHopSampleInstance`, `erratum_dutyRefinement_multiHopDh`, `ddd_iteration_bound`, `ddd_no_infinite_direct_refinement`, `partialOptimal_feasible_duties_optimal`, `adaptiveTolerance`, `partialSchedule_epsilonOptimal_of_relativeGap_lt`, `partialOptimal_feasible_duties_optimal_of_gap_lt_one`, `tikZDutyRefinement_verified` |
| [`ComponentDecomposition.lean`](Papers/arxiv_2304_05665/ComponentDecomposition.lean) | Sec. 4.2.2 (`4DDD.tex:135-183`), Figs. 6–7 (`Tikz/whyDecomp.tex`) | `StationNode`, `solutionComponentDigraph`, `exists_unique_tripWCC_of_networkFlow`, `dutyNewRefineCount`, `IsDutyDecompCover`, `decompRefineObj`, `decompRefineObj_eq_zero_iff_all_selected_feasible`, `fewerTimePointsNodes`, `fewerIterationsNodes`, `fewerTimePoints_eliminates_selected`, `fewerIterations_eliminates_all`, `tikZWhyDecomp_verified` |
| [`ResidualReopt.lean`](Papers/arxiv_2304_05665/ResidualReopt.lean) | Sec. 4.3 (`4DDD.tex:184-186`), Alg. 1 line 15 | `restrictInstance`, `liftDuty`, `residualTripsOf`, `reoptimizeUncovered_to_fullSchedule` |
| [`PostProcessing.lean`](Papers/arxiv_2304_05665/PostProcessing.lean) | Sec. 4.5 (`4DDD.tex:192-243`), Problem (3) | `IsPostProcessFeasible`, `ppObjective`, `shiftDeviation`, `minDutyDeviation`, `exists_optimal_postProcess`, `minDutyDeviation_eq_zero_iff`, `postProcessDecompObj`, `IsCostPreservingPostProcessDecomp`, `isCostPreservingPostProcessDecomp_preserves_opt`, `isFlowConservingPostProcessDecomp_preserves_cost` |
| [`PostProcessingDecomp.lean`](Papers/arxiv_2304_05665/PostProcessingDecomp.lean) | Sec. 4.5.2 (`4DDD.tex:194, 239-242`) | `postProcessDecompSampleInstance`, `ppSample_opt_lower_bound`, `ppSample_zeroDev_impossible_at_opt`, `erratum_postProcessDecomp_costIncrease` |

## Upstream Canonical Building Blocks Reused

- `TauCeti.Combinatorics.Network.Decomposition`: `TauCeti.Assignment`, `TauCeti.ArrowWalk`, `TauCeti.excessAt`, `TauCeti.walkAssignment`, `TauCeti.WeightedWalk`, `TauCeti.PathCycleDecomposition`, `TauCeti.exists_pathCycleDecomposition`.
- `PaperLib.Combinatorics.Network.Potential`: `TauCeti.assignmentCost`, `TauCeti.walkCost`.
- `PaperLib.Optimization.Scheduling.TimeWindow`: `Scheduling.IsInTimeWindow`, `Scheduling.isInTimeWindow_iff`.
- `PaperLib.Optimization.BigM.IntervalIndicator`: `Optimization.IsBinary`, `Optimization.isBinary_iff`.
- `PaperLib.Combinatorics.Digraph.Components`: `Digraph`, `Digraph.WCC`, `Digraph.toWCC`, `Digraph.toWCC_eq_of_adj`, `Digraph.WCC.carrier`.
