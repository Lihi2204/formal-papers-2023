# Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem (`arXiv:2310.04471v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, neighborhood search algorithms, correctness proofs, complexity bounds, instance coloring constructions, and repaired minor source discrepancies from `arXiv:2310.04471v2` (`sn-article.tex`).

All formalization modules are verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or open-conjecture axioms are used.

## Source & Attribution

- **Title**: *Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem*
- **Author(s)**: Renan F. F. da Silva, Yulle G. F. Borges, Rafael C. S. Schouery
- **Copyright**: Copyright © 2023 Renan F. F. da Silva, Yulle G. F. Borges, Rafael C. S. Schouery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04471 (`arXiv:2310.04471v2`); arXiv cs.AI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Foundations Used

Paper-independent combinatorial and optimization foundations constructed for reuse reside in `PaperLib/`:

- [`AlternatingColorPerm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/AlternatingColorPerm.lean): alternating-color list permutations (`HasNonAdjColorPerm`, `Finset.HasNonAdjColorPerm`), most-frequent-color threshold characterization (`|B^g| ≤ ⌈|B|/2⌉` / `2 * |B^g| ≤ |B| + 1`), tight colors, and insertion preservation criteria.
- [`ColoredBinPacking.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Combinatorial/ColoredBinPacking.lean): `Optimization.CBPPInstance`, `IsPattern`, `resCap`, continuous lower bound `l1Bound`, feasible `CBPPPacking`, `patternFinset`, and the KGG extended formulation (`kggObj`, `IsKggRelaxSol`, `IsKggIntegralSol`, `toKggIntegralSol`, `l1Bound_le_kggRelax`).

## Module Map (`Papers/arxiv_2310_04471`)

Modules under [`Papers/arxiv_2310_04471/`](Papers/arxiv_2310_04471/) (all in `namespace Papers.arxiv_2310_04471`):

| Module | Role |
|---|---|
| [`Defs.lean`](Papers/arxiv_2310_04471/Defs.lean) | Paper notations (`binOf`, `binIdxOf`), exponential pattern count (`2^n`), Lemma 1 (`cbpp_lemma1`), lexicographic objective `objH`, and multiset/pair cancellation lemmas |
| [`Auxiliary.lean`](Papers/arxiv_2310_04471/Auxiliary.lean) | Section 4 Auxiliary Algorithm (`alg:MoveItem`): `auxMoveRelaxed`, `auxMovePrev`, `auxMoveFix`/`auxMoveOne`/`auxMoveAlg`, exact optimality, and two-sided `Θ(|I| + |B|)` step bounds (`auxMoveAlg_steps_theta`) |
| [`InitialHeuristics.lean`](Papers/arxiv_2310_04471/InitialHeuristics.lean) | Re-export module for Section 5 initial construction heuristics |
| [`InitialHeuristics/BestFit.lean`](Papers/arxiv_2310_04471/InitialHeuristics/BestFit.lean) | Section 5.1 `PackInv` invariant, Best Fit, and Best Fit Decreasing (`bfdPacking`) |
| [`InitialHeuristics/BfdLowerBound.lean`](Papers/arxiv_2310_04471/InitialHeuristics/BfdLowerBound.lean) | Section 5.2 parametric witness `bfdBadInstance` (`OPT = 1`, `BFD = n / 2`) |
| [`InitialHeuristics/GoodOrdering.lean`](Papers/arxiv_2310_04471/InitialHeuristics/GoodOrdering.lean) | Section 5.2 Good Ordering (`goodOrdering`, `goodOrderingPacking`) achieving `1` bin on `bfdBadInstance` |
| [`InitialHeuristics/Mbs.lean`](Papers/arxiv_2310_04471/InitialHeuristics/Mbs.lean) | Section 5.3 Minimum Bin Slack (`mbsSearch`), `MMBS'` (`mmbsPrimePacking`), and `MMBS'+GO` |
| [`InitialHeuristics/HardBfd.lean`](Papers/arxiv_2310_04471/InitialHeuristics/HardBfd.lean) | Section 5.4 Hard BFD (`alg:HardBFD`): temporary-bin color invariant, `hardBfdPacking`, and `O(n^2)` work bound |
| [`InitialHeuristics/TwoByTwo.lean`](Papers/arxiv_2310_04471/InitialHeuristics/TwoByTwo.lean) | Section 5.5 Two-by-Two (`alg:TwoByTwo`): `twoByTwoScore`, color-class decomposition, `twoByTwoPacking`, and two-sided `Θ(n^2)` bounds (`twoByTwoStats_univ_theta`) |
| [`MoveNeighborhoods.lean`](Papers/arxiv_2310_04471/MoveNeighborhoods.lean) | Generalized tight color `tightColorOver`, two-item insertion equivalence, and generalized `auxMoveOverAlg` |
| [`MoveItem.lean`](Papers/arxiv_2310_04471/MoveItem.lean) | Section 6.2.1 Move-Item neighborhood (`moveItemQuad`, linear-time `moveItemFast`, dominance, `moveItemFast_steps_theta`, `bestMoveItemPacking`) |
| [`AuxBridges.lean`](Papers/arxiv_2310_04471/AuxBridges.lean) | Formal equivalence and linear-step bridges reducing `alg:HardBFD` and `alg:TwoByTwo` temporary-bin searches to `auxMoveAlg` / `auxMoveOverAlg` |
| [`MoveTwoToOne.lean`](Papers/arxiv_2310_04471/MoveTwoToOne.lean) | Section 6.2.3 Move-Two-to-One neighborhood (`IsValidMoveTwoToOne`, `applyMoveTwoToOne`, `moveTwoToOneFast`, two-sided `Θ(n^2)` bounds `moveTwoToOneFast_steps_theta`) |
| [`SwapItems.lean`](Papers/arxiv_2310_04471/SwapItems.lean) | Section 6.2.2 Swap-Items neighborhood: Fleszar–Hindi `swapItemOld` (`alg:SwapItemOld`), Algorithm 5 (`alg:SwapItem`), Lemma 2 (`lemma_swap_correct`), and tie-break counterexample |
| [`SwapAndMove.lean`](Papers/arxiv_2310_04471/SwapAndMove.lean) | Section 6.2.4 Swap-and-Move moves, removable items, tight-color DP `prev` tables (`swapAndMovePrevTight`, repaired `swapAndMovePrevByColor`), and start index |
| [`SwapAndMoveSearch.lean`](Papers/arxiv_2310_04471/SwapAndMoveSearch.lean) | Section 6.2.4 (`alg:SwapAndMove`) scan loop, optimality, equivalence of repaired search, and `O(|B_max|)` per-swap scan bound |
| [`SwapAndMoveErratum.lean`](Papers/arxiv_2310_04471/SwapAndMoveErratum.lean) | Parameterized counterexample family (`nonTightPrevInst`, `nonTightPrevPacking`) showing literal `prev` fails `O(log |I'| + |B_max|)` |
| [`Vns.lean`](Papers/arxiv_2310_04471/Vns.lean) | Sections 6.2.2 & 6.3–6.5: canonical `bestSwapItemPacking`, Shake Subroutines 1–2, VND with increasing-cost `vnsNeighborhoods`, outer `vnsAlg` (`alg:VNS`), and `vnsAlg_fin3_optimal` |
| [`MatheuristicGrasp.lean`](Papers/arxiv_2310_04471/MatheuristicGrasp.lean) | Section 7 Stage C GRASP pattern selection (`graspBuild`), sub-instance reduction (`subInstance`), and randomized Two-by-Two (`randTwoByTwoPacking`) |
| [`Matheuristic.lean`](Papers/arxiv_2310_04471/Matheuristic.lean) | Section 7 Matheuristic (`PatternPool`, Stage A `mhStageA`, Stage B `IsRestrictedKggRelaxSol` + `L₁` sandwich, Stage C `partialVndPacking` / `mhStageC`, outer `mhLoop`, non-vacuity) |
| [`InstanceColorings.lean`](Papers/arxiv_2310_04471/InstanceColorings.lean) | Section 8 benchmark colorings (`Uniform` tight-avoiding for `Q ∈ {2, 5, 20}`, `Q2H`, `QN`), BPP optimality reductions, and exact 3-partition optimality (`FalkenauerT`, `Random25to50`) |

## Source Correspondence (`sn-article.tex`, `arXiv:2310.04471v2`)

| Source Section / Item | Source Location | Formalization |
|---|---|---|
| Section 2: CBPP & KGG formulation, `|𝒫| = 2^n` | `sn-article.tex:100-111` | `ColoredBinPacking.lean`, `Defs.lean` (`exponential_pattern_count`) |
| Section 3: Notations & **Lemma 1** | `sn-article.tex:112-123` | `Defs.lean` (`binOf`, `binIdxOf`, `cbpp_lemma1`) |
| Section 4: **Algorithm 1** (`alg:MoveItem`) | `sn-article.tex:124-185` | `Auxiliary.lean` (`auxMoveAlg`, `auxMoveAlg_correct`, `auxMoveAlg_steps_theta`) |
| Section 5.1: Best Fit Decreasing (BFD) | `sn-article.tex:190-194` | `InitialHeuristics/BestFit.lean` |
| Section 5.2: Good Ordering & `OPT = 1`, `BFD = n/2` | `sn-article.tex:195-199` | `InitialHeuristics/BfdLowerBound.lean`, `InitialHeuristics/GoodOrdering.lean` |
| Section 5.3: MBS / MMBS' / MMBS'+GO | `sn-article.tex:200-208` | `InitialHeuristics/Mbs.lean` |
| Section 5.4: **Algorithm 2** (`alg:HardBFD`) | `sn-article.tex:209-248` | `InitialHeuristics/HardBfd.lean`, `AuxBridges.lean` |
| Section 5.5: **Algorithm 3** (`alg:TwoByTwo`) | `sn-article.tex:249-293` | `InitialHeuristics/TwoByTwo.lean`, `AuxBridges.lean` |
| Section 6.1: Objective function `H` | `sn-article.tex:298-306` | `Defs.lean` (`resVec`, `objH`) |
| Section 6.2.1: Move-Item neighborhood | `sn-article.tex:308-314` | `MoveNeighborhoods.lean`, `MoveItem.lean` |
| Section 6.2.2: **Algorithms 4–5** (`alg:SwapItemOld`, `alg:SwapItem`), **Lemma 2** (`lemma::swap`) | `sn-article.tex:315-399` | `SwapItems.lean` (`lemma_swap_correct`, `swapItem_nonincreasing_tiebreak_counterexample`), `Vns.lean` |
| Section 6.2.3: Move-Two-to-One neighborhood | `sn-article.tex:400-402` | `MoveNeighborhoods.lean`, `MoveTwoToOne.lean` |
| Section 6.2.4: **Algorithm 6** (`alg:SwapAndMove`) | `sn-article.tex:403-463` | `SwapAndMove.lean`, `SwapAndMoveSearch.lean`, `SwapAndMoveErratum.lean`, `Vns.lean` |
| Section 6.3–6.5: Shake, VND, **Algorithm 7** (`alg:VNS`), Neighborhood Ordering | `sn-article.tex:464-518` | `Vns.lean` (`shakeSub1Run`, `shakeSub2`, `vndLoop`, `vnsLoop`, `vnsAlg`, `vnsAlg_fin3_optimal`) |
| Section 7: Matheuristic (MH Stages A, B, C) | `sn-article.tex:519-537` | `MatheuristicGrasp.lean`, `Matheuristic.lean` (`PatternPool`, `mhStageA`, `IsRestrictedKggRelaxSol`, `mhStageC`, `mhLoop`) |
| Section 8: Instance colorings (`Q2H`, `Uniform`, `QN`) & 3-partition optimality | `sn-article.tex:544-564, 618` | `InstanceColorings.lean` |

### Computational Benchmark Figures and Tables (Section 8)

Section 8 also contains empirical performance-profile figures (`AI.png`, `Random25to50.png`, `Random10to80.png` at `sn-article.tex:573-597`), the Nemenyi statistical test diagram (`Statistic1.png` at `sn-article.tex:609-614`), and empirical computational comparison tables (`BPPTable.tex`, `RandomTable.tex`, `exactsTable.tex`). Those plots and tables record experimental benchmark timings and rankings across heuristic solvers and do not introduce mathematical definitions or theorems omitted from the formalization; all mathematical instance-coloring constructions (`Q2H`, `Uniform`, `QN`) and exact optimality properties (`FalkenauerT`, `Random25to50`) described in Section 8 are formalized in [`InstanceColorings.lean`](Papers/arxiv_2310_04471/InstanceColorings.lean).

## Formalization Notes

Two minor repairable statement discrepancies in `arXiv:2310.04471v2` (`sn-article.tex`) were identified, countered on explicit CBPP instances, and repaired in the formalization:

1. **Equal-weight tie-breaking in Algorithm 5 (`alg:SwapItem`, `sn-article.tex:350`)**: The input specification states breaking equal-weight ties by non-increasing residual capacity `res(B(i))`, whereas the surrounding text (`sn-article.tex:343`) and the proof of Lemma 2 (`sn-article.tex:390-392`) use non-decreasing residual capacity. Under the non-increasing tie-break, `swapItemRun` can miss a strictly improving swap on equal-weight items in distinct-capacity bins (`Papers.arxiv_2310_04471.swapItem_nonincreasing_tiebreak_counterexample` in `SwapItems.lean`), whereas breaking equal-weight ties by non-decreasing residual capacity yields the optimality guarantee (`Papers.arxiv_2310_04471.lemma_swap_correct` in `SwapItems.lean`).
2. **DP jump table `prev` key in Algorithm 6 (`alg:SwapAndMove`, `sn-article.tex:410-412, 428`)**: The table `prev` tests `tight(B(I'[i]))` rather than the item color `c_{I'[i]}`. When items of color `t_i` belong to non-tight bins of size `2`, `prev[l] = l - 1` throughout that block and the scan takes linear steps (`Papers.arxiv_2310_04471.swapAndMove_nonTight_prev_exact` and `Papers.arxiv_2310_04471.swapAndMove_nonTight_prev_linear_scan` in `SwapAndMoveErratum.lean`). Keying `prev` directly by item color (`Papers.arxiv_2310_04471.swapAndMovePrevByColor` in `SwapAndMove.lean`) returns the identical candidate (`Papers.arxiv_2310_04471.swapAndMoveScanByColor_fst_eq`) while restoring the `O(|B_max|)` per-swap scan bound (`Papers.arxiv_2310_04471.swapAndMoveScanByColor_steps_le` and `Papers.arxiv_2310_04471.swapAndMoveByColor_totalSteps_le` in `SwapAndMoveSearch.lean`).

Additionally, the following standard modeling choices are documented for clarity:

3. **VNS neighborhood order (`sn-article.tex:306, 400-463, 517`)**: While the Section 6.2 overview sentence (`sn-article.tex:306`) lists Swap-and-Move before Move-Two-to-One, Sections 6.2.1–6.2.4 present Move-Two-to-One before Swap-and-Move and Section 6.5 (`sn-article.tex:517`) specifies using the presentation and increasing-cost order; `vnsNeighborhoods` in `Vns.lean` uses `[moveItemOp, swapItemOp, moveTwoToOneOp, swapAndMoveOp]` (with `vndLoop` and `vnsLoop` polymorphic over any neighborhood list).
4. **Complexity bounds and randomized/timed procedures**: Prose `Θ(·)` runtime statements in Sections 4, 5.5, 6.2.1, and 6.2.3 are formalized as explicit two-sided step/evaluation bounds (`auxMoveAlg_steps_theta`, `twoByTwoStats_univ_theta`, `moveItemFast_steps_theta`, and `moveTwoToOneFast_steps_theta`). Randomized choices and wall-clock time limits in Shake (`sn-article.tex:464-472`), VNS (`sn-article.tex:476`), Stage B restricted LP solving (`sn-article.tex:526`), and Stage C GRASP/randomized Two-by-Two (`sn-article.tex:528-537`) are abstracted via deterministic selector/oracle parameters (`pickItem`, `pickMove`, `pickBins`, `useSub1`, `solveLp`, `orderCands`, `pickTopMove`) and discrete fuel budgets (`outerFuel`, `innerFuel`, `mhFuel`, `vndFuel`).
