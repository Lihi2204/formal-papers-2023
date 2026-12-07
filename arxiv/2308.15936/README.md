# Jaccard-Constrained Dense Subgraph Discovery (`arXiv:2308.15936v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Jaccard-constrained dense subgraph discovery*
- **Author(s)**: Chamalee Wickrama Arachchi, Nikolaj Tatti
- **Copyright**: Copyright © 2023 Chamalee Wickrama Arachchi, Nikolaj Tatti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15936v1 (`arXiv:2308.15936v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all theoretical definitions, examples, algorithms, complexity reductions, and running-time analyses in Chamalee Wickrama Arachchi and Nikolaj Tatti, *"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936v1`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2308_15936`. The formalization directly reuses upstream library carriers and theorems:

- `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`) and `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`).
- `Cslib.Probability.jaccard` (`CslibFrontier.Probability.Jaccard`) for the Jaccard similarity index `J(A, B)` (with `J(∅, ∅) = 1`).
- `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.IndependentSet_npHard`, and `Turing.MultiTapeTM.ComputableInPolyTime` (`CslibFrontier.Computability.*`) for polynomial-time many-one reductions and `NP`-hardness.
- `Cslib.DataStructure.PriorityQueue.IndexedMinPQ` and `Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory.opCost` (`CslibFrontier.DataStructure.PriorityQueue.*`) for the grouped priority-queue data structure and its verified `O(log n)` heap-operation cost.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2308_15936.Defs` | Induced edges/degrees, subgraph density `d(S)`, pairwise Jaccard sum, objective `q(S; λ)`, Section 2 extreme regimes (`λ = 0` and large `λ`), and decision problem `JWDS` with canonical encoding `encJWDSInstance`. |
| `Papers.arxiv_2308_15936.Example` | Concrete formalization of Example 1 (`ex:toy-soft`, `fig:toy`): 3 graph snapshots on 6 vertices, exact edge counts, densities, pairwise Jaccard similarities, score `4.67 = 467/100`, and `JWDS` membership witness. |
| `Papers.arxiv_2308_15936.ThreeDM2` | 2-bounded 3-set packing (`ThreeDM2`, `encThreeDM2Instance`), non-degenerate `K₄`-dual witnesses (`k4Dual`), and 3-regularization gadgets for `IndependentSet → ThreeDM2`. |
| `Papers.arxiv_2308_15936.ThreeDM2Reduction` | Correctness and polynomial-time computability of `IndependentSet → ThreeDM2`, establishing `threeDM2_npHard`. |
| `Papers.arxiv_2308_15936.NPHardnessGadgets` | `ThreeDM2 → JWDS` reduction construction (`threeDM2ToJWDS`), star-graph density and local optimality bounds, block decompositions, and canonical score formula (`canonical_score_eq`). |
| `Papers.arxiv_2308_15936.NPHardnessPolyTime` | Proof that `threeDM2ToJWDS` is computable in polynomial time (`computableInPolyTime_threeDM2ToJWDS`). |
| `Papers.arxiv_2308_15936.NPHardness` | Exact reduction equivalence (`threeDM2ToJWDS_mem_iff`), **Proposition 1** (`jwds_npHard`), and `eq_cond_literal_counterexample`. |
| `Papers.arxiv_2308_15936.Algorithms` | Repaired Equation (2) (`jwdsScoreRat_erase_sub`, `jwdsScore_erase_sub`), `eq_gain_literal_counterexample`, membership-signature grouping (`membershipSig`, `snapshotGroups`, `groupMembers`, `groupJaccardGain`), Algorithm 1 (`itrPass`, `itrRun`), and Algorithm 2 (`grdTrace`, `grdRun`). |
| `Papers.arxiv_2308_15936.Complexity` | Concrete `GroupedPQState` backed by `IndexedMinPQ.State`, invariant preservation and optimality (`selectInSnapshot_optimal`, `selectGlobal_optimal`, `deleteVertex_inv`), exact edge-peeling double-counting, **Propositions 2 & 3** (exact non-asymptotic and `Asymptotics.IsBigO` bounds, including `grdFullTotalCost` with initial heap/cache setup), and `toyGraphs_groupedPQ_witness`. |
| `Papers.arxiv_2308_15936.ComplexityMemory` | Word-RAM memory invariant (`MemInv`), `findMinProg`, `selectInSnapshotProg`, `selectGlobalProg`, `initMemProg`, and `deleteVertexProg` executing `GroupedPQState` heap operations as `Memory.Prog`s over `Cslib.DataStructure.Memory.spec w` backed by `BinaryHeap.Memory`. |
| `Papers.arxiv_2308_15936.ComplexityExec` | Full imperative `Memory.Prog` drivers `grdMemExecProg` and `itrPassMemExecProg` over `Memory.spec w`, `ValidHistory` and step-counting bounds on `(Memory.spec w).totalCost Memory.charge`, non-asymptotic and uniform `Asymptotics.IsBigO` bounds for **Propositions 2 & 3**, and `toyGraphs_mem_witness`. |

## Main Results

All declarations below are inside `namespace Papers.arxiv_2308_15936`:

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 2, Problem 1 (`main.tex:653-717`) | `subgraphDensity`, `jwdsScore`, `JWDS`, `mem_JWDS_iff_real`, `isMax_jwdsScore_zero_iff`, `jwdsScore_const`, `sum_inducedEdgeCount_eq_weighted`, `eq_of_isMax_jwdsScore_large_lam`, `eq_of_isMax_jwdsScore_sum_edges` | Defines `JWDS` and proves the two extreme regimes: at `λ = 0`, maximizing `q(S; 0)` decomposes into independent densest-subgraph problems; for `λ > (∑_i |E_i|) / 2` (and in particular `λ = ∑_i |E_i|` when `∑_i |E_i| > 0`), every maximizer is constant (`S_i = S_j` for all `i, j`), reducing to densest common subgraph on the flattened edge-multiplicity graph. |
| Example 1 (`ex:toy-soft`, `fig:toy`, `main.tex:507-625`) | `ToyExample.toy_edge_counts`, `ToyExample.toy_densities`, `ToyExample.toy_totalDensity`, `ToyExample.toy_jaccard`, `ToyExample.toy_score`, `ToyExample.toyInstance_mem_JWDS` | Verifies densities `4/4 = 1`, `6/4 = 3/2`, `8/5` (sum `41/10 = 4.1`), Jaccard indices `3/5`, `4/5`, `1/2`, total score `4.67 = 467/100` at `λ = 0.3`, and `toyInstance ∈ JWDS`. |
| Proposition 1 (`prop:np2`, `main.tex:727-801`) | `threeDM2_npHard`, `threeDM2ToJWDS_mem_iff`, `computableInPolyTime_threeDM2ToJWDS`, `polyTimeReducible_ThreeDM2_JWDS`, `jwds_npHard` | Proves `NPHard encJWDSInstance JWDS` via a self-contained polynomial-time reduction chain `IndependentSet → ThreeDM2 → JWDS` (using the repaired sharp threshold `T₃*`; see Formalization Notes). |
| Algorithm 1 (`Itr`, `alg:soft-1`, `main.tex:829-850`) | `itrUpdateSnapshot`, `itrPass`, `itrRun`, `itrPass_score_ge`, `itrPass_score_lt_of_ne`, `itrRun_score_ge`, `itrRun_fixedPoint` | Concrete iterative greedy-peeling algorithm with monotonic score improvement and guaranteed fixed-point termination. |
| Algorithm 2 (`Grd`, `alg:soft-2`, `main.tex:862-871`) | `bestPairGlobal`, `bestPairGlobal_spec`, `grdTrace`, `grdTrace_length`, `grdRun`, `grdRun_mem_trace`, `grdRun_score_ge_trace` | Concrete simultaneous greedy-peeling algorithm performing `k n` deletions and returning the highest-scoring visited state. |
| Equation (2) & Grouping (`eq:gain`, `main.tex:875-895`) | `jwdsScoreRat_erase_sub`, `jwdsScore_erase_sub`, `jaccard_erase_eq_counter`, `jaccardGain_eq_groupJaccardGain`, `score_erase_le_groupRep`, `jwdsScoreRat_erase_sub_eq_candidateDelta` | Exact single-vertex deletion score difference (with `λ` restored; see Formalization Notes) and proof that vertices with identical membership signatures share identical Jaccard gains, so the minimum-degree vertex in each group is optimal. |
| Proposition 2 (`prop:soft1`, `main.tex:898-930`) | `GroupedPQState.selectGlobal_optimal`, `GroupedPQState.deleteVertex_inv`, `sum_inducedDeg_grdDeletionSteps`, `grd_runningTime_le`, `grdFull_runningTime_isBigO`, `grdFull_runningTime_isBigO_worstCase`, `grdMemExecProg_run`, `grdMem_runningTime_isBigO`, `grdMem_runningTime_isBigO_worstCase` | Exact correctness of `GroupedPQState` and its imperative `BinaryHeap.Memory` execution `grdMemExecProg` (including initial heap setup), exact edge-peeling sum `∑ deg = m`, and `O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` / `O(n² k² + m (log₂ n + 1) + k³ n)` bounds both analytically and on `(Memory.spec w).totalCost Memory.charge`. |
| Proposition 3 (`prop:soft2`, `main.tex:935-944`) | `GroupedPQState.selectInSnapshot_optimal`, `sum_inducedDeg_itrPassSteps_le`, `itrPass_runningTime_le`, `itrPass_runningTime_isBigO`, `itrPass_runningTime_isBigO_worstCase`, `itrPassMemExecProg_run`, `itrPassMem_runningTime_isBigO`, `itrPassMem_runningTime_isBigO_worstCase`, `toyGraphs_groupedPQ_witness`, `toyGraphs_mem_witness` | Exact correctness and running-time bounds for one outer iteration of `Itr` (both functionally and via imperative `itrPassMemExecProg` on `Memory.spec w`), matching `O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` and `O(n² k² + m (log₂ n + 1) + k³ n)`, plus joint witnesses on Example 1. |

## Formalization Notes

During formalization of `arXiv:2308.15936v1`, two display equations in `main.tex` required minor algebraic repairs so that the surrounding arguments and theorems hold verbatim; in both cases the headline propositions remain true and are proved in full, and public counterexamples to the literal printed formulas are included under standard Lean axioms. In addition, two informal modeling conventions in `main.tex` are made explicit below.

1. **Threshold term `T₃` in Equation (1) (`eq:cond`, `main.tex:751-752` and `main.tex:788-790`)**:
   In the proof of Proposition 1 (`prop:np2`), Equation (1) prints
   `T₃ = 3 λ C(2r, 2) + 8 λ p + 4 λ r / 5`,
   which omits the denominator `5` on the first two terms and uses the loose inequality `a + b ≤ 2r` in place of the exact counting constraint `3a + 2b ≤ 2r` (where `a` is the number of vertices chosen in 3 snapshots and `b` is the number chosen in 2 snapshots out of `2r` snapshots total). Under the exact identity
   `∑_{x} C(mult(x), 2) = 3a + b`, the constraint `3a + 2b ≤ 2r` yields `3a + b ≤ r + (3/2) a`, which for `a ≤ 2p` gives the sharp maximum `r + 3p` (achieved by the matching construction at `main.tex:795-799` with `a = 2p`, `b = r - 3p`). The exact repaired threshold is therefore
   `T₃* = (3/5) λ C(2r, 2) + (6/5) λ p + (2/5) λ r` (`jwdsReductionT3`).
   The theorem `Papers.arxiv_2308_15936.eq_cond_literal_counterexample` proves on the non-degenerate yes-instance `k4Dual 1` (`r = 6`, `ℓ = 4`, `p = 1`) that `k4Dual 1 ∈ ThreeDM2` and `threeDM2ToJWDS (k4Dual 1) ∈ JWDS` with `T₃*`, whereas every subgraph sequence falls strictly below both the literal printed `T₁ + T₂ + eqCondLiteralT3 (k4Dual 1)` and its `/5`-scaled variant `T₁ + T₂ + eqCondScaledT3 (k4Dual 1)`. Using `jwdsReductionT3`, Proposition 1 (`Papers.arxiv_2308_15936.jwds_npHard`) holds in full.

2. **Weight factor `λ` in Equation (2) (`eq:gain`, `main.tex:880`)**:
   Equation (2) prints the single-vertex deletion score difference as
   `q(S') - q(S) = (|E(S_i)| - deg v) / (|S_i| - 1) - |E(S_i)| / |S_i| + ∑_{j ≠ i} (J(S_i \ {v}, S_j) - J(S_i, S_j))`,
   omitting the multiplicative weight `λ` before the Jaccard-difference sum. The theorem `Papers.arxiv_2308_15936.eq_gain_literal_counterexample` exhibits a concrete 2-snapshot, 2-vertex instance with `λ = 2` where the left-hand side is `-1` while the literal unscaled right-hand side evaluates to `-1/2`. The repaired identities `Papers.arxiv_2308_15936.jwdsScoreRat_erase_sub` and `Papers.arxiv_2308_15936.jwdsScore_erase_sub` restore the factor `λ`, and all grouping and running-time results in `Algorithms.lean`, `Complexity.lean`, and `ComplexityExec.lean` follow cleanly.

3. **Large-`λ` threshold for the DCS extreme regime (`main.tex:705-709`)**:
   Section 2 informally describes the large-`λ` regime by writing "when `λ` is very large, say `λ = ∑ m_i`". The theorem `Papers.arxiv_2308_15936.eq_of_isMax_jwdsScore_large_lam` establishes that every maximizer is constant across all snapshots whenever `λ > (∑_i |E_i|) / 2` (by comparing against the union `⋃_i S_i`), and `Papers.arxiv_2308_15936.eq_of_isMax_jwdsScore_sum_edges` specializes directly to `λ = ∑_i |E_i|` under the non-emptiness condition `∑_i |E_i| > 0` (when `∑_i |E_i| = 0`, `λ = 0` yields zero objective for every subset sequence, so unequal subsets also achieve the maximum).

4. **RAM operation-count and imperative `Memory.spec w` models in Propositions 2 and 3 (`main.tex:898-944`)**:
   `Complexity.lean` proves the analytical operation-count bounds `grdTotalCost` (peeling trace only, matching `main.tex:909-926`), `grdFullTotalCost` (including initial `k n · opCost n + k² + kn + 2m` setup), and `itrPassTotalCost` (including the `k n (k + 2 · opCost n)` reset cost) using `BinaryHeap.Memory.opCost n ≤ 14 (Nat.log 2 n + 1)`. Complementing this, `ComplexityMemory.lean` and `ComplexityExec.lean` implement `GroupedPQState` as genuine imperative `Memory.Prog` programs (`grdMemExecProg`, including `initMemProg`, and `itrPassMemExecProg`, including `initSubsetsMemProg`) over `Cslib.DataStructure.Memory.spec w` backed by `BinaryHeap.Memory`, proving `ValidHistory`, step-by-step greedy optimality, edge-peeling double-counting, and non-asymptotic / `Asymptotics.IsBigO` bounds on `(Memory.spec w).totalCost Memory.charge`. In `Memory.Prog`, all binary-heap allocations, insertions, min-queries, arbitrary-handle deletions, and key decreases are charged directly against `Memory.spec w` (via `BinaryHeap.Memory`, bounded per step by `grdMemStepCost`), while rational Jaccard-gain and scalar-cache values in `GroupedPQState` are kept as exact `ℚ`/`ℕ` state fields (their `O(k)` per-step and per-group updates are accounted for in `Complexity.lean`'s `deletionStepCost`). Both `JWDSRuntimeInput` and `JWDSMemInput` use explicit non-emptiness guards `1 ≤ k`, `1 ≤ n` and `Nat.log 2 n + 1` in place of `log n`, and `JWDSMemInput` assumes sufficient `w`-bit word capacity `Fits w (s₀.frontier + (k + 2 k² n) (1 + BinaryHeap.space n))`.
