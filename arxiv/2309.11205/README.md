# Model-Based Machine Learning for Assessing the Performance of Blockchain Applications (`arXiv:2309.11205`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, equations,
rough-set approximations, and asymptotic complexity analysis in Adel Albshri, Ali Alzubaidi,
and Ellis Solaiman, *A Model-Based Machine Learning Approach for Assessing the Performance of
Blockchain Applications* (`arXiv:2309.11205`, `main.tex`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Model-Based Machine Learning Approach for Assessing the Performance of Blockchain Applications*
- **Author(s)**: Adel Albshri, Ali Alzubaidi, Ellis Solaiman
- **Copyright**: Copyright © 2023 Adel Albshri, Ali Alzubaidi, Ellis Solaiman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11205 (`arXiv:2309.11205`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, equations, algorithmic specifications,
rough-set properties, normalization/error guarantees, and asymptotic complexity claims in
Sections 3 and 4.2 of `arXiv:2309.11205` (`main.tex`):

- **Section 3.1–3.2**: configuration-metric samples, Euclidean distance Eq. (1), and Algorithm 1 $k$-NN regression (sorting
  correctness, `N ⌈log₂ N⌉` comparison bound, nearest-neighbor optimality, range preservation,
  1-NN exact interpolation, global-mean identity at `k = N`, and Lipschitz prediction error).
- **Section 3.3**: ISO decay coefficient `r = 2 exp(-4m/L)`, leader update Eq. (2),
  non-leader mean difference Eq. (3), Definition 1 rough-set approximations
  and goodness function (Eqs. (4)–(8), including both formal analysis of the literal equations
  and the full Pawlak rough-set repair on reflexive and equivalence relations), Algorithm 2 state-transition invariants, and asymptotic cost bounds (`O(MN)`
  exploration, `O(RMN²)` exploitation and total cost).
- **Section 4.2**: min-max feature normalization (`[0, 1]` range guarantee, endpoint
  attainment, order preservation, positive-affine invariance, and constant-feature degeneracy)
  and Root Mean Square Error (RMSE) connected directly to `Cslib.lpNorm` and
  `Cslib.MachineLearning.empiricalRisk`.

Section 4's simulated Raft blockchain datasets, empirical 10-fold cross-validation accuracies
(92% vs. 89%), Friedman and post-hoc statistical test tables, and empirical metaheuristic
benchmark plots/tables are experimental evaluations outside formal proof scope.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2309_11205` and are re-exported by
`Papers/arxiv_2309_11205.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2309_11205/Defs.lean` | `Sample`, `euclideanDist`, `DistKey`, Algorithm 1 (`knnKeys`, `knnSortTimed`, `knnSortedKeys`, `knnNeighbors`, `knnPredict`), `featureMin`, `featureMax`, `minMaxNormalize`, `squaredLoss`, `rmse`, `mae`, `isoDecay`, `isoLeaderUpdate`, `isoMeanDiff`, `goodSalps`, `ambiguousSalps`, `isoLiteralRel`, `isoTolRel`, `isoEqvRel`, `lowerApprox`, `upperApprox`, `boundaryApprox`, `goodness`, class-family approximations, and Algorithm 2 (`IsoState`, `IsoStepConfig`, `isoStep`, `isoRun`). |
| `Papers/arxiv_2309_11205/KnnRegression.lean` | Metric properties of Eq. (1), unit-hypercube diameter `√d`, sharp min-max normalization theorems, Algorithm 1 sorting correctness & `N ⌈log₂ N⌉` comparison bound, nearest-neighbor optimality, range preservation, 1-NN interpolation, `k = N` mean identity, Lipschitz error bound, RMSE metric/empirical-risk theorems, MAE ≤ RMSE, test-set RMSE bound, and joint non-vacuity witness. |
| `Papers/arxiv_2309_11205/RoughSetISO.lean` | `isoDecay` monotonicity & convergence to `0`, Eq. (2) closed-form trajectory & box-escape note, Eq. (3) centroid reduction, formal disproofs of literal Eq. (4) (irreflexivity, non-transitivity, Eq. (3)+Eq. (4) collapse under `r ≤ 2`, failure of `lowerApprox ⊆ upperApprox`), full Pawlak rough-set theory & boundary-deletion semantics for reflexive and equivalence relations, and joint non-vacuity witness. |
| `Papers/arxiv_2309_11205/IsoComplexity.lean` | Good/ambiguous partition invariants, Algorithm 2 iteration-count and argmax `Hfit` invariants, explicit operation-count models for Algorithm 1 and Algorithm 2, `Cslib.CostIsBigO` proofs of `O(M N)` exploration and `O(R M N²)` exploitation/total cost, and end-to-end Algorithm 1 + Algorithm 2 non-vacuity witness. |
| `Papers/arxiv_2309_11205.lean` | Public re-export umbrella for the entire formalization. |

## Formalization Notes

During formalization of `arXiv:2309.11205` (`main.tex`), four
statement-level clarifications and discrepancies were identified and verified in Lean 4 under
standard Lean axioms:

1. **Definition 1, Eq. (4) (`main.tex:298-320`, `arXiv:2309.11205`) — literal relation is
   neither reflexive nor transitive and collapses when coupled with Eq. (3):**
   - Section 3.3 states *"we compute the equivalence relation $E$ of each salp"* via the strict
     inequality $l(\mathbf{S}_{i_j}, \mathbf{S}_{k_j}) < \frac{1}{2}|\mathbf{D}_{i,j} -
     \mathbf{D}_{k,j}|$. Because $l(\mathbf{S}_i, \mathbf{S}_i) = 0$ and
     $\frac{1}{2}\|\mathbf{D}_i - \mathbf{D}_i\| = 0$, the strict relation is irreflexive
     (`Papers.arxiv_2309_11205.isoLiteralRel_irrefl`) and hence never an equivalence relation
     on any nonempty swarm (`Papers.arxiv_2309_11205.isoLiteralRel_not_equivalence`).
   - Transitivity also fails for both the literal strict relation `<` and its non-strict `≤`
     tolerance relaxation (`Papers.arxiv_2309_11205.isoLiteralRel_and_isoTolRel_not_transitive_witness`).
   - Moreover, when $\mathbf{D}_i$ is computed from Eq. (3) (`\label{Diff2}`, `main.tex:287`),
     subtracting for two salps yields $\mathbf{D}_i - \mathbf{D}_k = r_1(\mathbf{S}_i -
     \mathbf{S}_k)$ (`Papers.arxiv_2309_11205.isoMeanDiff_sub_eq`), so
     $\frac{1}{2}\|\mathbf{D}_i - \mathbf{D}_k\| = \frac{|r_1|}{2} l(\mathbf{S}_i,
     \mathbf{S}_k)$. For every $|r_1| \le 2$ — including the paper's decay formula
     $r = 2 e^{-4m/L}$ (`main.tex:292`) for all $m \ge 0, L > 0$ — every literal neighborhood
     is empty (`Papers.arxiv_2309_11205.isoLiteralRel_false_of_meanDiff_abs_le_two`,
     `Papers.arxiv_2309_11205.isoLiteral_approx_collapse_of_isoDecay`). Consequently, every
     salp vacuously satisfies $E_i = \emptyset \subseteq \mathbb{S}^+$, making
     $\underline{\mathrm{Apr}}(\mathbb{S}^+) = \mathrm{univ}$,
     $\overline{\mathrm{Apr}}(\mathbb{S}^+) = \emptyset$, $\mathrm{BND}(\mathbb{S}^+) =
     \emptyset$, and $\gamma = 1$ independently of $\mathbb{S}^+$, violating the Pawlak
     inclusion $\underline{\mathrm{Apr}} \subseteq \overline{\mathrm{Apr}}$
     (`Papers.arxiv_2309_11205.isoLiteral_lowerApprox_not_subset_upperApprox_witness`).
     For $|r_1| > 2$, Eq. (4) reduces to position inequality `pos i ≠ pos k`
     (`Papers.arxiv_2309_11205.isoLiteralRel_iff_ne_of_meanDiff_gt_two`).
   - **Sharp repair:** Replacing the literal relation by its generated equivalence relation
     `isoEqvRel pos D = Relation.EqvGen (isoLiteralRel pos D)` (or any reflexive / equivalence
     relation `R`) restores the full Pawlak rough-set algebra: `lowerApprox R S ⊆ S ⊆
     upperApprox R S`, `goodness R S ∈ [0, 1]`, crispness `lowerApprox R S = upperApprox R S ↔
     boundaryApprox R S = ∅ ↔ saturated`, complement duality, S5 idempotence, exact union bridge
     between class-family and point-level approximations, and boundary-deletion semantics
     (`RoughSetISO.lean`).

2. **Leader position update, Eq. (2) (`main.tex:280-282`, `arXiv:2309.11205`) — box bounds are
   not preserved without clamping:**
   - Because $\mathbf{S}_{i_k} = \mathbf{S}_{i_{k-1}} + r^2(ub - lb) + r\,lb$ adds a strictly
     positive increment whenever $r > 0$ and $0 \le lb_c < ub_c$, coordinates strictly increase
     (`Papers.arxiv_2309_11205.isoLeaderUpdate_gt_of_pos`) and exit $[lb_c, ub_c]$ in a single
     step from $ub_c$ (`Papers.arxiv_2309_11205.isoLeaderUpdate_escapes_box`, witnessed on
     Table 1's parameter $P_1 \in [3, 15]$ in
     `Papers.arxiv_2309_11205.isoLeaderUpdate_escapes_box_witness`).

3. **Min-max normalization (`main.tex:573-581`, Tables 1 and 3, `arXiv:2309.11205`) —
   non-constant feature hypothesis:**
   - The guarantee $\widehat{v}_{u_i, a_j} \in [0, 1]$ holds cleanly whenever
     $\min_k v_{k,j} < \max_k v_{k,j}$ (`Papers.arxiv_2309_11205.minMaxNormalize_mem_Icc`).
     The denominator vanishes if and only if the feature is constant
     (`Papers.arxiv_2309_11205.minMaxNormalize_denom_eq_zero_iff_const`), which occurs for
     constant features such as $P_5 = 1$, $P_6 = 0.064$, and $P_7 = 0.001$ in Tables 1 and 3
     (`Papers.arxiv_2309_11205.minMaxNormalize_const_feature_witness`).

4. **Asymptotic complexity notation (`main.tex:387`, `arXiv:2309.11205`):**
   - Section 3.3 writes `O(RMN2)` in prose for the exploitation and total complexity of ISO;
     this is formalized cleanly as $O(R M N^2)$ via `Cslib.CostIsBigO`
     (`Papers.arxiv_2309_11205.isoExploitationCost_costIsBigO`,
     `Papers.arxiv_2309_11205.isoTotalCost_costIsBigO`).

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace.dist_eq`
  (`Mathlib.Analysis.InnerProductSpace.PiL2`), `dotProduct` (`Mathlib.Data.Matrix.Mul`),
  `Finset.inf'`/`Finset.sup'` (`Mathlib.Data.Finset.Lattice.Fold`), `Prod.Lex`
  (`Mathlib.Order.Prod.Lex.Basic`), `Real.exp` and `Real.tendsto_exp_atBot`
  (`Mathlib.Analysis.Complex.Exponential`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`),
  `Relation.EqvGen` (`Mathlib.Logic.Relation`), and `LipschitzWith`
  (`Mathlib.Topology.EMetricSpace.Lipschitz`).
- **Cslib**: `Cslib.Algorithms.Lean.TimeM.mergeSort`, `mergeSort_correct`, and `mergeSort_time`
  (`Cslib.Algorithms.Lean.MergeSort.MergeSort`).
- **CslibFrontier**: `Cslib.lpNorm`, `Cslib.lpNorm_two`, `Cslib.lpNorm_const_mul`, and
  `Cslib.lpNorm_le_lpNorm_of_exponent_le` (`CslibFrontier.Foundations.Analysis.LpNorm`);
  `Cslib.MachineLearning.empiricalRisk` and `empiricalRisk_eq_sum_div`
  (`CslibFrontier.MachineLearning.LossMinimization.Basic`); and `Cslib.CostIsBigO` and
  `Cslib.CostIsBigO.of_le_nat` (`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`).
