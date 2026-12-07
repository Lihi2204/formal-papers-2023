# Achieving Long-term Fairness in Submodular Maximization through Randomization (`arXiv:2304.04700v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Achieving Long-term Fairness in Submodular Maximization through Randomization*
- **Author(s)**: Shaojie Tang, Jing Yuan, Twumasi Mensah-Boateng
- **Copyright**: Copyright © 2023 Shaojie Tang, Jing Yuan, Twumasi Mensah-Boateng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04700 (`arXiv:2304.04700v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, and remarks of `arXiv:2304.04700v1` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2304_04700`.

The paper studies monotone submodular maximization under a cardinality budget $b$ and group-fairness bounds $\alpha_t \le \mathbb{E}[|S \cap V_t|] \le \beta_t$ across $m$ groups $V_1, \dots, V_m$ (Problem **P.0**):

- **Section 2**: Formulates **P.0** and proves **Lemma 1** that **P.0** is NP-hard by reduction from cardinality-constrained monotone submodular maximization (CCMSM, **Definition 1**).
- **Section 3**: Introduces the multilinear extension relaxation **P.1** over polytope $B$, proves the correlation-gap bound **Lemma 2** ($F(y^*) \ge (1 - 1/e)\,\mathrm{OPT}$), proves **Theorem 1** via Continuous Greedy and 3-phase Pipage Rounding ($f(A) \ge (1 - 1/e)^2\,\mathrm{OPT}$ with $|A| \le b$ and $\lfloor \alpha_t \rfloor \le |A \cap V_t| \le \lceil \beta_t \rceil$), proves **Remark 1** for integer quotas, proves **Lemma 3** for the deterministic relaxation **P.2**, constructs the matroid constraint **P.3**, and proves **Theorem 2** (the Section 3.3 Fast Greedy $(1 - 1/e)^2 / 2$-approximation theorem).
- **Section 4**: Formulates **Dual of P.0**, `SubMax` (**Definition 2**), and **Poly-sized Dual/Primal of P.0**, constructs an explicit Distorted Continuous Greedy + Pipage Rounding $(1 - 1/e)$-approximation oracle for `SubMax`, proves a dimension-only Cramer vertex bound and central-cut Ellipsoid feasibility test with dyadic binary search, and establishes **Theorem 3** unconditionally (including for arbitrary overlapping groups).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2304_04700/Defs.lean` | Problems **P.0**, **P.1**, **P.2**, **P.3**, multilinear extension `multilinearExt`, polytope `polytopeB`, **Dual of P.0**, `subMaxObjective`, **Poly-sized Dual/Primal of P.0**, and compactness/existence theorems. |
| `Papers/arxiv_2304_04700/NPHardness.lean` | Abstract equivalence between CCMSM and single-group **P.0**, plus formal `Cslib.Complexity.NPHard` proofs `coverageCCMSM_npHard` and **Lemma 1** (`p0_npHard`) via `VertexCover_npHard`. |
| `Papers/arxiv_2304_04700/Multilinear.lean` | Multilinear extension calculus, second-difference submodularity inequalities, correlation gap (`correlation_gap`), and **Lemma 2** (`lemma_1`). |
| `Papers/arxiv_2304_04700/ContinuousGreedyPipage.lean` | Discrepancy witness `alg1_unscaled_leaves_polytope`, repaired discrete Continuous Greedy (`continuousGreedyAlg`), continuous-time ODE analysis, 3-phase Pipage Rounding (`pipageRound`), **Theorem 1** (`theorem_1`, `theorem_1_discrete`, `theorem_1_of_ode`), **Remark 1** (`remark_1`), and `section3_nonvacuity_witness`. |
| `Papers/arxiv_2304_04700/FastGreedy.lean` | **Lemma 3** (`lemma_2`), matroid construction `p3Matroid`, `fastGreedy` via `submodularMatroidGreedy`, and **Theorem 2** (Section 3.3 Fast Greedy, `theorem_fastGreedy`). |
| `Papers/arxiv_2304_04700/SubMaxOracle.lean` | Distorted Continuous Greedy + linear-objective Pipage Rounding (`subMaxApprox`), weak and strong LP duality (`weak_duality_p0`, `strong_duality_p0`, `polyP0_feasible_and_ge_of_polyDual_lb`), and dual scaling (`dual_scaling_of_subMax_oracle`). |
| `Papers/arxiv_2304_04700/EllipsoidCore.lean` | Dimension-only Cramer vertex bound (`exists_bounded_vertex_nonneg`), axis-aligned cube volume bound (`volume_dualPolytope_ge_of_mem`), central-cut Ellipsoid test (`ellipsoidTest`, `ellipsoidTest_spec`), and polynomial iteration bound (`ellipsoidIterCount_poly_bound`). |
| `Papers/arxiv_2304_04700/EllipsoidAlgorithm.lean` | Per-row rational denominator clearing (`polyDual_lb_of_bounded_empty`), dyadic binary search (`binarySearchLoop`, `ellipsoidBinarySearchSupport`), instantiated `subMaxOracle`, **Theorem 3** (`theorem_2_oracle`, `theorem_2`, `theorem_2_poly_bound`), and overlapping-group non-vacuity witness (`section4_overlapping_nonvacuity_witness`). |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2304_04700` |
| :--- | :--- |
| Problem **P.0** (`main.tex:121-129`) | `IsFeasibleP0`, `p0Objective`, `expectedGroupCount`, `IsOptimalP0`, `exists_optimal_p0` |
| **Lemma 1** & **Definition 1**: **P.0** is NP-hard (`main.tex:137-144`) | `p0_npHard`, `coverageCCMSM_npHard`, `isOptimalP0_diracDist_of_isOptimalCCMSM`, `isOptimalCCMSM_of_isOptimalP0_pos`, `coverageP0_nonvacuity_witness` |
| Multilinear extension $F$, polytope $B$, Problem **P.1** (`main.tex:149-184`) | `multilinearExt`, `polytopeB`, `IsOptimalP1`, `exists_optimal_p1` |
| **Lemma 2** (`main.tex:173-192`) | `lemma_1`, `correlation_gap`, `marginalVec_mem_polytopeB` |
| Algorithm 1 & 3-Phase Pipage Rounding (`main.tex:197-262`) | `continuousGreedyAlg`, `continuousGreedyAlg_approx`, `continuousGreedyAlg_nineSq_approx`, `pipageRound`, `pipageRound_val_ge`, `pipageRound_card_le`, `pipageRound_fairness` |
| **Theorem 1** (`main.tex:268-280`) | `theorem_1`, `theorem_1_discrete`, `theorem_1_of_ode`, `section3_nonvacuity_witness` |
| **Remark 1** (`main.tex:282`) | `remark_1` |
| Problem **P.2** & **Lemma 3** (`main.tex:295-309`) | `IsFeasibleP2`, `IsOptimalP2`, `exists_optimal_p2`, `lemma_2` |
| Problem **P.3**, Matroid, & **Theorem 2** (Fast Greedy, `main.tex:317-342`) | `IsFeasibleP3`, `p3Matroid`, `fastGreedy`, `fastGreedy_isFeasibleP2`, `theorem_fastGreedy` |
| **Dual of P.0** & **Definition 2** (`SubMax`, `main.tex:378-401`) | `dualP0Objective`, `IsFeasibleDualP0`, `subMaxObjective`, `subMaxApprox`, `subMaxApprox_guarantee` |
| **Poly-sized Dual/Primal of P.0** (`main.tex:460-489`) | `IsFeasiblePolyDualP0`, `IsFeasiblePolyP0`, `polyP0_feasible_and_ge_of_polyDual_lb`, `strong_duality_p0` |
| **Theorem 3** (`main.tex:413-416`) | `theorem_2`, `theorem_2_oracle`, `ellipsoidBinarySearchSupport`, `subMaxOracle`, `theorem_2_poly_bound`, `ellipsoidTest_spec`, `ellipsoidIterCount_poly_bound`, `section4_overlapping_nonvacuity_witness` |

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` libraries:

- **Submodular functions & matroid greedy**: `CslibFrontier.Algorithms.Lean.Submodular.{Basic,MatroidGreedy}` (`IsSubmodular`, `marginalGain`, `weightedCoverage`, `submodularMatroidGreedy`, `half_le_submodularMatroidGreedy_of_matroid`).
- **NP-hardness & polynomial-time reductions**: `CslibFrontier.Computability.Complexity.{Reduction,Problems.VertexCover}` (`NPHard`, `VertexCover_npHard`, `ComputableInPolyTime`).
- **Linear programming duality & Farkas' lemma**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.{Farkas,LinearProgramming}` (`Matrix.not_exists_mulVec_le_iff`, `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`).
- **Central-cut Ellipsoid method**: `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid` (`Matrix.ellipsoid`, `Matrix.centralCutCenter`, `Matrix.centralCutShape`, `Matrix.PosDef.centralCutShape`, `Matrix.ellipsoid_inter_halfspace_subset`, `Matrix.volume_ellipsoid_centralCut_lt`, `Matrix.volume_ellipsoid_sq_smul_one`).

## Formalization Notes

- **Step-size scaling in Algorithm 1 (`main.tex:223,255`, `arXiv:2304.04700v1`)**: The pseudocode for Algorithm 1 writes the update `y^{l+1} = y^l + z` without the `1 / \delta` step-size factor (where `\delta = 9 n^2`). Literally iterating `y^{l+1} = y^l + z` for `\delta` steps exits the unit cube and polytope `B`; `Papers.arxiv_2304_04700.alg1_unscaled_leaves_polytope` gives a compiling witness on `V = {0}`, `V_0 = {0}`, `\alpha_0 = \beta_0 = 1`, `b = 1` where `y^9(0) = 9 \notin [0, 1]` and `y^9 \notin B`. Restoring the standard Calinescu–Chekuri–Pál–Vondrák step update `y^{l+1} = y^l + (1 / \delta) z` keeps `y^\delta \in B` (`continuousGreedyAlg_mem_polytopeB`) and achieves the discrete bound `f(A) \ge (1 - \exp(-(1 - 1/(9|V|)))) (1 - 1/e)\,\mathrm{OPT}` (`theorem_1_discrete`), while both the continuous-time ODE trajectory (`theorem_1_of_ode`) and a convergent subsequence of `continuousGreedyAlg` as `\delta \to \infty` (`theorem_1`) achieve the exact `(1 - 1/e)^2\,\mathrm{OPT}` guarantee of **Theorem 1** and yield exact **Lemma 3** (`lemma_2`) and **Theorem 2** (Fast Greedy, `theorem_fastGreedy`) bounds.
- **Section 3 group partition assumption (`main.tex:149,152,164,183,276`, `arXiv:2304.04700v1`)**: Section 3 assumes the $m$ groups $V_1, \dots, V_m$ are non-overlapping (`hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂)`), formulates **P.1** (`main.tex:164,183`) with the sum $\sum_{t \in [m]} \sum_{i \in V_t} y_i \le b$, and uses $\sum_{i \in V} y'_i \le b$ and $|S| = \sum_{t \in [m]} |S \cap V_t|$ in **Theorem 1** (`main.tex:276`) and **P.3** (`main.tex:323,331`). The formalization states the covering condition `hcover : Finset.univ.biUnion groups = Finset.univ` explicitly in Section 3 (`ContinuousGreedyPipage.lean` and `FastGreedy.lean`); Section 4 (`EllipsoidCore.lean` and `EllipsoidAlgorithm.lean`) requires neither disjointness nor covering.
- **Sign display in Eq. (11) (`main.tex:441`, proof of Theorem 3)**: In Eq. (11), the dual weight difference in the display is written as `(u^*_t - z^*_t)/\mu` instead of `(z^*_t - u^*_t)/\mu`, whereas **Dual of P.0** and Eq. (8) and Eq. (10) use `(z^*_t - u^*_t)`. In `Papers.arxiv_2304_04700.dual_scaling_of_subMax_oracle`, the consistent `(z^*_t - u^*_t)` sign is used so that `(z^*/\mu, u^*/\mu, w^*/\mu)` is directly feasible for **Dual of P.0**.
- **Rational input specialization and complexity in Theorem 3 (`main.tex:413-416`, `arXiv:2304.04700v1`)**: To obtain a dimension-only Cramer vertex radius `dualVertexRadius` (independent of $|\mathcal{F}|$) and explicit bit-length bounds for dyadic binary search and the central-cut Ellipsoid test, `Papers.arxiv_2304_04700.theorem_2` specializes `fQ`, `αQ`, `βQ`, and `ε` to rational numbers `ℚ` (while `theorem_2_oracle` parameterizes over an arbitrary approximate `SubMax` oracle) and establishes its guarantees directly for the explicit support `F' = ellipsoidBinarySearchSupport ...` produced by `binarySearchLoop` over `ellipsoidTest` instantiated with `subMaxOracle` (`subMaxApprox` at `T = subMaxStepCount`). Complexity is certified via explicit bounds (`ellipsoidIterCount_poly_bound`, `theorem_2_poly_bound`): the binary-search depth `N_bs = binarySearchSteps` and the Ellipsoid iteration count and support size `F'.card ≤ K` are genuinely polynomial in `m = |ι|` and input bit-length `L` (independent of $|\mathcal{F}|$), while the additive-error `SubMax` step count `T = subMaxStepCount` is polynomial in `(|V|, b, maxSingletonGain f, 1/ε)` (`O(b^2 |V| · 2^{2L})` in bit-length `L`, i.e., pseudo-polynomial in `L`), rather than giving a bit-level Turing-machine encoding of the real-arithmetic Ellipsoid updates.
