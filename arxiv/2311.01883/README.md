# Approaches for Biobjective Integer Linear Robust Optimization (`arXiv:2311.01883v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabian Chlumsky-Harttmann, Marie Schmidt, and Anita Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`). All formalized theorems, propositions, lemmas, and corollaries are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record six minor mathematical discrepancies identified while formalizing Fabian Chlumsky-Harttmann, Marie Schmidt, and Anita Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`, compiled source `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`). Each item cites the exact compiled source location, states the discrepancy, points to the compiling Lean counterexample on genuine carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2311_01883/ErrataCounterexamples.lean), and notes the sharp amended statement used in the formalization.

### 1. Hypotheses and Iteration Formula of Lemma 4 (`L854–865`, Section 3.1)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section 3.1, Lemma 4 (`L854–865`, especially `L858–860` and `L864`).
- **Note**:
  1. Lemma 4 states correctness and finite termination of Algorithm 3.1 for problem `(8)` assuming only that `g_1, g_2` are linear, `X` is a polyhedron `P ⊆ ℝ^n` intersected with `ℝ^{n-k} × ℤ^k`, and `(ideal)` holds — without requiring compactness or rationality of `P`. On an unbounded irrational polyhedron `P` intersected with `ℤ^n`, `(ideal)` and finiteness of `Y_ESN` can both hold while `(dom)` fails and the weighted-sum subproblem `min_{x ∈ X} λ^T g(x)` on line 17 (`L823`) of Algorithm 3.1 has no minimizer.
  2. Line `L864` states `2|Y^*| - 3` iterations when `|Y^*| > 2` and zero iterations when `|Y^*| = 1`, omitting the `|Y^*| = 2` case (where `2 · 2 - 3 = 1` iteration checks the initial segment `(y^L, y^R)`) and leaving unfiltered collinear non-extreme supported points in `Y^*`.
- **Lean counterexample**: `Papers.arxiv_2311_01883.erratum_lemDichotomic_unbounded_irrational_milp` (`X = broFeasibleSet P 4` for an explicit unbounded polyhedron `P = Matrix.matrixPolyhedron C b ⊆ ℝ^4` and linear `g : (Fin 4 → ℝ) → Fin 2 → ℝ` satisfying `HasIdealPoint X g` and `(extremeSupportedNondominatedSet (g '' X)).Finite`, yet `¬ HasDominationProperty X g` and empty `argmin_{x ∈ X} λ^T g(x)` at `λ = chordNormal (g x^L) (g x^R)`).
- **Formalized statement**: `Papers.arxiv_2311_01883.lem_dichotomic_correct` (`DichotomicMinmax.lean`) and `Multiobjective.dichotomicSearch_correctness` (`PaperLib/Optimization/Multiobjective/BiobjectiveSearch.lean`) assume compactness (`Convex.IsCompactPolyhedron P` / `IsCompact (f '' X)`) alongside finiteness of `Y_ESN`, prove the exact iteration identity for both `(Yseq T).card = 1` (`T = 0`) and `2 ≤ (Yseq T).card` (`T = 2 * (Yseq T).card - 3`), and recover `Y_ESN` exactly via `dichotomicCornerFilter`.

### 2. Extreme-Point Iteration Bound `|ext(U)|` vs. `|ext(U)| + 1` (`L1294–1297`, `L1972–1975`, `L2183–2186`)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Lemma 8(ii) (`L1294–1297`, Section 4.1), Lemma 15(ii) (`L1972–1975`, Section 4.2), and Lemma 17(ii) (`L2183–2186`, Section 5.1).
- **Note**: Each lemma states that when `U` is a polytope and all pessimization subproblems return extreme points of `U`, the algorithm terminates in at most `|ext(U)|` iterations. However, the initial finite scenario subset `U^(0) ⊆ U` need not contain any extreme point of `U` (for example, `U = [-1, 1]` has `ext(U) = {-1, 1}` of cardinality `2`, while `U^(0) = {0}` has `U^(0) ∩ ext(U) = ∅`). When `U^(0) ∩ ext(U) = ∅`, up to `|ext(U)|` iterations can each add one new extreme point before a final terminating iteration verifies optimality / `HasWorstCaseIncluded`, yielding `|ext(U)| + 1` iterations in general (and at most `|ext(U)|` iterations when `U^(0) ∩ ext(U) ≠ ∅`).
- **Lean counterexamples**:
  - `Papers.arxiv_2311_01883.erratum_optPess_plus_one_iteration_bound` (`ErrataCounterexamples.lean`) and `Papers.arxiv_2311_01883.exists_nontrivial_multiObjOptPessAlgo_witness` (`MultiObjOptPessExistence.lean`), exhibiting a mixed-integer bilinear `BRO` instance with `U = [-1, 1]` (`|ext(U)| = 2`) and `U^(0) = {0}` requiring `K + 1 = 3 = |ext(U)| + 1` iterations.
  - `Papers.arxiv_2311_01883.erratum_singleOptPess_plus_one_iteration_bound` (`ErrataCounterexamples.lean`), exhibiting a bilinear single-objective instance with `X = U = [-1, 1]` (`|ext(U)| = 2`), `h(x, ξ) = x ξ`, and `U^(0) = {0}` requiring `K + 1 = 3 = |ext(U)| + 1` iterations.
- **Amended statements**: `lem_optPessSingleObjective_extreme_bound` and `lem_optPessSingleObjective_polytope` (`SingleObjOptPess.lean`), `lem_optPessMultiobjective_extreme_bound` and `lem_optPessMultiobjective_polytope` (`MultiObjOptPessAlgo.lean`), and `lem_roa_works_polytope` (`ROA.lean`) establish the sharp bound `K + 1 ≤ |ext(U)| + 1` in general and `K + 1 ≤ |ext(U)|` whenever `(U^(0) ∩ ext(U)).Nonempty`.

### 3. Subproblem Image Compactness in Theorem 14 (`L1737–1748`) and Lemma 15 (`L1966–1977`)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section 4.2, Theorem 14 (`L1737–1748`) and Lemma 15 (`L1966–1977`).
- **Note**: The proof of Theorem 14 (`L1797`) applies Corollary 13 to the subproblem objective image `Y' = f^{U'}(X)`, which requires `f^{U'}(X)` to be compact (Theorem 14 assumes only compactness of `Y = f^U(X)`, and Lemma 15 omits compactness altogether even though its hypotheses require `(dom)` and `(ideal)` for `P(U)` and all finite `P(U')`). When `X = {(-1, 10), (10, -1)} ∪ {(t, 1 - t) : 0 < t < 1}`, `U = {0, 1}`, `U₀ = {0}`, and `f(x, ξ) = (1 - ξ) x + ξ g₁(x)` (fixing `(-1, 10)` and `(10, -1)` and mapping `(t, 1 - t)` to `(1, 1)` at `ξ = 1`), `(dom)` and `(ideal)` hold for `P(U')` for every nonempty `U' ⊆ U`, `f^U(X) = {(-1, 10), (10, -1), (1, 1)}` is finite and compact, `f_i(x, ·)` is affine (hence continuous and quasiconvex) on `conv(U)`, and `R' = {(-1, 10), (10, -1)}` is a finite ESN-representative set for `P(U₀)` satisfying `(wc)` (terminating Algorithm 4.2 at `K = 0`), yet `(1, 1) ∈ Y_ESN(f^U(X)) \ f^U(R')`.
- **Lean counterexample**: `Papers.arxiv_2311_01883.erratum_lemOptPessMultiobjective_noncompact_subproblem` (`ErrataCounterexamples.lean`).
- **Amended statements**: `thm_konvergenzaussage_verstaerkt_esn`, `thm_konvergenzaussage_verstaerkt_esn_of_isCompact`, and `thm_konvergenzaussage_verstaerkt_esn_of_isBRO` (`MultiObjOptPessTheory.lean`), together with `lem_optPessMultiobjective_of_isCompact`, `lem_optPessMultiobjective_of_isBRO` (`MultiObjOptPessAlgo.lean`), and `exists_multiOptPessRun_of_isBRO` (`MultiObjOptPessExistence.lean`), which require compactness of `f^{U'}(X)` (discharged automatically when `X` is compact and `f` is continuous in `x`).

### 4. Endpoint Omission and `n = 1` Case in Lemma 16 (`L2063–2078`, Section 5)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section 5, Lemma 16 (`L2063–2078`).
- **Note**: For a convex set `Y ⊆ ℝ^2` with `n = |Y_ESN|` extreme supported nondominated points ordered by `y^{(1)}_1 < y^{(2)}_1 < ⋯ < y^{(n)}_1`, Lemma 16 writes `Y_N = ⋃_{i=1}^{n-1} {λ y^{(i)} + (1 - λ) y^{(i+1)} : λ ∈ (0, 1)}` using the open interval `(0, 1)`. Using `(0, 1)` omits the extreme supported nondominated points `Y_ESN` themselves (and collapses to `∅` when `n = 1`).
- **Lean counterexamples**: `Papers.arxiv_2311_01883.erratum_constructParetofront_missing_endpoints` (genuine `(BRO)` polytope instance `X = P = conv{(0, 1), (1, 0)}`, `U = {0}`, `f(x, ξ) = x`, where `Y = P` and `Y_ESN = {(0, 1), (1, 0)}`) and `Papers.arxiv_2311_01883.erratum_constructParetofront_singleton_empty` (genuine `(BRO)` polytope instance `X = P = {0}`, `U = {0}`, `f(x, ξ) = (x_0, x_0)`, where `Y = {(0, 0)}`) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `Papers.arxiv_2311_01883.lem_construct_paretofront_from_esnPoints` (`ROA.lean`), proved via `Multiobjective.lowerBoundarySet_eq_range_union_openSegment` (`PaperLib/Optimization/Multiobjective/LowerConvexBoundary.lean`), which takes the union of `Y_ESN` and the open segments between adjacent extreme supported nondominated points.

### 5. Quasiconvexity Step in the Proof of Lemma 19 (`L2416`, Section 5.2)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section 5.2, proof of Lemma 19 (`L2416`).
- **Note**: To justify applying Lemma 8(ii) on the product uncertainty set `\bar{U} = U × U`, the proof asserts that quasiconvexity of `\bar{f}_λ(x, (ξ_1, ξ_2)) = λ_1 f_1(x, ξ_1) + λ_2 f_2(x, ξ_2)` on `\bar{U}` follows from quasiconvexity of `f_1(x, ·)` and `f_2(x, ·)` on `U`. Nonnegative sums of quasiconvex functions in separate variables need not be quasiconvex.
- **Lean counterexample**: `Papers.arxiv_2311_01883.erratum_barWeightedObj_not_quasiconvexOn` (`ErrataCounterexamples.lean`), on the genuine `(BRO)` instance `P = [1, 2]`, `k = 0`, `U = [-1, 1]`, `f(x, ξ) = (x_0 max(0, min(1, 2 ξ_0)), x_0 max(0, min(1, -2 ξ_0)))`, where at `x = 1 ∈ P` both components `f_1(x, ·)` and `f_2(x, ·)` are continuous and quasiconvex on `[-1, 1]`, yet `\bar{f}_{(1,1)}(x, ·)` takes value `1` at `(1, 0)` and `(0, -1)` and value `2 > 1` at their midpoint `(1/2, -1/2)`.
- **Amended proof**: Because `\bar{f}_λ(x, (ξ_1, ξ_2))` is separable in `ξ_1` and `ξ_2` with `λ ≥ 0`, maximizing `\bar{f}_λ(x, ·)` over `U × U` decomposes into maximizing each `f_i(x, ·)` independently over `U`, which attains its maximum on `ext(U) × ext(U) = ext(\bar{U})` (`exists_mem_extremePoints_isMaxOn_barWeightedObj` in `MOA.lean`). Thus Lemma 19 remains valid (`lem_moa_works_polytope`, `lem_moa_ws1_works_polytope`, `lem_moa_ws2_works_polytope`).

### 6. Typo `x^L` in Place of `x^R` on Line 7 (`L2642`) of Algorithm 5.3 (`Section 5.3`)

- **Source location**: `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section 5.3, Algorithm 5.3 (`L2642`, line 7 counting `1: Initialize \mathcal{L}`).
- **Note**: Line 6 (`L2641`) computes `x^R ∈ argmin_{x ∈ X} {g_{(1,0)}(x) : g_{(0,1)}(x) ≤ ε_2}`, and line 7 (`L2642`) then defines `y^R := (g_{(1,0)}(x^L), ε_2)^t`, evaluating `g_{(1,0)}` at `x^L` instead of `x^R`. When `g_{(1,0)}(x^L) < g_{(1,0)}(x^R)`, this printed `y^R` does not belong to `f^U(X)`.
- **Lean counterexample**: `Papers.arxiv_2311_01883.erratum_dualization_line6_xL_not_in_image` (`ErrataCounterexamples.lean`), on the genuine bilinear `(BRO)` instance `P = {(x_0, x_1) ≥ 0 : x_0 + x_1 = 1}`, `k = 0`, `U = {1}` (`C = [[1], [-1]]`, `d = (1, -1)`), `f(x, ξ) = (x_0 ξ_0, x_1 ξ_0)`, where valid `IsDualizationInit` yields `x^L = (0, 1)` and `x^R = (1, 0)`, and the printed formula gives `(0, 0) ∉ f^U(X) = P`.
- **Formalized statement**: `IsDualizationInit` (`Dualization.lean`) uses `y^R := (g_{(1,0)}(x^R), ε_2)^t`, under which Lemma 21 holds (`lem_correctnessDualityAlgorithm`).

## Source & Attribution

- **Title**: *Approaches for Biobjective Integer Linear Robust Optimization*
- **Author(s)**: Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel
- **Copyright**: Copyright © 2023 Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.01883 (`arXiv:2311.01883v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included**: Every mathematical definition, problem formulation, algorithm specification, lemma, proposition, theorem, and corollary across Sections 2–6 of `arXiv:2311.01883v1` (compiled source `ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`), including both the mathematical instance-structure propositions in Section 6 (zero-triviality of bilinear instances containing the origin and Euclidean ball containment in matrix polyhedra) and concrete counterexamples plus amended statements for the six minor discrepancies recorded in `## Formalization Notes`.
- **Excluded**: The empirical C++ / Gurobi 2.3 runtime benchmarks and plots in Section 6.

## Module Map

| Source Section & Results | Lean Module (`Papers.arxiv_2311_01883.*`) | Key Declarations |
| --- | --- | --- |
| §2 (`(BRO)`, `(BRO-1)`–`(BRO-3)`, Lemma 1, Theorem 2, Corollary 3) | [`Preliminaries.lean`](Papers/arxiv_2311_01883/Preliminaries.lean) | `broFeasibleSet`, `IsBROFiniteObj`, `IsBROPolytopeObj`, `IsBRO`, `lem_domProperty_idealPoint_finite`, `lem_domProperty_idealPoint_compact`, `thm_domProperty_idealPoint`, `cor_propertiesForBRO_finite`, `cor_propertiesForBRO_polytope`, `cor_propertiesForBRO` |
| §3.1–3.2 (Algorithm 3.1, Lemma 4, Lemma 5, Lemma 6, Lemma 7) | [`DichotomicMinmax.lean`](Papers/arxiv_2311_01883/DichotomicMinmax.lean) | `lem_dichotomic_correct`, `broBottleneckSet`, `broBottleneckObj`, `lem_bro_brobn_feasible`, `lem_bro_brobn_efficient`, `lem_bro_brobn_paretoFront`, `lem_bro_brobn_esn`, `lem_bro_brobn_esnRep`, `lem_dichotomicSearch_bro_finiteU`, `lem_dichotomicSearch_bro_polytopeU` |
| §4.1 (Algorithm 4.1, Lemma 8) | [`SingleObjOptPess.lean`](Papers/arxiv_2311_01883/SingleObjOptPess.lean) | `singleRobustObj`, `singleOptVal`, `IsSingleOptPessStep`, `IsSingleOptPessRun`, `IsSingleOptPessExtremeRun`, `lem_optPessSingleObjective_optimal`, `lem_optPessSingleObjective_finite`, `lem_optPessSingleObjective_extreme_bound`, `lem_optPessSingleObjective_polytope` |
| §4.2 theory (Lemma 9, Theorem 10, Theorem 11, Lemma 12, Corollary 13, Theorem 14) | [`MultiObjOptPessTheory.lean`](Papers/arxiv_2311_01883/MultiObjOptPessTheory.lean) | `HasWorstCaseIncluded`, `lem_upperSetlessBounds`, `thm_konvergenzaussage`, `thm_konvergenzaussage_verstaerkt`, `lem_weaklyDomByNontrivConvCombOfESN`, `cor_weaklyDomByNontrivConvCombOfESN`, `thm_konvergenzaussage_verstaerkt_esn` |
| §4.2 algorithm (Algorithm 4.2, Lemma 15) | [`MultiObjOptPessAlgo.lean`](Papers/arxiv_2311_01883/MultiObjOptPessAlgo.lean) | `IsMultiOptPessStep`, `IsMultiOptPessRun`, `IsMultiOptPessExtremeRun`, `lem_optPessMultiobjective_correct`, `lem_optPessMultiobjective_finite`, `lem_optPessMultiobjective_extreme_bound`, `lem_optPessMultiobjective_polytope`, `lem_optPessMultiobjective_of_isCompact`, `lem_optPessMultiobjective_of_isBRO` |
| §4.2 existence & multi-step witness | [`MultiObjOptPessExistence.lean`](Papers/arxiv_2311_01883/MultiObjOptPessExistence.lean) | `finite_extremeSupportedNondominatedSet_of_isBRO`, `exists_multiOptPessRun_of_isBRO`, `exists_multiOptPessExtremeRun_of_isBRO_polytope`, `exists_nontrivial_multiObjOptPessAlgo_witness` |
| §5.1 (Lemma 16, Algorithm 5.1, Lemma 17) | [`ROA.lean`](Papers/arxiv_2311_01883/ROA.lean) | `lem_construct_paretofront_from_esnPoints`, `IsROAStep`, `IsROARun`, `IsROAExtremeRun`, `lem_roa_works_finite`, `lem_roa_works_polytope`, `exists_roaRun_of_isBRO`, `exists_roaExtremeRun_of_isBRO_polytope`, `roa_early_stop_upperSetless_bounds` |
| §5.2 (Lemma 18, Algorithm 5.2, `MOA-ws1`, `MOA-ws2`, Lemma 19) | [`MOA.lean`](Papers/arxiv_2311_01883/MOA.lean) | `weightedRobustObj`, `barUncertainty`, `barWeightedObj`, `lem_hilfslemma`, `lem_hilfslemma_isMinOn`, `IsMOARun`, `IsMOAWS1Run`, `IsMOAWS2Run`, `lem_moa_works_finite`, `lem_moa_works_polytope`, `lem_moa_ws1_works_finite`, `lem_moa_ws1_works_polytope`, `lem_moa_ws2_works_finite`, `lem_moa_ws2_works_polytope`, `exists_moaRun_of_isBRO`, `exists_moaWS1Run_of_isBRO`, `exists_moaWS2Run_of_isBRO` |
| §5.3 & §6 math remarks (Lemma 20, Algorithm 5.3, Lemma 21, §6 instance properties) | [`Dualization.lean`](Papers/arxiv_2311_01883/Dualization.lean) | `IsBilinearObj`, `IsDualMultiplierFeasible`, `dualWeightedObj`, `dualProjectedObj`, `lem_duality2`, `IsDualizationRun`, `lem_correctnessDualityAlgorithm`, `exists_dualizationRun_of_bilinear`, `zero_trivial_minimizer_of_bilinear`, `closedBall_subset_matrixPolyhedron_of_norm_rhs` |
| Formalization notes counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2311_01883/ErrataCounterexamples.lean) | `erratum_lemDichotomic_unbounded_irrational_milp`, `erratum_optPess_plus_one_iteration_bound`, `erratum_singleOptPess_plus_one_iteration_bound`, `erratum_lemOptPessMultiobjective_noncompact_subproblem`, `erratum_constructParetofront_missing_endpoints`, `erratum_constructParetofront_singleton_empty`, `erratum_barWeightedObj_not_quasiconvexOn`, `erratum_dualization_line6_xL_not_in_image` |

Reusable planar biobjective geometry and dichotomic search foundations are formalized in `PaperLib/Optimization/Multiobjective/`:
- `PaperLib.Optimization.Multiobjective.Domination`
- `PaperLib.Optimization.Multiobjective.ExtremeSupported`
- `PaperLib.Optimization.Multiobjective.LowerConvexBoundary`
- `PaperLib.Optimization.Multiobjective.BiobjectiveGeometry`
- `PaperLib.Optimization.Multiobjective.BiobjectiveSearch`
