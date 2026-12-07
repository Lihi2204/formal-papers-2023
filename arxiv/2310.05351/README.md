# Generalized Neural Collapse for a Large Number of Classes (`arXiv:2310.05351v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled source `iclr2024_conference.tex` (and its included files under `ICLR_2024/`) of *Generalized Neural Collapse for a Large Number of Classes* (`arXiv:2310.05351v3`).

### 1. Theorem 3.5 (, Section 3.2 & Appendix C.5): One-Dimensional Boundary Case (`d = 1`, `K ≥ 3`)

- **Compiled statement (`arXiv:2310.05351v3`, Section 3.2, `ICLR_2024/sections/3_main_results.tex`, lines 197–203; Appendix C.5, `ICLR_2024/appendix/proof_GNC1.tex`, lines 319–350)**:
  Theorem 3.5 states without restriction on the feature dimension $d$ that for any global minimizer $(\mathbf{W}^\star, \mathbf{H}^\star)$ of the spherical HardMax problem and any class $k$ that is not a rattler of $\mathbf{W}^\star$,
  $$\overline{\mathbf{h}}_k^\star \doteq \mathbf{h}_{k,1}^\star = \cdots = \mathbf{h}_{k,n}^\star = \mathcal{P}_{\mathbb{S}^{d-1}}\!\left(\mathbf{w}_k^\star - \mathcal{P}_{\{\mathbf{w}_j^\star\}_{j \in [K] \setminus k}}(\mathbf{w}_k^\star)\right).$$
- **Formalization note**:
  The proof in Appendix C.5 applies Lemma C.4, which requires $\mathbf{w}_k^\star \notin \operatorname{conv}(\{\mathbf{w}_j^\star\}_{j \in [K] \setminus k})$, or equivalently $\rho_{\text{one-vs-rest}}(\mathbf{W}^\star) > 0$ when $k$ is not a rattler. When $d = 1$ and $K \ge 3$, the unit sphere $\mathbb{S}^0 = \{-1, +1\}$ contains only two points, so every $\mathbf{W} \in \mathrm{OB}(1, K)$ has repeated columns, $\rho_{\text{one-vs-rest}}(\mathbf{W}^\star) = 0$ for every $\mathbf{W}^\star$, no class is a rattler, $\mathbf{w}_k^\star - \mathcal{P}_{\{\mathbf{w}_j^\star\}_{j \in [K] \setminus k}}(\mathbf{w}_k^\star) = 0$ (whose radial projection onto $\mathbb{S}^0$ is undefined), and within-class variability collapse $\mathbf{h}_{k,1}^\star = \cdots = \mathbf{h}_{k,n}^\star$ need not hold.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2310_05351.nc1_d_eq_one_counterexample` in [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean) constructs an explicit global HardMax minimizer `(WStar : OB 1 3)` and `(HStar : FeatureOB 1 3 2)` such that `IsHardMaxMinimizer WStar HStar` and `∀ k : Fin 3, ¬ IsSoftmaxRattler WStar k`, yet `HStar 0 0 ≠ HStar 0 1`.
- **Amended statements**:
  - `Papers.arxiv_2310_05351.nc1_variability_collapse` in [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean) establishes within-class collapse and the optimal-feature formula under the explicit hypothesis `0 < rhoOneVsRest WStar`.
  - `Papers.arxiv_2310_05351.nc1_variability_collapse_of_two_le` in [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean) establishes the same conclusion unconditionally for all `2 ≤ d` (where `0 < rhoOneVsRest WStar` holds automatically for every global HardMax minimizer).

### 2. Theorem 3.3, Bullet 2 (, Section 3.2 & Appendix C.4): Matrix Factorization of Simplex ETFs for `K = d + 1`

- **Compiled statement (`arXiv:2310.05351v3`, Section 3.2, `ICLR_2024/sections/3_main_results.tex`, line 172)**:
  For $K \le d + 1$, Theorem 3.3 states that $\{\mathbf{w}_k^\star\}$ forms a simplex ETF, written in matrix form as $\mathbf{W}^\star = \sqrt{\frac{K}{K-1}}\mathbf{P}(\mathbf{I}_K - \frac{1}{K}\mathbf{1}_K \mathbf{1}_K^\top)$ for some orthonormal $\mathbf{P} \in \mathbb{R}^{d \times K}$.
- **Formalization note**:
  When $K = d + 1$ (for example, $d = 2$ and $K = 3$), a $d \times (d+1)$ real matrix $\mathbf{P}$ has rank at most $d < d + 1$ and cannot have orthonormal columns ($\mathbf{P}^\top \mathbf{P} = \mathbf{I}_K$). Instead, for all $2 \le K \le d + 1$ there exists a partial isometry $\mathbf{P} \in \mathbb{R}^{d \times K}$ satisfying $\mathbf{P}^\top \mathbf{P} = \mathbf{I}_K - \frac{1}{K}\mathbf{1}_K \mathbf{1}_K^\top$; when $K \le d$, $\mathbf{P}$ can be chosen with orthonormal columns ($\mathbf{P}^\top \mathbf{P} = \mathbf{I}_K$), and when $K = d + 1$, $\mathbf{P}$ can be chosen with orthonormal rows ($\mathbf{P}\mathbf{P}^\top = \mathbf{I}_d$).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2310_05351.simplexETF_orthonormal_cols_counterexample` in [`SimplexETFSoftmaxCodes.lean`](Papers/arxiv_2310_05351/SimplexETFSoftmaxCodes.lean) proves `¬ ∃ P : Matrix (Fin 2) (Fin 3) ℝ, Pᵀ * P = 1`.
- **Amended statements**:
  `Papers.arxiv_2310_05351.simplexETF_matrix_factorization` (together with `simplexETF_matrix_factorization_partial`, `simplexETF_matrix_factorization_orthonormal_cols` for `K ≤ d`, and `simplexETF_matrix_factorization_orthonormal_rows` for `K = d + 1`) in [`SimplexETFSoftmaxCodes.lean`](Papers/arxiv_2310_05351/SimplexETFSoftmaxCodes.lean).

### 3. Appendix C.4 (, Bullet 4): Dimension Restriction (`d = 1` Counterexample) and Open Status for `K → ∞` Equidistribution

- **Compiled statement (`arXiv:2310.05351v3`, Appendix C.4, `ICLR_2024/appendix/proof_GNC1.tex`, lines 117–119)**:
  Bullet 4 of the restated Theorem 3.3 in Appendix C.4 states without restriction on $d$ or proof that as $K \to \infty$, the points of a Softmax Code are uniformly distributed on $\mathbb{S}^{d-1}$.
- **Formalization note**:
  1. When $d = 1$ and $K \ge 3$, $\mathbb{S}^0 = \{-1, +1\}$ has cardinality $2$, so $\rho_{\text{one-vs-rest}}(\mathbf{W}) = 0$ for every $\mathbf{W} \in \mathrm{OB}(1, K)$ and every configuration is a Softmax Code; in particular, the constant configuration $w_k = e_0$ is a Softmax Code for all $K \ge 3$ whose empirical averages converge to $f(e_0)$ rather than the uniform surface integral $\frac{1}{2}(f(e_0) + f(-e_0))$. Thus $2 \le d$ is required.
  2. In dimension $d = 2$, every Softmax Code in $\mathrm{OB}(2, K)$ ($K \ge 2$) is a regular $K$-gon (`softmaxCode_circle_exists_perm`), so weak-star convergence of empirical measures to the normalized uniform surface measure on $\mathbb{S}^1$ holds unconditionally (`softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure` in [`PlanarSoftmaxCodes.lean`](Papers/arxiv_2310_05351/PlanarSoftmaxCodes.lean)).
  3. In general dimension $3 \le d$, asymptotic weak-star equidistribution of maximum-margin one-vs-rest spherical codes as $K \to \infty$ is stated without proof in Appendix C.4 and remains open; it is formalized as the universe-polymorphic predicate `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture` in [`PaperLib/Geometry/Sphere/SphereCodeEquidistribution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/SphereCodeEquidistribution.lean) and assumed explicitly in `softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture` in [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2310_05351.softmaxCode_d_eq_one_non_equidistribution_counterexample` in [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean) exhibits `W : ∀ K : ℕ, OB 1 K` (`IsSoftmaxCode (W K)` for all `3 ≤ K`) and continuous `f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ)` whose empirical averages are identically `1` for `K ≥ 1` whereas the uniform sphere integral on $\mathbb{S}^0$ equals `0`.

## Source & Attribution

- **Title**: *Generalized Neural Collapse for a Large Number of Classes*
- **Author(s)**: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing Qu, Dustin Mixon, Chong You, Zhihui Zhu
- **Copyright**: Copyright © 2023 Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing Qu, Dustin Mixon, Chong You, Zhihui Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.05351 (`arXiv:2310.05351v3`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 2 and 3, Appendix A, and Appendix C of `arXiv:2310.05351v3` (`iclr2024_conference.tex`), verified in Lean 4 strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All declarations live inside `namespace Papers.arxiv_2310_05351` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Metric.sphere`, `convexHull ℝ`, `Matrix`, `Matrix.covariancePseudoInverse`, `Finset.logSumExp`, `TauCeti.Probability.uniformSphereMeasure`, and `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture`).

The `K → ∞` weak-star equidistribution statement in Appendix C.4 (bullet 4) is proved unconditionally in dimension `d = 2` (`softmaxCode_circle_weakStar_tendsto_uniformSphereMeasure`), refuted in dimension `d = 1` (`softmaxCode_d_eq_one_non_equidistribution_counterexample`), and formalized conditionally in general dimension `2 ≤ d` (`softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture`) assuming the open spherical-code equidistribution conjecture `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture` defined in [`PaperLib/Geometry/Sphere/SphereCodeEquidistribution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/SphereCodeEquidistribution.lean). Empirical experiments and numerical plots (Section 4 and Appendix B) are outside the scope of formal mathematical proof. See `## Formalization Notes` for boundary-case formalization notes and compiling Lean counterexamples.

## Section-to-Module Mapping

| Source Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 | Oblique manifolds `OB d K` and `FeatureOB d K n`, class means `classMean`, spherical UFM Cross-Entropy risk `ufmCELoss`, `IsCEMinimizer`, `exists_isCEMinimizer` | [`Setup.lean`](Papers/arxiv_2310_05351/Setup.lean) |
| Section 2.2 | One-vs-rest distance `oneVsRestDist`, `rhoOneVsRest`, `IsSoftmaxCode`, `exists_isSoftmaxCode`, empirical collapse metrics `gnc1Metric` and `gnc3Metric` | [`Setup.lean`](Papers/arxiv_2310_05351/Setup.lean) |
| Section 3.1 & Section 3.2 | HardMax margin objective `hardMaxLoss`, `IsHardMaxMinimizer`, Tammes one-vs-one margin `rhoOneVsOne`, `IsTammesCode`, `IsSoftmaxRattler`, `IsTammesRattler` | [`Setup.lean`](Papers/arxiv_2310_05351/Setup.lean) |
| Appendix C.2 | Orthogonal projection `projOtherWeights`, optimal feature `optimalFeatureFor`, closed-ball relaxation, Lagrangian strong duality, non-injective lower bound | [`OptimalFeatures.lean`](Papers/arxiv_2310_05351/OptimalFeatures.lean) |
| Section 3.1, Appendix A, & Appendix C.1 | LogSumExp sandwich bounds, quantitative uniform convergence on `whMinus`, small-temperature optimality of negative correlation, Painlevé–Kuratowski outer limit `ceMinimizerOuterLimit` (`nonempty_ceMinimizerOuterLimit`) and zero-temperature convergence to HardMax minimizers | [`HardMaxConvergence.lean`](Papers/arxiv_2310_05351/HardMaxConvergence.lean) |
| Section 3.2 & Appendices C.3–C.6 | Softmax Code characterization ($\mathcal{GNC}_2$), non-rattler within-class variability collapse ($\mathcal{GNC}_1$) + `d = 1, K = 3` counterexample, self-duality equivalence ($\mathcal{GNC}_3$), conditional `2 ≤ d` `K → ∞` equidistribution and `d = 1` counterexample | [`GeneralizedNC.lean`](Papers/arxiv_2310_05351/GeneralizedNC.lean) |
| Section 3.2 ( bullet 1,  for `d = 2`), Appendix C.4 bullet 4 (`d = 2`), & Appendix C.7 | Planar `d = 2` regular `K`-gon `regularPolygonOB`, sharp chord-distance bound, classification of planar Softmax Codes, rattler absence, Tammes equivalence, unconditional `K → ∞` weak-star equidistribution on `S¹` | [`PlanarSoftmaxCodes.lean`](Papers/arxiv_2310_05351/PlanarSoftmaxCodes.lean) |
| Section 3.2 ( bullet 2,  for `K ≤ d + 1`), Appendix C.4, & Appendix C.7 | Simplex ETF `IsSimplexETF`, existence (`2 ≤ K ≤ d + 1`), characterization of Softmax/Tammes Codes, partial-isometry & orthonormal matrix factorizations, `d = 2, K = 3` rank counterexample, unconditional self-duality | [`SimplexETFSoftmaxCodes.lean`](Papers/arxiv_2310_05351/SimplexETFSoftmaxCodes.lean) |
| Section 3.2 ( bullet 3), Appendix A, & Appendix C.4 | Carathéodory's theorem on `ℝ^d` (`caratheodory_fin_euclidean`), overcomplete `rhoOneVsRest W ≤ 1` bound (`K ≥ d + 2`), frame-invariant `IsCrossPolytopeSubset`, `crossPolytopeOB`, optimality and rattler absence in `d + 1 < K ≤ 2 * d` | [`CrossPolytopeSoftmaxCodes.lean`](Papers/arxiv_2310_05351/CrossPolytopeSoftmaxCodes.lean) |
| Section 3.3 & Appendix C.8 | Mutual bound `rhoOneVsOne ^ 2 / 2 ≤ rhoOneVsRest ≤ rhoOneVsOne`, Gautschi's Gamma inequality, spherical cap covering lower bound, Moore (1974) upper bound, Softmax Code margin bounds | [`MarginBounds.lean`](Papers/arxiv_2310_05351/MarginBounds.lean) |
