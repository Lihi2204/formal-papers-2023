# Formalization of `arXiv:2309.12277`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amos Uderzo, *"On some generalizations of Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277v1`, `Pall2.tex`, math.OC, 2023). Every declaration resides strictly inside `namespace Papers.arxiv_2309_12277`, and every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Compiled source: Amos Uderzo, *"On some generalizations of Hadamard's inversion theorem beyond differentiability"*, `arXiv:2309.12277v1` (`Pall2.tex`, math.OC, 2023).

All five items below are minor, locally repairable statement discrepancies in the source preprint: each literal statement admits a concrete counterexample proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with a sharp amended theorem used faithfully throughout all downstream results.

### 1. Constant Zero Estimator in Remark 2 (ii) (`Pall2.tex:563-565`)

- **Compiled statement**: *"Whenever $f$ is locally Lipschitz around $\bar{x}$, it admits $h_{\bar{x}} \equiv 0$ as a $\mu$-estimator at $\bar{x}$, for every $\mu < \mathrm{lip}(f; \bar{x})$."*
- **Note**: Two issues occur literally: (1) Definition 2.3 (i) requires $h_{\bar{x}}(\bar{x}) = f(\bar{x})$, which fails for $h_{\bar{x}} \equiv 0$ whenever $f(\bar{x}) \neq 0$; and (2) even when $f(\bar{x}) = 0$, Definition 2.3 (ii) requires $\mathrm{lip}(f - 0; \bar{x}) = \mathrm{lip}(f; \bar{x}) \le \mu$, i.e., $\mu \ge \mathrm{lip}(f; \bar{x})$ rather than $\mu < \mathrm{lip}(f; \bar{x})$.
- **Counterexample & adjusted formulations** (`Section2A.lean`):
  - Counterexample: `Papers.arxiv_2309_12277.rem_strmuestpro_ii_zero_counterexample` proves that on `id : ℝ → ℝ` at `0`, `lipBound id 0 = 1 > 1 / 2` yet `fun _ ↦ 0` is not a strict `(1 / 2)`-estimator, and on `fun x : ℝ ↦ x + 1` at `0`, `fun _ ↦ 0` fails to be a strict `μ`-estimator for every `μ : ℝ`.
  - Adjusted formulations: `Papers.arxiv_2309_12277.rem_strmuestpro_ii_const_repairs` proves that `fun _ ↦ f xBar` is a strict `μ`-estimator for every `μ ≥ 0` with `lipBound f xBar ≤ ENNReal.ofReal μ`, and `Papers.arxiv_2309_12277.rem_strmuestpro_ii_zero_repair` specializes this to `fun _ ↦ 0` when `f xBar = 0`.

### 2. Missing Locally Closed Graph Hypothesis in Proposition 2.5 (`Pall2.tex:582-598`)

- **Compiled statement**: Proposition 2.5 asserts that if $h_{\bar{x}} : \mathbb{R}^n \to \mathbb{R}^m$ is a strict $\mu$-estimator of $f$ at $\bar{x}$ with $\mathrm{lop}(h_{\bar{x}}; \bar{x}) > \mu$, then $f$ is linearly open around $\bar{x}$ with $\mathrm{lop}(f; \bar{x}) \ge \mathrm{lop}(h_{\bar{x}}; \bar{x}) - \mu$ (and $\alpha$-covering at $\bar{x}$ for every $\alpha < \mathrm{lop}(h_{\bar{x}}; \bar{x}) - \mu$), without requiring $h_{\bar{x}}$ to have locally closed graph around $(\bar{x}, h_{\bar{x}}(\bar{x}))$ (compare `[DonRoc14, Thm. 3F.1]`, which assumes locally closed graph).
- **Note**: Without local closedness of the graph of $h_{\bar{x}}$, Picard–Milyutin–Robinson iteration limits need not lie in $\mathrm{gph}\, h_{\bar{x}}$. Using a $\mathbb{Q}$-linear surjection $\varphi : \mathbb{R} \to \mathbb{R}$ with $\varphi(1) = 0$ and a selective modification around $0$, there exist $f, h : \mathbb{R} \to \mathbb{R}$ such that $h$ is a strict $(1/2)$-estimator of $f$ at $0$ with $\mathrm{lop}(h; 0) = \infty$, yet $f$ omits $1 / (k + 1)$ for every $k \in \mathbb{N}$ and fails to be linearly open around $0$.
- **Counterexample & adjusted formulations** (`Section2A.lean`):
  - Counterexample: `Papers.arxiv_2309_12277.pro_lopenest_counterexample_without_closedGraph`.
  - Adjusted formulations: `Papers.arxiv_2309_12277.coveringAt_of_isStrictMuEstimator`, `Papers.arxiv_2309_12277.isLinearlyOpenAtRateAround_of_isStrictMuEstimator`, and `Papers.arxiv_2309_12277.isLinearlyOpenAround_of_isStrictMuEstimator` each add only `hasLocallyClosedGraphAt h xBar` (with no continuity assumption on $h$ or $f$), and `Papers.arxiv_2309_12277.isLinearlyOpenAround_of_isStrictMuEstimator_of_continuousOn_nhds` derives `hasLocallyClosedGraphAt h xBar` from local continuity of $h$. All downstream global inversion theorems assume continuity of $f$ (and hence of $h_{\bar{x}}$ near $\bar{x}$), so every downstream theorem holds unconditionally.

### 3. Linear vs. Squared Norm in Definition 4.1 (`Pall2.tex:1573-1582`)

- **Compiled statement**: Display (`Pall2.tex:1579`) defines local hypomonotonicity around $(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$ via $\langle y_1 - y_2, x_1 - x_2 \rangle \ge -\gamma \|x_1 - x_2\|$ instead of the standard squared-norm condition $\langle y_1 - y_2, x_1 - x_2 \rangle \ge -\gamma \|x_1 - x_2\|^2$ (`[Mord18, Ch. 5]`).
- **Note**: The linear-norm inequality is strictly weaker than squared-norm local hypomonotonicity and is insufficient for the strong regularity criterion (`[Mord18, Cor. 5.15]`) invoked in the proof of Theorem 4.2.
- **Counterexamples & adjusted formulation** (`Section4.lean`):
  - Single-valued separation: `Papers.arxiv_2309_12277.locallyLinearHypomonotone_not_squared_witness` shows `x ↦ -sgn(x) √|x|` is continuous and satisfies `isLocallyLinearHypomonotoneAt` at `(0, 0)` while failing `isLocallySquaredHypomonotoneAt`.
  - Set-valued closed-graph counterexample to `[Mord18, Cor. 5.15]` under the linear-norm definition: `Papers.arxiv_2309_12277.setValued_linearHypomonotone_not_stronglyRegular_counterexample` constructs $F(x) = \{x\} \cup \{x + 2^{-k} : k \in \mathbb{N}\}$ with closed graph, literal linear-norm local hypomonotonicity at $(0, 0)$, and regular coderivative positivity $\langle u, v \rangle \ge \|v\|^2$ everywhere, yet $F$ fails strong metric regularity around $(0, 0)$.
  - Adjusted formulation: `isLocallySquaredHypomonotoneAt` (`Defs.lean`) together with implications from global hypomonotonicity, local monotonicity, and local Lipschitz continuity (`Section4.lean`).

### 4. Inverse Lipschitz Constant $\widehat{\alpha}$ vs. $\widehat{\alpha}^{-1}$ in Theorem 4.2 (tt) (`Pall2.tex:1620-1621`)

- **Compiled statement**: Theorem 4.2 (tt) states that $f^{-1}$ is Lipschitz continuous on $\mathbb{R}^n$ with constant $\widehat{\alpha}$ rather than $\widehat{\alpha}^{-1}$.
- **Note**: In the proof (`Pall2.tex:1634`), the linear openness / covering rate is $\mathrm{lop}(f; x) \ge \widehat{\alpha}$, whose corresponding metric regularity / inverse Lipschitz modulus is $\mathrm{reg}(f; x) = \mathrm{lop}(f; x)^{-1} \le \widehat{\alpha}^{-1}$.
- **Counterexample & adjusted formulation** (`Section4.lean`):
  - Counterexample: `Papers.arxiv_2309_12277.rcoder_inversion_literal_counterexample` exhibits $f(x) = \frac{1}{2} x$ on $\mathbb{R}$ satisfying every hypothesis with $\widehat{\alpha} = \frac{1}{2} > 0$, while $f^{-1}(y) = 2y$ is not $\frac{1}{2}$-Lipschitz.
  - Adjusted formulation: `Papers.arxiv_2309_12277.globallyInvertible_of_regularCoderivative_pos` (and `isStronglyRegularAround_of_regularCoderivative_pos`) proves strong regularity and global $\widehat{\alpha}^{-1}$-Lipschitz invertibility directly under standard Lean axioms.

### 5. Missing Normalization $\|w\|^2$ in the Section 4 Basic-Subdifferential Remark (`Pall2.tex:1648-1652`)

- **Compiled statement**: *"For every $x \in \mathbb{R}^n$ there exists $\alpha_x > 0$ such that $\langle w, v \rangle \ge \alpha_x$ for all $v \in \partial_M \langle w, f \rangle(x)$ and all $w \in \mathbb{R}^n \setminus \{\mathbf{0}\}$."*
- **Note**: Because $\partial_M \langle \lambda w, f \rangle(x) = \lambda \partial_M \langle w, f \rangle(x)$ for $\lambda > 0$, $\langle w, v \rangle$ scales quadratically in $\|w\|$, so a constant positive lower bound fails as $w \to \mathbf{0}$ even for $f = \mathrm{id}$.
- **Counterexample & adjusted formulations** (`Section4.lean`):
  - Counterexample: `Papers.arxiv_2309_12277.remark_basicSubdiff_literal_counterexample` proves that on `id : ℝ → ℝ`, for every `α > 0`, `w = √(α / 2) ≠ 0` gives `w ∈ innerLimitingSubdiff (fun z ↦ (⟪w, id z⟫_ℝ : EReal)) 0` with `⟪w, w⟫_ℝ = α / 2 < α`.
  - Adjusted formulations: `Papers.arxiv_2309_12277.forall_mem_sphere_innerLimitingSubdiff_iff` establishes equivalence between `w ∈ sphere 0 1` ($\langle w, v \rangle \ge \alpha_x$) and unrestricted `w` ($\langle w, v \rangle \ge \alpha_x \|w\|^2$), and `Papers.arxiv_2309_12277.globallyInvertible_of_limitingSubdiff_pos` proves full global $\widehat{\alpha}^{-1}$-Lipschitz invertibility under this amended condition.

## Source & Attribution

- **Title**: *On some generalizations of Hadamard's inversion theorem beyond differentiability*
- **Author(s)**: Amos Uderzo
- **Copyright**: Copyright © 2023 Amos Uderzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12277v1 (`arXiv:2309.12277v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers Sections 1–4 (all mathematical definitions, remarks, examples, propositions, theorems, and corollaries; zero figures in `Pall2.tex`) on canonical shared Euclidean, variational-analytic, convex-analytic, and monotone-operator carriers, proving every cited classical, Clarke-Jacobian, quasidifferential, and Mordukhovich result directly under standard Lean axioms.

Five local statement discrepancies in the compiled preprint (`Pall2.tex:563-565`, `582-598`, `1579`, `1620-1621`, `1648-1652`) are documented in `## Formalization Notes`, together with public standard-Lean-axioms counterexamples and sharp amended theorems establishing every downstream global-inversion result.

## Module Map

Module directory: [`Papers/arxiv_2309_12277/`](Papers/arxiv_2309_12277/) (no umbrella module; import concrete leaf modules directly).

1. [`Defs.lean`](Papers/arxiv_2309_12277/Defs.lean) — Moduli and predicates (`coveringAt`, `covBound`, `isAlphaCovering`, `isLinearlyOpenAround`, `lopBound`, `isMetricallyRegularAround`, `regBound`, `lipBound`, `isStrictMuEstimator`, `isStrictFirstOrderApprox`, `hasLocallyClosedGraphAt`, `isMetricallyInjectiveAround`, `injBound`, `globalInjBound`, `isStronglyRegularAround`), equivalence with `VariationalAnalysis.surModulus`/`regModulus` (`regBound_eq_inv_lopBound`, `lopBound_mul_regBound_eq_one`, `isLinearlyOpenAround_iff_isMetricallyRegularAround`), Hörmander quotient `HormanderQuotient`, `subdiffZero`, `isScalarlyQuasidiffAt`, `sqdcoder`, `starcoder`, `satisfiesCondC`, `flatStarZero`, and `isLocallyLinearHypomonotoneAt` / `isLocallySquaredHypomonotoneAt`.
2. [`CoderivativeRegularity.lean`](Papers/arxiv_2309_12277/CoderivativeRegularity.lean) — Finite-dimensional regular-coderivative linear openness (`isLinearlyOpenAtRateAround_of_innerRegularCoderivative_bound`, `ofReal_le_lopBound_of_innerRegularCoderivative_bound`), inner Fréchet scalarization (`mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner`), open-convex and ball Lebourg Lipschitz bounds (`lipschitzOnWith_ball_of_innerRegularCoderivative_bound`), and Clarke generalized Jacobian right-inverse norm lower bounds (`inv_le_norm_of_mem_innerRegularCoderivative_of_clarkeJacobian_rightInv`).
3. [`Section1.lean`](Papers/arxiv_2309_12277/Section1.lean) — Discontinuous involutive bijection (`introExampleFun`, `introExampleFun_bijective`, `continuousAt_introExampleFun_iff`, `not_differentiableAt_introExampleFun`), `locallyLipschitzAt_iff_lipBound_lt_top`, Pourciau's global inversion theorem (`pourciau_inversion`, `pourciau_inversion_homeomorph`), and Hadamard's global inversion theorem (`hadamard_inversion`).
4. [`Section2A.lean`](Papers/arxiv_2309_12277/Section2A.lean) — Global covering vs. pointwise covering/linear openness (`isAlphaCovering_of_forall_coveringAt`), Arutyunov–Zhukovskiy global inversion (`globallyInvertible_of_continuous_locallyInjective_coveringAt`, `homeomorph_of_continuous_locallyInjective_coveringAt`), strict first-order approximations (`isStrictFirstOrderApprox_of_hasStrictFDerivAt`, `isStrictFirstOrderApprox_bouligand`), and counterexamples/repairs for Remark 2 (ii) (`rem_strmuestpro_ii_zero_counterexample`, `rem_strmuestpro_ii_const_repairs`) and Proposition 2.5 (`pro_lopenest_counterexample_without_closedGraph`, `coveringAt_of_isStrictMuEstimator`, `isLinearlyOpenAround_of_isStrictMuEstimator`).
5. [`Section2B.lean`](Papers/arxiv_2309_12277/Section2B.lean) — Metric injectivity (`injBound_eq_liminf`), linear mapping injectivity/Banach constant/annihilator (`linear_metricallyInjective_tfae`, `lopBound_linear_eq_infEDist_adjoint_sphere`, `ker_orthogonal_eq_range_adjoint`), positively homogeneous scalar functions (`phScalarFun_metricallyInjective_tfae`, `injBound_phScalarFun_zero`), stability (`isMetricallyInjectiveAround_add`, `cube_injective_not_metricallyInjective_around_zero`, `isMetricallyInjectiveAround_of_isStrictMuEstimator`), Proposition 2.12 (`globallyInvertible_of_estimators_minj_lop`), strong regularity (`stronglyRegular_iff_exists_lipschitz_localInverse`, `isStronglyRegularAround_iff_metricallyRegular_and_metricallyInjective`), Theorem 2.15 (`globallyInvertible_of_stronglyRegular_estimators`, `globallyInvertible_of_strictFirstOrderApprox`), and the non-Lipschitz Example 2.17 (`nonLipExampleFun`, `nonLipExampleFun_globallyInvertible_via_thm`).
6. [`Section3.lean`](Papers/arxiv_2309_12277/Section3.lean) — `sqdcoder`/`starcoder` homogeneity and convex-compactness (`sqdcoder_smul_of_pos`, `starcoder_smul_of_pos`, `isCompact_starcoder`, `convex_starcoder`), Lipschitz/quasidifferentiable regularity of scalarly d.s. maps (`lipschitz_of_scalarly_ds`, `isScalarlyQuasidiffAt_of_scalarly_ds`, `innerRegularCoderivative_subset_starcoder`), Proposition 3.3 proved directly (`le_lopBound_of_scalarly_ds_condC`, `isLinearlyOpenAround_of_scalarly_ds_flatStarZero_pos`), Theorem 3.4 (`globallyInvertible_of_starcoder_pos`, `globallyInvertible_of_starcoder_pos_of_nontrivial`), `locallyLipschitz_of_scalarly_ds_estimators`, and `starcoder_globalInversion_witness`.
7. [`Section4.lean`](Papers/arxiv_2309_12277/Section4.lean) — Regular coderivative scalarization (`innerRegularCoderivative_singleton_eq_adjoint_of_hasFDerivAt`, `innerRegularCoderivative_singleton_eq_innerFrechetSubdiff_of_locallyLipschitz`), linear vs. squared local hypomonotonicity (`isLocallySquaredHypomonotoneAt_of_isSetHypomonotone`, `locallyLinearHypomonotone_not_squared_witness`, `setValued_linearHypomonotone_not_stronglyRegular_counterexample`), Theorem 4.2 counterexample and amended theorem (`rcoder_inversion_literal_counterexample`, `isStronglyRegularAround_of_regularCoderivative_pos`, `globallyInvertible_of_regularCoderivative_pos`), and repaired point-based limiting-subdifferential criterion (`remark_basicSubdiff_literal_counterexample`, `forall_mem_sphere_innerLimitingSubdiff_iff`, `globallyInvertible_of_limitingSubdiff_pos`, `nonSmooth_limitingSubdiff_globalInversion_witness`).
