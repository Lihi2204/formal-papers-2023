# Exact Survival Probability in Discrete E. Sparre Andersen Models (`arXiv:2306.16897v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`) of Andrius Grigutis, *"On the exact survival probability by setting discrete random variables in E. Sparre Andersen's model"* (`arXiv:2306.16897v1`, `DOI: 10.3934/puqr.2023020`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2306_16897`.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source `sn-article.tex` (`arXiv:2306.16897v1`) relative to the paper's standing hypotheses, together with the amended Lean statements and compiling genuine-carrier counterexamples in `Papers.arxiv_2306_16897`.

### 1. Finite-time survival integral recursion (Proposition 1, `T ≥ 3`)

- **Source location**: `sn-article.tex`, Proposition 1, lines 246–254 (and lines 548–563).
- **Note**: The proposition states that for all `T ∈ ℕ`,
  $$\varphi(u, T) = \int_{(-\infty, u)} \tilde{F}^{*(T-1)}(u - x)\,d\tilde{F}(x).$$
  The right-hand side equals `ℙ(X_1 - c θ_1 < u, ∑_{i=1}^T (X_i - c θ_i) < u)` for `T ≥ 3`, omitting the intermediate survival constraints `∑_{i=1}^k (X_i - c θ_i) < u` for `2 ≤ k ≤ T - 1` (valid for `T = 1, 2`, but generally false for `T ≥ 3`).
- **Repair & witness**:
  - Repaired inductively via `finSurvProb_two_eq`, `finSurvProb_succ_eq`, and `finSurvProb_succ_eq_of_step_iid` in `Papers/arxiv_2306_16897/FiniteTimeRecursion.lean`.
  - Refuted on a canonical `Measure.infinitePi` product space (`T = 3`, `u = 1`, `c = 1`, `θ ≡ 1`, `X_i ∈ {0, 3}` with weights `3/4` and `1/4`, net profit `E[c θ - X] = 1/4 > 0`) where `finSurvProb = 9/16 ≠ 45/64`: **`finSurvProb_three_counterexample`**.

### 2. Upper summation limit in integer finite-time recursion (Corollary 1)

- **Source location**: `sn-article.tex`, Corollary 1, lines 262–269.
- **Note**: The corollary statement prints the upper summation index `u + 1` in
  $$\varphi(u, T) = \sum_{k = -m}^{u + 1} \varphi(u - k, T - 1) f(k), \quad T \ge 2,$$
  whereas strict survival `X_1 - c θ_1 < u` restricts `k ≤ u - 1` (as used in the proof at line 571).
- **Repair & witness**:
  - Repaired with upper limit `u - 1` in `intFinSurvProb_succ_eq` (`Papers/arxiv_2306_16897/FiniteTimeRecursion.lean`).
  - Refuted at `u = 0, T = 2` on a canonical `Measure.infinitePi` product space (`m = 1`, `Y ≡ 1`, `X_i ∈ {0, 1}` with weights `3/4` and `1/4`, net profit `E[Y - X] = 3/4 > 0`) where `intFinSurvProb = 3/4` while the printed sum up to `u + 1` gives `15/16`: **`intFinSurvProb_two_counterexample`**.

### 3. Reversed inequality in residual tail estimate (eq. (8))

- **Source location**: `sn-article.tex`, eq. (8), lines 178–182.
- **Note**: Both the lower and upper bounds in
  $$\inf_{i \ge m + 1} \varphi(i)\,\mathbb{P}(X - c\theta \geqslant -m - 1) \leqslant \varphi(0) - \sum_{i=1}^m \varphi(i) f(-i) \leqslant \mathbb{P}(X - c\theta \geqslant -m - 1)$$
  print `X - c θ ≥ -m - 1` instead of `X - c θ ≤ -m - 1` (by eq. (12), the residual sum is `∑_{i ≥ m + 1} φ(i) f(-i)`).
- **Repair & witness**:
  - Repaired with `P((X 0 : ℤ) - Y 0 ≤ -m - 1)` in `ineq_est_repaired` and `ineq_est_repaired_sInf` (`Papers/arxiv_2306_16897/TailEstimate.lean`).
  - Refuted on a canonical `Measure.infinitePi` product space (`m = 1`, `Y ≡ 1`, `X_i ∈ {0, 2}` with weights `3/4` and `1/4`, net profit `E[Y - X] = 1/2 > 0`, `P(X = 0) > 0`), where `intSurvProb 0 - intSurvProb 1 * f(-1) = 0` whereas `sInf_{i ≥ 2} φ(i) * P(X - Y ≥ -2) ≥ (8/9) * 1 > 0`: **`ineq_est_counterexample`**.

### 4. Omitted net-profit hypothesis in unit-disk root count (Lemma 3)

- **Source location**: `sn-article.tex`, Lemma 3, lines 515–522.
- **Note**: The lemma statement assumes `P(c θ ≤ m) = 1`, `P(X = 0) > 0`, and `P(c θ = m) > 0`, omitting the strict net-profit condition `E[c θ - X] > 0` (implicitly used when applying `[Sec. 4]{GJ}` at line 524). When `E[c θ - X] ≤ 0`, Rouché's theorem on `G_W(s) - λ s^m` for `λ > 1` produces `m` roots inside `|s| < 1`, and if `E[c θ - X] < 0` none of these `m` roots hits `s = 1`, leaving `m` roots rather than `m - 1` in `{s ∈ ℂ : |s| ≤ 1, s ≠ 0, s ≠ 1}`.
- **Repair & witness**:
  - Formalized with explicit strict net profit `0 < E[Y - X]` in `lem_roots_number_closedBall`, `lem_roots_number_general`, and `lem_roots_number_ball_of_aperiodic` (`Papers/arxiv_2306_16897/Roots.lean`).
  - Refuted without net profit (`m = 1`, `Y ≡ 1`, `X ∈ {0, 2}` with weights `1/4` and `3/4`, so `E[Y - X] = -1/2 < 0`), where `s = 1/3` is a root in `{s : |s| ≤ 1, s ≠ 0, s ≠ 1}` giving multiplicity `1 = m ≠ m - 1 = 0`: **`roots_number_without_net_profit_counterexample`**.

### 5. Exponent `s^{j+j}` in multiple-root derivative relation (Corollary 2, eq. (21))

- **Source location**: `sn-article.tex`, Corollary 2, eq. (21), line 311.
- **Note**: The derivative equation prints `s^{j+j}` instead of `s^{j+i}` (as appears in line 307 of the same corollary).
- **Repair & witness**:
  - Repaired with `s ^ (j + i)` in `cor_one_iteratedDeriv_root` and `cor_one_poly_iterate_derivative_root` (`Papers/arxiv_2306_16897/GeneratingEquations.lean`).
  - Refuted on a canonical `Measure.infinitePi` product space (`m = 3`, `X_n ∈ {0, 1}` with weights `1/6, 5/6`, `Y_n ∈ {1, 3}` with weights `3/4, 1/4`, net profit `E[Y - X] = 2/3 > 0`, double root `α = -1/3` of multiplicity `r = 2`), where at derivative order `n = 0 < r` the printed `s^{j+j}` sum evaluates to `2/27 ≠ 0`: **`cor_one_double_index_counterexample`**.

### 6. Misplaced `1/f(-m)` inside root product in Theorem 3

- **Source location**: `sn-article.tex`, Theorem 3, lines 384, 386, 393–394.
- **Note**: In the expressions for `φ̃(2)`, `φ̃(3)`, ..., `φ̃(m)`, the factor `\prod_{j=1}^{m-1} \frac{1/f(-m)}{\alpha_j - 1}` places `1/f(-m)` inside the `(m - 1)`-fold product (yielding `f(-m)^{-(m-1)}` rather than `f(-m)^{-1}`), whereas Cramer's rule in Lemma 2 (lines 438–457) and Example 2 (lines 768–769) use the single prefactor `\frac{1}{f(-m)} \prod_{j=1}^{m-1} \frac{1}{\alpha_j - 1}`.
- **Repair & witness**:
  - Repaired with the single prefactor `1 / f(-m)` in `exactPhiRec_two`, `exactPhiRec_three`, `exactPhiRec_succ_last` (`ConfluentSystem.lean`), and `thm_exact_intSurvProb` (`ExactSurvival.lean`).
  - Refuted on a canonical `Measure.infinitePi` product space (`m = 3`, `Y_k ≡ 3`, `X_k ∈ {0, 1}` with weights `2/9` and `7/9`, simple roots `α = {-1/3, -2/3}`), where `intSurvProb P X Y 2 = 1` matches `thm_exact_intSurvProb_two` whereas the printed formula evaluates to `81/4 ≠ 1`: **`thm_exact_product_factor_counterexample`**.

### 7. Step-equation coefficient slip and `p = 1` boundary in Example 3

- **Source location**: `sn-article.tex`, Example 3, lines 792 and 801.
- **Discrepancies**:
  1. Line 801 prints the coefficient of `s` in `G_X(s)` as `\frac{1 + p - \sqrt{1 + p}}{2p}` instead of `1 - \mathbb{P}(X = 0) = \frac{1 + p - \sqrt{1 - p}}{2p}`.
  2. Line 792 states the parameter range as `0 < p ≤ 1` (and line 799 correctly notes net profit for `0 < p < 1`). At the endpoint `p = 1`, `P(X = 0) = 0`, `X_n = Y_n = 1` almost surely, `E[c θ - X] = 0` (violating strict net profit and the `P(X = 0) > 0` root-counting hypothesis), and `φ(0) = 0` (with `φ(u) = 1` for `u ≥ 1`).
- **Repair & witnesses**:
  - Both claims are verified in `Papers/arxiv_2306_16897/ConfluentExample.lean`: **`ex3_line801_typo_neq`** refutes the `\sqrt{1 + p}` expression for all `0 < p < 1`, and **`ex3Boundary_props`** formalizes the `p = 1` boundary behavior (`ex3ProbX0 1 = 0`, zero drift, `φ(0) = 0`, `φ(u) = 1` for `u ≥ 1`).
- **Additional minor subscript slip (Lemma 2)**: In `sn-article.tex`, Lemma 2 (lines 443, 447, 448, 455) prints `M_{\kappa, 1}`, `M_{\kappa, 2}`, and `M_{\kappa, \kappa-2}` for `M_{m, 1}`, `M_{m, 2}`, and `M_{m, m-2}`; the exact identities are formalized in `Papers/arxiv_2306_16897/DeterminantSystem.lean` (`lastRowMinor_one`, `lastRowMinor_two`, `lastRowMinor_last`).

## Source & Attribution

- **Title**: *On the exact survival probability by setting discrete random variables in E. Sparre Andersen's model*
- **Author(s)**: Andrius Grigutis
- **Copyright**: Copyright © 2023 Andrius Grigutis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16897 (`arXiv:2306.16897v1`); DOI: https://doi.org/10.3934/puqr.2023020; Probability, Uncertainty and Quantitative Risk
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, structural theorems, recurrences, generating-function equations, root-counting arguments, algebraic/confluent linear systems, truncation estimates, and worked examples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Scope notes on Section 5 (`Numerical examples`) of `sn-article.tex`:
- **Example 1** (`sn-article.tex`, lines 707–736): Formalized in full (`ex1_expectations`, `ex1_step_vals`, `ex1Root_spec`, `ex1_survProb_zero`..`ex1_survProb_three`, `ex1_survProb_rec`, `ex1_survGenFun_eq`, `ex1_iteratedDeriv_survGenFun_zero`).
- **Example 2** (`sn-article.tex`, lines 738–785): Model laws, expectations, step masses/CDFs, root count (`3` interior roots), complex/real root localization (`|Re α₃ - (-0.289014)| < 10⁻⁵`, `‖α₁ - (-0.15434 + 0.342115i)‖ < 10⁻⁴`), Vieta root-product and polynomial identities for `φ(0)`–`φ(4)`, decimal bounds within `< 10⁻⁵`, and the rational generating function `ex2_survGenFun_eq` with exact numerator polynomial `ex2SurvNumPoly` (whose `s⁴` coefficient is `-φ(0)`) are formally proved. The remaining four 6-digit floating-point decimal numerator coefficients (`0.0435771`, `0.224482`, `0.516629`, `0.750506`) on line 783 are represented by the exact structural polynomial `ex2SurvNumPoly` rather than rounded separately to decimal literals.
- **Example 3** (`sn-article.tex`, lines 789–832): Formalized in full for `0 < p < 1` (`ex3_walkMaxPmf_zero`..`two`, `ex3_intSurvProb_pos`, `ex3_survGenFun`, `ex3_intSurvProb_zero`) together with the `p = 1` boundary case (`ex3Boundary_props`).
- **Example 4 & Table 1** (`sn-article.tex`, lines 836–910, `roots.pdf`): Poisson PGFs, truncations at `m = 10`, `m = 15`, and all `m ≥ 10`, strict net profit with drift bounds, exact root counts (`9` and `14` in the punctured unit disk), survival monotonicity across truncations, tail bounds (`poisson_ineq_est_10`, `poisson_ineq_est_15`), and end-to-end confluent system wiring (`poissonTrunc10_exact_survival`, `poissonTrunc15_exact_survival`) are formally proved. The 10-digit floating-point values of `φ₁₀(u)` and `φ₁₅(u)` (`u = 0..10`) in Table 1 (computed externally via Mathematica) are not numerically evaluated to 10 decimal digits in Lean (note that line 886 of `sn-article.tex` prints `φ₁₅(1) = 0.0145456080` alongside `φ₁₅(1) - φ₁₀(1) = 1.6E-08` and `φ₁₀(1) = 0.0145425921`, a minor typographical digit slip for `0.0145426080` in the printed table).

## Module Map

| Module | Contents | Source coverage (`sn-article.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2306_16897/Model.lean` | Counting/risk processes, continuous and integer survival, continuous-to-discrete equivalence, step PMF/CDF | Eqs. `(1)`–`(4)` |
| `Papers/arxiv_2306_16897/LawInvariance.lean` | Product-measure law invariance and i.i.d. tail/shift identities | Realization invariance |
| `Papers/arxiv_2306_16897/FiniteTimeRecursion.lean` | Repaired finite-time recursions and counterexamples | Prop. 1, Cor. 1 |
| `Papers/arxiv_2306_16897/DeterminantSystem.lean` | System matrix factorization `A = V U`, determinant, and last-row minors | Eq. `(22)`, Lemma 2 |
| `Papers/arxiv_2306_16897/ConfluentSystem.lean` | Exact recursive simple-root solutions, confluent derivative system, zero-column criterion | Theorem 3, Cor. 2, Sec. 2 remarks |
| `Papers/arxiv_2306_16897/SurvivalRecurrence.lean` | Infinite-support and bounded-step survival recurrences | Lemma 1, Eqs. `(9)`, `(12)`, `(23)` |
| `Papers/arxiv_2306_16897/TailEstimate.lean` | Repaired tail estimate and reversed-bound counterexample | Eq. `(8)` |
| `Papers/arxiv_2306_16897/Truncation.lean` | Monotone premium truncation and mean-preserving claim redistribution | Eq. `(7)` & Sec. 1 adjustment |
| `Papers/arxiv_2306_16897/WalkMax.lean` | All-time supremum `M`, Lindley fixed-point identity, `φ(u) → 1`, non-positive drift ruin | Eqs. `(10)`, `(11)`, `(13)`–`(15)`, Sec. 1 ruin |
| `Papers/arxiv_2306_16897/Roots.lean` | Complex PGFs, Rouché/Hurwitz root counts `(m - 1)` in punctured closed unit disk, net-profit counterexample | Eqs. `(6)`, `(24)`, Lemma 3, Sec. 4 |
| `Papers/arxiv_2306_16897/GeneratingEquations.lean` | Main generating-function identities, `m = c = 1` model, multiple-root derivatives, counterexample | Theorem 2, `m = c = 1`, Eqs. `(17)`–`(21)`, Cor. 2 |
| `Papers/arxiv_2306_16897/ExactSurvival.lean` | Exact simple-root and confluent survival solutions, zero-column degeneracy, counterexample | Theorem 3, Eq. `(23)` & Sec. 2 remarks |
| `Papers/arxiv_2306_16897/RationalExamples.lean` | Explicit algebraic/rational solutions for Bernoulli/two-unit and geometric/binomial models | Examples 1 & 2 |
| `Papers/arxiv_2306_16897/PoissonTruncation.lean` | Poisson PGFs, truncations (`m = 10, 15, m ≥ 10`), net profit, root counts, monotonicity, tail bounds | Example 4, Eqs. `(27)`–`(30)` |
| `Papers/arxiv_2306_16897/ConfluentExample.lean` | Parametric double-root confluent example (`0 < p < 1`, boundary `p = 1`) and Example 4 survival wiring | Example 3 & Example 4 |
