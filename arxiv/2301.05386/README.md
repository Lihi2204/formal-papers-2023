# Robust Domination in Random Graphs (`arXiv:2301.05386`)

Lean 4 formalization of Ghurumuruhan Ganesan, *"Robust Domination in Random Graphs"* (`arXiv:2301.05386`, revised LaTeX source `rob_dom_rev2.tex`).

## Formalization Notes

The items below document mathematical discrepancies identified in the compiled LaTeX source `rob_dom_rev2.tex` of Ghurumuruhan Ganesan, *"Robust Domination in Random Graphs"* (`arXiv:2301.05386`), together with Lean 4 counterexamples on `SimpleGraph (Fin n)` under `SimpleGraph.binomialRandom` and the corresponding amended statements.

---

### 1. Near-One Edge Probability Boundary in Theorem 1

- **Source location**: `rob_dom_rev2.tex`, Section 2, Theorem 1 (, Eq. , lines 400–405).
- **Note**: Theorem 1 assumes `n * p(n) → ∞`, `p(n) ≤ 1 - 1 / n^3`, `p(n) → p₀ ∈ [0, 1]`, and either `Δ(n) = o(n(1 - p(n)))` or `m(n) = o(n * u_n * (1 - p(n)))`, and concludes `Γ_n / u_n → 1` in probability, where `u_n = u_n(p, p) = log(n * p) / |log(1 - p)|`. When `p₀ = 1` and `1 - p(n)` decays at rate `n^(-3)` (for instance, `p(n) = 1 - 1 / n^3`), `u_n = log(n - n^(-2)) / (3 * log n)` converges to `1 / 3` rather than diverging to `+∞`. Because `Γ_n = γ(G \ H) ≥ 1` holds deterministically for every graph on `n ≥ 1` vertices, `Γ_n / u_n ≥ 3 - o(1)` cannot converge to `1` in probability. Adding the scale-divergence hypothesis `u_n(p(n), p(n)) → ∞` (which is automatic whenever `p₀ < 1` and `n * p(n) → ∞`) restores the conclusion.
- **Lean counterexample**: `Papers.arxiv_2301_05386.counterexample_theorem1_near_one` in [`MainTheorem.lean`](Papers/arxiv_2301_05386/MainTheorem.lean) (for `p(n) = 1 - 1 / n^3` and `H(n) = ⊥`, showing `uFun n (p n) (p n) ≤ 1 / 3` for `n ≥ 4` and `(G(Fin n, p n)).real {G | |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| < 1 / 2} → 0`).
- **Amended theorems**: `Papers.arxiv_2301_05386.theorem1_repaired` and `Papers.arxiv_2301_05386.theorem1_of_lt_one` in [`MainTheorem.lean`](Papers/arxiv_2301_05386/MainTheorem.lean).

---

### 2. Ceiling Rounding Term in Lemma 2(c) (, Eq. )

- **Source location**: `rob_dom_rev2.tex`, Section 2, Lemma 2(c) (, Eq. , lines 439–442 & 543–550).
- **Note**: Lemma 2(c) states that for `q₁ := max(1 - p, Δ / n) ≤ 2^(-2 / ε - 2)`, `ℙ(Γ_n ≤ (1 + ε) * u_n(p, 1 - q₁)) ≥ 1 - C / n^(ε / 2)`. In the proof (line 543), selecting a random tuple of vertices of size `t` requires integer ceiling rounding `⌈t⌉ ≤ t + 1`. When `q₁` is sufficiently small compared to `1 / (n * p)` (for example, `1 - p = Δ / n = 1 / n^2` for large `n`), `(1 + ε) * u_n(p, 1 - q₁) < 1`, whereas `Γ_n ≥ 1` holds deterministically on every nonempty vertex set (`n ≥ 1`). Including the `+ 1` ceiling term gives the valid upper bound `(1 + ε) * u_n(p, 1 - q₁) + 1`.
- **Lean counterexample**: `Papers.arxiv_2301_05386.lemma2c_upper_deviation_counterexample` in [`DenseUpperBounds.lean`](Papers/arxiv_2301_05386/DenseUpperBounds.lean).
- **Formalized statement**: `Papers.arxiv_2301_05386.lemma2c_upper_deviation` in [`DenseUpperBounds.lean`](Papers/arxiv_2301_05386/DenseUpperBounds.lean).

---

### 3. Normalization in the Sparse Regime Theorem 2(a) ((a))

- **Source location**: `rob_dom_rev2.tex`, Section 3, Theorem 2(a) ((a), lines 599 & 632–680).
- **Note**: Theorem 2(a) states that when `n * p(n) → 0`, `n^2 * p(n) → ∞`, and either `Δ(n) = o(n)` or `m(n) = o(n^3 * p(n))`, `4 * Γ_n / (n^2 * p(n)) → 1` in probability. In this sparse regime, almost all vertices of `G \ H` are isolated (`n - O(n^2 * p(n))` vertices), and the remaining edges consist asymptotically of `|Y_tot| ~ (n^2 * p(n)) / 2` isolated edges, each requiring one dominating vertex. Hence `Γ_n = n - (n^2 * p(n) / 2)(1 + o(1))`: the ratio `4 * Γ_n / (n^2 * p(n)) ~ 4 / (n * p(n))` diverges to `+∞` in probability, whereas the normalized deficit `2 * (n - Γ_n) / (n^2 * p(n))` converges to `1` in probability.
- **Lean counterexamples**: `Papers.arxiv_2301_05386.counterexample_theorem2a_finite` (`n = 4`, `p = 1 / 10`, `H = ⊥`, where the `ε = 1` concentration event has probability `0`) and `Papers.arxiv_2301_05386.counterexample_theorem2a_asymptotic` (`p(n) = n^(-3 / 2)`, `H(n) = ⊥`, where the concentration probability around `1` tends to `0` for every `ε > 0`) in [`SparseRegime.lean`](Papers/arxiv_2301_05386/SparseRegime.lean).
- **Formalized statement**: `Papers.arxiv_2301_05386.theorem2a_repaired` in [`SparseRegime.lean`](Papers/arxiv_2301_05386/SparseRegime.lean).

---

### 4. Small-`λ` Coefficients and Chebyshev Factor in Theorem 2(b) ((b))

- **Source location**: `rob_dom_rev2.tex`, Section 3, Theorem 2(b) ((b), Eqs. , , , lines 600–625, 670–674 & 692–695).
- **Note**:
  1. In Eq., the upper coefficient for `0 < λ ≤ 1` is defined as `b(λ) = λ / 4`. However, every graph `G` on `n` vertices with `e(G)` edges satisfies `γ(G) ≥ n - e(G)` (since each vertex outside a dominating set has at least one incident edge), and for `n * p(n) → λ`, `e(G) / n → λ / 2` in probability. Thus `γ(G) / n ≥ 1 - λ / 2 - o(1)`, which strictly exceeds `λ / 4` whenever `0 < λ < 4 / 3` (at `λ = 1 / 2`, `1 - λ / 2 = 3 / 4 > 1 / 8 = b(1 / 2)`). Using the isolated-edge bound `Γ_n ≤ n - |Y_tot|` with `𝔼[|Y_tot|] / n → (λ / 2) * exp(-2 λ)` yields the valid small-`λ` upper coefficient `b(λ) = 1 - (λ / 2) * exp(-2 λ)` and small-`λ` lower coefficient `a(λ) = (λ / 2) * exp(-2 λ)` (rather than `λ * exp(-2 λ)`).
  2. In the Chebyshev step between lines 670 and 673 leading to Eq., the `1 / ε^2` factor from `Var(Y_tot) / (ε^2 (𝔼 Y_tot)^2)` is omitted in the second term; the corrected tail bound carries `(8 / ε^2) * (exp(4 λ r₀) - 1)`.
- **Lean counterexample**: `Papers.arxiv_2301_05386.counterexample_theorem2b_small_lambda` in [`IntermediateRegime.lean`](Papers/arxiv_2301_05386/IntermediateRegime.lean) (at `λ = 1 / 2`, `p(n) = 1 / (2 * n)`, `H(n) = ⊥`, proving `sparseUpperCoeffPaper (1 / 2) = 1 / 8` and `(G(Fin n, p n)).real {G | ((G \ ⊥).dominationNumber : ℝ) / n ≤ (3 / 2) * sparseUpperCoeffPaper (1 / 2)} → 0`).
- **Amended theorems**: `Papers.arxiv_2301_05386.isolatedEdgeFinset_sdiff_second_moment_lower` in [`SparseIsolatedEdges.lean`](Papers/arxiv_2301_05386/SparseIsolatedEdges.lean), and `Papers.arxiv_2301_05386.theorem2b_expectation_and_variance` and `Papers.arxiv_2301_05386.theorem2b_repaired` in [`IntermediateRegime.lean`](Papers/arxiv_2301_05386/IntermediateRegime.lean).

## Source & Attribution

- **Title**: *Robust Domination in Random Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2023 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05386 (`arXiv:2301.05386`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, lemmas, and theorems of `arXiv:2301.05386` (`rob_dom_rev2.tex`), including:
  - Appendix: two-sided Bernoulli Chernoff inequality, the asymptotic scale `u_n(x, y) = \log(nx) / |\log(1 - y)|`, binary entropy bounds, and strict monotonicity of `x \mapsto u_n(x, x)`.
  - Section 2: Lemma 1, Lemma 2(a)–(c), and Theorem 1 (, Eq. ).
  - Section 3: isolated-edge moment bounds (–), Theorem 2(a) ((a)), and Theorem 2(b) ((b), Eqs. , , ).
- **Amended Formulations & Counterexamples**: Four boundary or constant discrepancies in the source preprint are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples on `SimpleGraph (Fin n)` under `SimpleGraph.binomialRandom` and proofs of the sharp amended theorems.

## Module Map

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2301_05386`) |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2301_05386.lean`](Papers/arxiv_2301_05386/) | Re-exports all 10 submodules |
| Appendix | [`Appendix.lean`](Papers/arxiv_2301_05386/Appendix.lean) | `uFun`, `binEnt`, `strictAntiOn_uFun_diag`, `measureReal_abs_sum_sub_ge_le_of_bernoulli`, `measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial` |
| Deterministic & variance tools | [`Foundations.lean`](Papers/arxiv_2301_05386/Foundations.lean) | `isolatedEdgeFinset_card_le_dominationNumber`, `dominationNumber_le_card_sub_isolatedEdgeFinset_card`, `card_filter_degree_gt_mul_le_two_mul_edgeFinset`, `variance_dominationNumber_sdiff_le` |
| Sec. 2, Lemma 1 | [`GeneralBounds.lean`](Papers/arxiv_2301_05386/GeneralBounds.lean) | `lemma1a_lower_deviation`, `lemma1b_upper_deviation`, `lemma1_asymptotic_equivalence` |
| Sec. 2, Lemma 2 sampling setup | [`DenseSampling.lean`](Papers/arxiv_2301_05386/DenseSampling.lean) | `edgeProdMeasure`, `notDomInd`, `iIndepFun_notDomInd`, `binomialRandom_real_dominationNumber_le_of_tuple_sum` |
| Sec. 2, Lemma 2(b)–(c) | [`DenseUpperBounds.lean`](Papers/arxiv_2301_05386/DenseUpperBounds.lean) | `lemma2b_upper_deviation_uniform`, `lemma2b_upper_deviation`, `lemma2c_upper_deviation`, `lemma2c_upper_deviation_counterexample` |
| Sec. 2, Lemma 2(a) ((a)) | [`DenseSublinearBounds.lean`](Papers/arxiv_2301_05386/DenseSublinearBounds.lean) | `lemma2a_upper_deviation` |
| Sec. 3, isolated-edge moments | [`SparseIsolatedEdges.lean`](Papers/arxiv_2301_05386/SparseIsolatedEdges.lean) | `isolatedEdgeCard`, `sdiff_dominationNumber_le_comap_add`, `isolatedEdgeFinset_sdiff_second_moment_lower` |
| Sec. 3, Theorem 2(a) ((a)) | [`SparseRegime.lean`](Papers/arxiv_2301_05386/SparseRegime.lean) | `counterexample_theorem2a_finite`, `counterexample_theorem2a_asymptotic`, `theorem2a_repaired` |
| Sec. 3, Theorem 2(b) ((b)) | [`IntermediateRegime.lean`](Papers/arxiv_2301_05386/IntermediateRegime.lean) | `sparseLowerCoeff`, `sparseUpperCoeffPaper`, `sparseUpperCoeffRepaired`, `counterexample_theorem2b_small_lambda`, `theorem2b_expectation_and_variance`, `theorem2b_repaired` |
| Sec. 2, Theorem 1 | [`MainTheorem.lean`](Papers/arxiv_2301_05386/MainTheorem.lean) | `counterexample_theorem1_near_one`, `theorem1_repaired`, `theorem1_of_lt_one` |
