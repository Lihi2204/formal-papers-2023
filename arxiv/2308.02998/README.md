# Formalization of *A note on some Diophantine inequalities over adelic curves*

* **Title**: *A note on some Diophantine inequalities over adelic curves*
* **Author**: Paolo Dolce
* **Publication**: *Journal de Théorie des Nombres de Bordeaux* (2025), DOI `10.5802/jtnb.1316`
* **Source**: `arXiv:2308.02998`, compiled from `Dioph_Inequalities.tex` (local metadata note: `arxiv_metadata.json` is absent in the offline staged directory, so the version suffix `vN` beyond the staged `.tex` source is not separately pinned).
* **Lean modules**: `Papers.arxiv_2308_02998.*` ([`Papers/arxiv_2308_02998/`](Papers/arxiv_2308_02998/))

## Formalization Notes

All references below are to the compiled text of Paolo Dolce, *A note on some Diophantine inequalities over adelic curves* (`arXiv:2308.02998`, DOI `10.5802/jtnb.1316`, staged in `Dioph_Inequalities.tex`; `arxiv_metadata.json` is not present locally). Every counterexample below is mechanized in [`Errata.lean`](Papers/arxiv_2308_02998/Errata.lean) on canonical adelic curves (`NumberField.adelicCurve ℚ` and `RatFunc.adelicCurve ℚ`) satisfying all standing hypotheses of the paper.

### Statement Discrepancies and Amended Formalization

#### 1. Inverted signs in the height threshold (`\label{prop:gap1}`, Remark 3.2, `\label{thm:main_th}`)

* **Source locations**: `Dioph_Inequalities.tex`, Proposition 3.1 (`\label{prop:gap1}`, `\label{eq: cond_h_1}`, line 250), Remark 3.2 (line 294), and Theorem 1.2 (`\label{thm:main_th}`, lines 158 and 166–170).
* **Note**: At the end of the proof of Proposition 3.1 (line 289), the inequality
  $$\frac{h(\beta_2)}{h(\beta_1)} \ge 1 + \varepsilon + \frac{(2 + \varepsilon)\log A - h(2) - \log 2}{h(\beta_1)}$$
  yields $\frac{h(\beta_2)}{h(\beta_1)} \ge 1 + \frac{\varepsilon}{2}$ when $h(\beta_1) > 0$ and
  $$\frac{(2 + \varepsilon)\log A - h(2) - \log 2}{h(\beta_1)} \ge -\frac{\varepsilon}{2},$$
  which rearranges (multiplying by $2 h(\beta_1) / \varepsilon > 0$) to
  $$h(\beta_1) \ge -2 \log A + \frac{2 h(2) + \log 4 - 4 \log A}{\varepsilon}.$$
  The source statements `\label{eq: cond_h_1}` (line 250) and `\label{thm:main_th}` (line 158) display the opposite overall sign:
  $$h(\beta_1) \ge 2 \log A + \frac{4 \log A - 2 h(2) - \log 4}{\varepsilon}.$$
  Matching that sign inversion, Remark 3.2 (line 294) states that the condition is vacuous when $\log A \le \frac{2 h(2) + \log 4}{2\varepsilon + 4}$, whereas nonpositivity of the actual threshold holds if and only if $\frac{2 h(2) + \log 4}{2\varepsilon + 4} \le \log A$. In addition, Theorem 1.2 (lines 166–170) states that for $A \le 1$ the threshold is nonpositive so the bound applies to all solutions of system `(1)`, which fails on proper normalized non-Northcott adelic curves when $A = 1$.
* **Lean counterexamples**:
  * `Papers.arxiv_2308_02998.prop_gap1_literal_counterexample` (`Errata.lean`): on `NumberField.adelicCurve ℚ` with `n = 1`, `α = ![241 / 220]`, `A = 1`, `ε = 1 / 10`, `S = {Sum.inl Rat.infinitePlace}`, `θ ≡ 21 / 10`, the solutions `β₁ = 11 / 10` (`h(β₁) = log 11`) and `β₂ = 12 / 11` (`h(β₂) = log 12`) satisfy all standing assumptions, `0 < h(β₁) ≤ h(β₂)`, `mainThreshold X A ε ≤ h(β₁)`, and `log A ≤ (2 h(2) + log 4) / (2 ε + 4)`, yet `h(β₂) / h(β₁) = log 12 / log 11 < 21 / 20 = 1 + ε / 2`.
  * `Papers.arxiv_2308_02998.thm_main_th_ratFunc_infinite_counterexample` (`Errata.lean`): on the proper normalized non-Northcott curve `RatFunc.adelicCurve ℚ` with `n = 1`, `α = ![1]`, `A = 1`, `ε = 1`, `S = {∞, (X), (X - 1)}`, `θ ≡ 1`, `mainThreshold X 1 1 ≤ 0` and every nonzero constant `RatFunc.C q` (`q ∈ ℚ^\times`) belongs to `bigApproxSolSet X α 1 S θ (mainThreshold X 1 1)`, making the solution set infinite.
* **Amended formalization**: `Papers.arxiv_2308_02998.sharpGap1Threshold`, `Papers.arxiv_2308_02998.logHeight_div_ge_one_add_half_eps`, `Papers.arxiv_2308_02998.sharpGap1Threshold_nonpos_iff`, and `Papers.arxiv_2308_02998.logHeight_div_ge_of_large_A` in [`FirstGapPrinciple.lean`](Papers/arxiv_2308_02998/FirstGapPrinciple.lean).

#### 2. Reversed direction of the parameter inequality (`\label{thm:main_th}`, `\label{prop:gap2}`)

* **Source locations**: `Dioph_Inequalities.tex`, Theorem 1.2 (`\label{thm:main_th}`, line 156) and Proposition 3.9 (`\label{prop:gap2}`, line 389).
* **Note**: Both statements assume $A \le 4^{2 N!} \prod_{i=1}^n H(\alpha_i)^{2 N! / n}$. However, the proof of Proposition 3.9 uses the reverse inequality $4^{2 N!} \prod_{i=1}^n H(\alpha_i)^{2 N! / n} \le A$ in two places: at `\label{eq:h_gap}` (line 408) to bound $\log \rho_j \le h(\beta_j) + \log A$, and at line 412 to deduce $-\frac{1}{\log \rho_j}\log |\beta - \alpha_i|_\omega \ge -\frac{1}{h(\beta_j) + \log A}\log |\beta - \alpha_i|_\omega \ge \theta(\omega)$ for column-bounding. Under the literal inequality $A \le 4^{2 N!} \prod_{i=1}^n H(\alpha_i)^{2 N! / n}$, taking $A = 1$ with rational approximations of sufficiently large height $h(\alpha_1)$ violates both the `(N - 1)`-interval covering claim and the quantitative upper bound on `#ℬ`.
* **Lean counterexample**: `Papers.arxiv_2308_02998.prop_gap2_and_thm_main_literal_counterexample` (`Errata.lean`) constructs on `NumberField.adelicCurve ℚ` with `n = 1`, `A = 1`, `ε = 1`, `S = {Sum.inl Rat.infinitePlace}`, `θ ≡ 3`, `N = paperN 1 1`, `Γ = paperGamma 1 N`, and `K = ⌈(N - 1)(1 + log Γ / log(1 + ε/2))⌉ + N + 2` a family of `K` dyadic partial-sum solutions `β_k` (`1 ≤ k ≤ K`) approximating `α₀ = β_{K+1}` such that `A ≤ 4^(2N!) H(α₀)^(2N!)`, every `β_k` satisfies `4 log 2 ≤ h(β_k)` and `mainThreshold X 1 1 ≤ h(β_k)` (as well as `sharpGap1Threshold X 1 1 ≤ h(β_k)`), `bigApproxSolSet` is finite with cardinality at least `K > (N - 1)(1 + log Γ / log(1 + ε/2))`, and neither `{H(β_k) | 1 ≤ k ≤ N}` nor `{h(β_k) | 1 ≤ k ≤ N}` can be covered by at most `N - 1` intervals of logarithmic length or endpoint ratio at most `Γ`.
* **Amended formalization**: `Papers.arxiv_2308_02998.no_hGap_chain_of_isApproxSol`, `Papers.arxiv_2308_02998.exists_interval_cover_of_isApproxSol`, `Papers.arxiv_2308_02998.exists_Ico_cover_of_isApproxSol_of_min` in [`SecondGapPrinciple.lean`](Papers/arxiv_2308_02998/SecondGapPrinciple.lean), and `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_log_lt`, `Papers.arxiv_2308_02998.finite_and_ncard_bigApproxSolSet_mainThreshold_lt` in [`MainTheorem.lean`](Papers/arxiv_2308_02998/MainTheorem.lean), all assuming `4^(2 N!) ∏ H(α_i)^(2 N! / n) ≤ A` (which also forces `16 ≤ A`, hence `log 2 ≤ log A ≤ mainThreshold X A ε` and `sharpGap1Threshold X A ε < 0`).

#### 3. Interval logarithmic-length bound in the proof of Theorem 1.2 (Section 3.3, lines 422–426)

* **Source locations**: `Dioph_Inequalities.tex`, proof of Theorem 1.2 (lines 422–426), referencing Definition 3.3 (line 303) and Proposition 3.9 (`\label{prop:gap2}`, line 389).
* **Note**: For an interval $I$ with $1 < a = \inf I < b = \sup I$, Definition 3.3 defines its logarithmic length as $\log(b/a)$. If $\log(b/a) = \Gamma$, then for $x_1 < \dots < x_r \in I$ the ratio $\log x_1 / \log x_r$ satisfies $\log x_1 / \log x_r \ge \log a / \log b = \log a / (\log a + \Gamma)$, which tends to $0$ as $a \to 1^+$ and need not satisfy $1 / \Gamma \le \log x_1 / \log x_r$ as asserted at line 424.
* **Lean counterexample**: `Papers.arxiv_2308_02998.interval_logLength_bound_counterexample` (`Errata.lean`) verifies at `Γ = 10`, `a = 2`, `b = 2 * exp 10` that `1 < a < b` and `Real.log (b / a) = Γ`, while `Real.log a / Real.log b < 1 / Γ`.
* **Amended formalization**: Proposition 3.9 (`SecondGapPrinciple.lean`) proves that the logarithmic heights `h(β)` are covered by at most `N - 1` intervals `[a_k, b_k]` with endpoint ratio `b_k / a_k ≤ Γ` (in particular `logLength (a_k) (b_k) < Γ`), and combining this with minimum attainment from `FirstGapPrinciple` gives half-open ratio intervals `[a_k, Γ * a_k)` (`exists_Ico_cover_of_isApproxSol_of_min`). The pigeonhole lemma `gap_seq_card_lt_of_mem_Ico` (`MainTheorem.lean`) then directly proves `r < 1 + Real.log Γ / Real.log (1 + ε / 2)` on each `[a_k, Γ * a_k)`.

### Minor Notational Adjustments

The following minor notational points in `Dioph_Inequalities.tex` were handled directly in the formalization without changing mathematical content:

* **Domain of integration in Definition 2.6 (line 220)**: the display writes $\int_S \log^+ |\beta|_\omega \, d\mu(\omega)$ rather than $\int_\Omega \log^+ |\beta|_\omega \, d\mu(\omega)$; `AdelicCurve.logHeight` integrates over $\Omega$.
* **Distinctness in `\label{prop:liou}` (Proposition 2.7, line 228)**: the integral Liouville inequality requires $\alpha \neq \beta$ so that $\log |\alpha - \beta|_\omega$ is integrable on $\Omega$ (`integral_liouville_inequality`).
* **Typographical brace in `\label{defn:north}` (Definition 2.8, line 238)**: $\{\alpha \in \mathbb{K} : h(a)\} \le C$ stands for $\{\alpha \in \mathbb{K} : h(\alpha) \le C\}$ (`AdelicCurve.HasNorthcott`).
* **Restriction to `S` in `\label{eps1}` and `\label{eps2}` (lines 268, 277)**: the proofs integrate $\theta$ over $\Omega_\infty$ and $\Omega_0$, whereas `θ` is given as nonnegative and integrable on `S`; `FirstGapPrinciple.lean` integrates over `S ∩ X.archSet` and `S ∩ X.nonarchSet`, avoiding any extension of `θ` off `S`, and uses `0 < X.logHeight β₁` so the quotient `X.logHeight β₂ / X.logHeight β₁` is well-defined.
* **Matrix dimensions and normalization in Theorem 3.8 (`\label{thm:teoremadue}`, line 373)**: $T(\bm{\beta})$ has size $(n + 1) \times N$ (`α : Fin n → Fin N → K`, `β : Fin N → K`), and the normalization $h(2) \le \log 2$ introduced in Section 2 (line 226) is explicit via `[X.IsNormalized]` in `AdelicCurve.integral_le_of_hasHGap_of_isColumnBounding`.

## Source & Attribution

- **Title**: *A note on some Diophantine inequalities over adelic curves*
- **Author(s)**: Paolo Dolce
- **Copyright**: Copyright © 2023 Paolo Dolce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02998 (`arXiv:2308.02998`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, remarks, and theorems in the compiled body of `Dioph_Inequalities.tex`, built directly over canonical adelic curves (`AdelicCurve K Ω`), Ostrowski archimedean splitting, the integral Liouville inequality, and the adelic Dyson approximation framework in `PaperLib.NumberTheory.AdelicCurve`:

* **Amended statements**: Theorem 1.2 (`\label{thm:main_th}`), Proposition 3.1 (`\label{prop:gap1}`), Remark 3.2, and Proposition 3.9 (`\label{prop:gap2}`) are proved in their sharp amended forms (reversing the parameter inequality `A ≤ 4^(2N!) ∏ H(α_i)^(2N!/n)` to `4^(2N!) ∏ H(α_i)^(2N!/n) ≤ A`, fixing the inverted threshold signs in `\label{eq: cond_h_1}` and Remark 3.2, and using ratio-bounded intervals `b_k / a_k ≤ Γ` on logarithmic heights); literal counterexamples to the un-repaired source statements are proved in `Errata.lean` and documented in `## Formalization Notes`.
* **Examples 2.3–2.5 boundary**: Examples 2.4 and 2.5 informally mention general arithmetic function fields (citing Vojta) and higher-dimensional polarized algebraic function fields (`d ≥ 1` variables, citing Chen–Moriwaki); the formalization constructs arbitrary number fields `NumberField.adelicCurve K` (Example 2.3) and univariate rational function fields `RatFunc.adelicCurve k` (`d = 1`, failing Northcott's property when `k` is infinite), without formalizing general arithmetic function fields or higher-dimensional (`d ≥ 2`) polarized function fields.

## Section-to-Module Mapping

| Paper Section / Label | Key Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1, `\label{eq:main_system}` | Diophantine inequality system `(1)`, solution sets `ℬ`, height thresholds, `A ≤ 1` behavior | `Preliminaries.lean`: `IsApproxSol`, `approxSolSet`, `bigApproxSolSet`, `mainThreshold`, `sharpGap1Threshold`, `mainThreshold_nonpos_of_le_one`, `bigApproxSolSet_mainThreshold_eq_approxSolSet_of_le_one`, `integrableOn_of_isApproxSol`, `exists_mem_bigApproxSolSet_rat` |
| Section 1, `\label{eq:main_and_roth}` | Derivation of modified Roth inequality `(2)` for any measurable selector `S → Fin n` | `Preliminaries.lean`: `integrable_log_absVal_sub_choice`, `integrableOn_log_absVal_sub_choice`, `integral_div_le_neg_integral_of_isApproxSol`, `integral_div_le_neg_integral_of_isApproxSol'` |
| Section 1 & Section 3.3, `\label{thm:main_th}` | Repaired quantitative finiteness and cardinality bound on `ℬ`, interval pigeonhole bound, non-Northcott joint witness | `MainTheorem.lean`: `gap_seq_card_lt_of_mem_Ico`, `finite_bigApproxSolSet_inter_logHeight_le`, `exists_min_of_subset_image_logHeight`, `finite_and_ncard_bigApproxSolSet_inter_Ico_lt`, `finite_and_ncard_bigApproxSolSet_log_lt`, `finite_and_ncard_bigApproxSolSet_mainThreshold_lt`, `ratFunc_main_theorem_joint_witness` |
| Section 2 (`\label{AdCu}`, `\label{eq:pr_for}`, Def. 2.6, `\label{defn:north}`) | Adelic curves, `Ω_∞` / `Ω_0`, properness, heights `h` and `H`, Ostrowski splitting, normalization, Northcott property | `PaperLib.NumberTheory.AdelicCurve.Basic`: `AdelicCurve`, `archSet`, `nonarchSet`, `archExponent`, `IsProper`, `logHeight`, `mulHeight`, `IsNormalized`, `HasNorthcott` |
| Section 2, Example 2.3 (`\label{counting}`) & Example 2.5 (`d = 1`) | Number fields with normalized place weights (counting measure over `ℚ`), rational function fields failing Northcott | `Preliminaries.lean`: `example_numberField_adelicCurve`, `example_numberField_adelicCurve_rat`, `example_ratFunc_adelicCurve` |
| Section 2, Proposition 2.7 (`\label{prop:liou}`) | Integral Liouville lower bound on proper normalized adelic curves | `Preliminaries.lean`: `integral_liouville_inequality` |
| Section 3.1, `\label{prop:gap1}`, `\label{eq: cond_h_1}`, `\label{eps1}`, `\label{eps2}`, Remark 3.2 | Archimedean / nonarchimedean integral bounds and repaired first gap principle (`h(β₂) / h(β₁) ≥ 1 + ε / 2`) | `FirstGapPrinciple.lean`: `setIntegral_neg_log_sub_inter_archSet_ge`, `setIntegral_neg_log_sub_inter_nonarchSet_ge`, `setIntegral_neg_log_sub_ge_of_isApproxSol`, `logHeight_div_ge_one_add_half_eps`, `logHeight_div_ge_one_add_half_eps_of_lintegral`, `logHeight_injOn_of_gap1`, `sharpGap1Threshold_nonpos_iff`, `logHeight_div_ge_of_large_A` |
| Section 3.2, Defs. 3.4–3.6, `\label{rem_forthelemma}`, Theorem 3.8 (`\label{thm:teoremadue}`) | Approximation matrix distinctness, height scales `ρ_j` and `ρ'_j`, `h`-gap, column-bounding, adelic Dyson approximation `megatheorem` | `PaperLib.NumberTheory.AdelicCurve.DysonApproximation`: `HasComponentwiseDistinctRows`, `boxRho`, `boxRho'`, `HasHGap`, `IsColumnBounding`, `integral_le_of_hasHGap_of_isColumnBounding` |
| Section 3.2, Def. 3.3, `\label{eq:h_gap}`, Proposition 3.9 (`\label{prop:gap2}`) | Logarithmic length, strict Lindemann–Weierstrass bound for `N`, `h`-gap contradiction, repaired covering by `≤ N - 1` intervals | `SecondGapPrinciple.lean`: `logLength`, `two_one_sq_mul_log_lt_ceil`, `no_hGap_chain_of_isApproxSol`, `exists_Icc_cover_of_no_strict_chain`, `exists_Ico_cover_of_min_exists`, `exists_interval_cover_of_isApproxSol`, `exists_Ico_cover_of_isApproxSol_of_min` |
| Statement discrepancies (`\label{prop:gap1}`, Remark 3.2, `\label{prop:gap2}`, `\label{thm:main_th}`) | Counterexamples over `ℚ` and `ℚ(T)` to literal statements | `Errata.lean`: `prop_gap1_literal_counterexample`, `thm_main_th_ratFunc_infinite_counterexample`, `prop_gap2_and_thm_main_literal_counterexample`, `interval_logLength_bound_counterexample` |
