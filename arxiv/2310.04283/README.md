# Error Propagation of Inexact Hotelling's Deflation for Principal Component Analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2310.04283v2** (*On the Error-Propagation of Inexact Hotelling's Deflation for Principal Component Analysis*). All definitions, lemmas, propositions, theorems, corollaries, spherical probability bounds, counterexamples, and non-vacuity witnesses are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2310_04283`, reusing matrix-eigenvalue, Ky Fan / Courant–Fischer variational, inner-product, and spherical-measure foundations from Mathlib and TauCeti.

## Source & Attribution

- **Title**: *On the Error-Propagation of Inexact Hotelling's Deflation for Principal Component Analysis*
- **Author(s)**: Fangshuo Liao, Junhyung Lyle Kim, Cruz Barnum, Anastasios Kyrillidis
- **Copyright**: Copyright © 2023 Fangshuo Liao, Junhyung Lyle Kim, Cruz Barnum, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04283 (`arXiv:2310.04283v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

- **Scope and axioms**: Every theoretical claim in `example_paper.tex` (`arXiv:2310.04283v2`) — across Sections 1–4 and Appendices A–D — is formalized and proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Figures and empirical experiments**: All four included PDF figures (`DeflationSpecClst.pdf`, `MatDiffAlign.pdf`, `inner_inner_compare.pdf`, `inner_norm_compare.pdf`) depict empirical plots rather than mathematical definitions or theorem proofs. The underlying similarity-graph, normalized Laplacian, and clustering mutual-information definitions from Appendix D (experimental details and mutual information metric) are formalized (`rbfWeight`, `normalizedLaplacian`, `clusteringMutualInfo`); numerical MNIST experiment curves are empirical measurements outside formal proof scope.
- **Repaired source discrepancies and non-vacuity**: Nine minor statement/formula discrepancies found in `arXiv:2310.04283v2` are logged with sharp repaired formulations (and explicit compiling Lean counterexamples for each refuted literal inequality) in [Formalization Notes](#formalization-notes), with all downstream results proved on the sharp hypotheses. Joint intended-domain non-vacuity is established on concrete 3-dimensional spectral instances (`exampleSpectrumSetupFinThree_agnostic_witness` and `exampleSpectrumSetupFinThree_powerIter_witness`) exhibiting strictly positive sub-routine errors `0 < ‖δ_k‖₂` at every step.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2310_04283/Setup.lean` | Matrix norms, rank-one outer products, single/multi PCA variational bounds, `SpectrumSetup`, empirical/ideal deflation, Weyl & Davis–Kahan bounds, sequence recurrences, Appendix D clustering definitions |
| `Papers/arxiv_2310_04283/AgnosticError.lean` | Section 3 & Appendix A: one-step Frobenius error propagation, top-eigenvector perturbation, Theorem 3.1, Remarks 1–4, Corollaries 3.2–3.3, unnormalized `‖δ₀‖ = 1/6` counterexample, 3D agnostic witness |
| `Papers/arxiv_2310_04283/PowerIterationTools.lean` | Power iteration convergence (Lemma C.2), geometric-power summation (Lemma C.5), power-law growth bound, unconditional uniform sphere initialization probability (Lemma 4.3), perturbed power iteration (Lemma 4.4), and 3 counterexamples |
| `Papers/arxiv_2310_04283/NeumannSubspace.lean` | Directional deflation residue (Lemma 4.5), eigenvector inner-product identity (Lemma 4.6), Neumann eigenvector expansion (Lemma B.1), Neumann subspace approximation (Lemma B.2), top-component lower bound (Lemma 4.7), and 2 counterexamples |
| `Papers/arxiv_2310_04283/PowerIterationDeflation.lean` | Recursive power-iteration deflation, Weyl ratio bounds, tail alignment induction, corrected Lemma 4.8 (`pw_top_eig_diff_corrected`), and counterexample to un-squared `4.8 / λ_k*` |
| `Papers/arxiv_2310_04283/PowerIterationGrowth.lean` | Uniform corrected growth constant `correctedGrowthMax` (`𝒢'`), comparison `𝒢 ≤ 𝒢'`, sign-invariance lemmas, geometric tail summation |
| `Papers/arxiv_2310_04283/PowerIterationMain.lean` | Theorem 4.1 (`powerIter_deflation_error_bound`): constant-base `8^{k - k'}` error propagation for power-iteration deflation with the paper's `𝒢_k` |
| `Papers/arxiv_2310_04283/PowerIterationComplexity.lean` | Remark 5 (`powerIter_deflation_error_bound_remark5`), Corollary 4.2 (`powerIter_deflation_eps_accuracy_aligned`, `powerIter_deflation_eps_accuracy`), and Remark 6 (`powerIter_deflation_eps_accuracy_of_const_gap`) with `𝒢` |
| `Papers/arxiv_2310_04283/PowerIterationWitness.lean` | Remark 7 power-law bounds (`powerIterGrowthMax_powerLaw_le` and comparison with `𝒢'`), Corollary 4.2 sign-orientation counterexample, and joint 3D non-vacuity witness for Theorem 4.1, Remark 5, Corollary 4.2, and Remark 6 |

## Key Theorems & Source Correspondence

| Paper Reference (`example_paper.tex`) | Lean Declaration(s) in `Papers.arxiv_2310_04283` |
| :--- | :--- |
| Single/multi-component PCA (Eqs. (1)–(2)) | `empiricalCov`, `rayleighQuotient`, `multiPcaObjective`, `rayleighQuotient_le_top`, `multiPcaObjective_le_sum_top`, `multiPcaObjective_attained` |
| Algorithm 1 & Hotelling / ideal deflation (Eqs. (3)–(4)) | `deflateStep`, `deflateStep_eq_sub_mul`, `empiricalDeflation`, `idealDeflation`, `powerIterDeflation` |
| Standing spectral setup (Assumption 2.1) | `SpectrumSetup`, `SpectrumSetup.eigengap`, `SpectrumSetup.minEigengap`, `exampleSpectrumSetupFinThree` |
| Weyl's inequality & Davis–Kahan (Lemmas 2.2–2.3, Theorem A.1) | `abs_sortedEigenvalue_sub_le_spectralNorm`, `abs_sortedEigenvalue_sub_le_frobNorm`, `davis_kahan_sinTheta_top` |
| Lemma 3.4 (Eq. (12), Appendix A.1) | `matrix_diff_propagate_of_unit`, `matrix_diff_propagate_of_le_three_twentieths`, `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit`, `poly_factor_at_one_sixth`, `counterexample_matrix_diff_propagate_unnormalized` |
| Lemma 3.5 (Eq. (13)) | `sinTheta_empiricalTopEigenvector_uStar_le`, `norm_empiricalTopEigenvector_sub_uStar_le` |
| Theorem 3.1 & Remarks 1–2 (Eqs. (6)–(7)) | `agnosticGrowthFactor`, `agnostic_deflation_matrix_error_bound`, `agnostic_deflation_error_bound`, `agnostic_requirement_of_pointwise_bound`, `powerLaw_agnosticGrowthFactor`, `agnostic_summand_le_eps_iff` |
| Corollaries 3.2 & 3.3 (Eqs. (8)–(9)) | `agnostic_deflation_eps_accuracy_of_delta_bound`, `agnostic_deflation_eps_accuracy_of_iteration_lower_bound`, `agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise` |
| Theorem 4.1 & Remark 5 (Eqs. (15)–(18)) | `powerIter_deflation_error_bound`, `powerIter_deflation_remark5_conditions`, `powerIter_deflation_error_bound_remark5` |
| Corollary 4.2 & Remarks 6–7 (Eq. (19)) | `powerIter_deflation_eps_accuracy_aligned`, `powerIter_deflation_eps_accuracy`, `powerIter_deflation_eps_accuracy_of_le_one`, `powerIter_deflation_eps_accuracy_of_const_gap`, `powerIter_deflation_eps_accuracy_of_const_gap_of_le_one`, `powerLaw_growth_constant_le`, `powerIterGrowthMax_powerLaw_le`, `powerLaw_correctedGrowthConst_le`, `correctedGrowthMax_powerLaw_le`, `counterexample_cor_power_iteration2_unaligned_sign` |
| Lemma 4.3 | `TauCeti.Probability.uniformSphereMeasure`, `uniformSphereMeasure_abs_inner_lt_le`, `init_property_uniformSphere`, `init_property_uniformSphere_adapted` |
| Lemma 4.4 (Eq. (20)) | `abs_inner_powerIter_perturbed_eigenvector_le`, `abs_inner_powerIter_perturbed_eigenvector_le_of_one_le`, `counterexample_pw_mat_perturb_extra_sigmaStar_factor` |
| Lemma 4.5 (Eq. (21)) | `toEuclideanLin_idealDeflation_sub_empiricalDeflation_uStar`, `norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm`, `norm_idealDeflation_sub_empiricalDeflation_uStar_le`, `counterexample_matrix_diff_align_indefinite` |
| Lemma 4.6 & Eq. (24) | `abs_inner_eigenvector_le_div_of_ne`, `inner_eigenvector_uStar_eq_div`, `abs_inner_eigenvector_uStar_le_div` |
| Lemmas B.1, B.2 & 4.7 (Eq. (25)) | `neumann_partial_sum_eq`, `neumann_expansion_eigenvector`, `counterexample_neumann_expansion_at_boundary`, `neumann_subspace_approx_le`, `inner_sq_uStar_ge_sharp_of_spectralNorm_le`, `inner_sq_uStar_ge_of_spectralNorm_le`, `inner_sq_uStar_ge_of_frobNorm_le` |
| Lemma 4.8 | `pw_top_eig_diff_corrected`, `counterexample_pw_top_eig_diff_missing_sq` |
| Appendix C Lemmas (Lemmas C.1–C.6) | `idealDeflation_eq_sum`, `powerIter_convergence_sq_le`, `norm_powerIter_sub_alignedUnitVec_le`, `counterexample_pw_convergence_without_init_alignment`, `sum_acc_seq_growth_exact`, `sum_acc_seq_growth_le`, `prod_sum_seq_eq`, `prod_sum_seq_le_of_nonpos`, `sum_geo_pow_le_of_log_lt`, `counterexample_sum_geo_pow_swapped_log`, `abs_inner_powerIter_eigenvector_le` |
| Appendix D Clustering Metric | `rbfWeight`, `normalizedLaplacian`, `clusteringMutualInfo` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2310_04283.PowerIterationMain --module Papers.arxiv_2310_04283.PowerIterationWitness
```

## Formalization Notes

All entries below document mathematical discrepancies verified in `example_paper.tex` (`arXiv:2310.04283v2`), *On the Error-Propagation of Inexact Hotelling's Deflation for Principal Component Analysis* by Fangshuo Liao, Junhyung Lyle Kim, Cruz Barnum, and Anastasios Kyrillidis. Every entry includes the sharp repaired or instantiated formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2310_04283`, together with a compiling Lean counterexample for each refuted literal inequality.

---

### 1. Cubic Error Factor in Lemma 3.4 (Eq. (12), Appendix A.1, `example_paper.tex:372–382, 655–662`)

- **Source discrepancy**: In the unnormalized error-bound calculation (`example_paper.tex:656–658`), for `‖δ_k‖₂ = 1/6` the paper evaluates `(2 + 1/6)(1 + (7/6)²) = 1014/216 ≤ 5`, whereas the exact value is `1105/216 > 5`. (Additionally, `example_paper.tex:395` drops `λ_k*` from `2 λ_k* / 𝒯_k`, and `example_paper.tex:634` writes `|λ_k - λ_k| ≤ λ_k + Δ_k` in place of `|λ_k - λ_k*| ≤ Δ_k` and `λ_k* + Δ_k`.)
- **Counterexample (`AgnosticError.lean`)**: `Papers.arxiv_2310_04283.poly_factor_at_one_sixth` verifies `(2 + 1/6)(1 + (7/6)²) = 1105/216` while `(2 + 3/20)(1 + (23/20)²) ≤ 5`, and `Papers.arxiv_2310_04283.counterexample_matrix_diff_propagate_unnormalized` exhibits `v 0 = (7/6) • u₀*` (`‖δ₀‖₂ = 1/6`) on `exampleSpectrumSetupFinThree` where `‖Σ₁ - Σ₁*‖_F = 1105/1296 > 5/6`.
- **Sharp repair**: Under the paper's normalization condition `‖v_k‖₂ = 1` (`example_paper.tex:164`), the stated `5 λ_k* ‖δ_k‖₂` bound holds unconditionally for `‖δ_k‖₂ ≤ 1/6` (`matrix_diff_propagate_of_unit`, `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit`); without unit normalization, it holds for `‖δ_k‖₂ ≤ 3/20` (`matrix_diff_propagate_of_le_three_twentieths`, `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le`).

---

### 2. Step vs. Worst-Case Eigenvalue in Corollary 3.3 (Eq. (9), `example_paper.tex:335–344`)

- **Source discrepancy**: Equation (9) in Corollary 3.3 writes `min{ε λ_k*, 𝒯_{K,min}}` (using the step index `k`) inside a single logarithm `log(c₀ K / min{ε λ_k*, 𝒯_{K,min}})`, whereas Eq. (8) in Corollary 3.2 (`example_paper.tex:327`) requires `min{ε λ_K*, 𝒯_{K,min}}`. Setting `m = min{ε λ_k*, 𝒯_{K,min}}` yields `m² ≤ min{ε λ_K*, 𝒯_{K,min}}` (since `m ≤ ε`, `m ≤ 𝒯_{K,min} ≤ λ_K*`, and `m ≤ 1`), which introduces an outer factor of `2` on the logarithm.
- **Formalization (`AgnosticError.lean`)**: Both the sharp worst-case `λ_K*` corollary (`Papers.arxiv_2310_04283.agnostic_deflation_eps_accuracy_of_iteration_lower_bound`) and the pointwise `λ_{k'}*` corollary with factor `2` (`Papers.arxiv_2310_04283.agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise`) are proved.

---

### 3. Omitted Initial-Alignment Factor in Lemma C.2 (`example_paper.tex:1217–1254`)

- **Source discrepancy**: Lemma C.2 omits a nonzero initial alignment hypothesis `|x₀ᵀ a₁| ≥ c₀⁻¹ > 0` (the proof at `example_paper.tex:1241` uses `‖M^t x₀‖₂ ≤ σ₁^t` in the opposite direction needed to lower-bound the denominator `‖M^t x₀‖₂⁻¹`) and writes `(σ₂/σ₁)^t` in the statement (`1221`) vs. `(σ₂/σ₁)^{2t}` in the proof (`1251`).
- **Counterexample (`PowerIterationTools.lean`)**: `Papers.arxiv_2310_04283.counterexample_pw_convergence_without_init_alignment` constructs unit vector `x₀ = (9/41) u₀* + (40/41) u₁*` (`⟪x₀, u₀*⟫ = 9/41 > 0`) on `exampleSpectrumSetupFinThree.sigma` at `t = 2`, showing `min_{s ∈ {±1}} ‖s • x₂ - u₀*‖₂² > 8/13`, exceeding both `2 (1/2)² = 1/2` and `2 (1/2)⁴ = 1/8`.
- **Sharp repair**: `powerIter_convergence_sq_le` and `norm_powerIter_sub_alignedUnitVec_le` prove `min_{s ∈ {±1}} ‖s • x_t - a₁‖₂² ≤ 2 c₀² (σ₂/σ₁)^{2t}` under `c₀⁻¹ ≤ |⟪x₀, a₁⟫|`.

---

### 4. Reversed Logarithmic Denominator Sign in Lemma C.5 (`example_paper.tex:1310–1334`)

- **Source discrepancy**: The condition at `example_paper.tex:1316` writes `t > log g / (log p_{k'} - log p_{k'+1})`, whose denominator is strictly negative for an increasing positive sequence `p_{k'} < p_{k'+1}` (whereas the proof at `example_paper.tex:1322` uses `log p_{k'+1} - log p_{k'} > 0`).
- **Counterexample (`PowerIterationTools.lean`)**: `Papers.arxiv_2310_04283.counterexample_sum_geo_pow_swapped_log` verifies that `p k' = k' + 1`, `g = 4`, `t = 1` satisfies `t > log g / (log p₀ - log p₁)` while the stated upper bound evaluates to `-1/2 < 3/2 = S₂`.
- **Sharp repair**: `sum_geo_pow_le_of_log_lt` and `sum_geo_pow_le_two_mul_of_log_le` establish the series bound with `log p_{k'+1} - log p_{k'} > 0`.

---

### 5. Recurrence Unrolling Exponent (`σ_j*` Scaling) in Lemma 4.4 (Eq. (20), `example_paper.tex:485–492, 822–846`)

- **Source discrepancy**: Unrolling `x̂_tᵀ a_j* = σ_j* x̂_{t-1}ᵀ a_j* + x̂_{t-1}ᵀ H a_j*` gives exponent `σ_j*^{t - 1 - t'}` rather than `σ_j*^{t - t'}` at `example_paper.tex:824` (along with index typos `σ_i*` at `824, 835`, `σ_j*^k` at `835`, and `|x₀ᵀ a_j|` at `840`). This shift inserts an extraneous numerator factor `σ_j*` into `(σ_j* / (σ₁ - σ_j*)) ‖H a_j*‖₂` at `example_paper.tex:491`, which fails whenever `0 < σ_j* < 1`.
- **Counterexample (`PowerIterationTools.lean`)**: `Papers.arxiv_2310_04283.counterexample_pw_mat_perturb_extra_sigmaStar_factor` builds a `3 × 3` symmetric perturbation with `σ₂* = 1/100 < 1` (`0`-based `S.lamStar 1 = 1/100`) violating the `σ_j*`-scaled inequality at `t = 1`.
- **Sharp repair**: `abs_inner_powerIter_perturbed_eigenvector_le` proves `|x_tᵀ a_j*| ≤ c₀ ((σ_j*/σ₁)^t + (1/(σ₁ - σ_j*)) ‖H a_j*‖₂)` unconditionally (and `abs_inner_powerIter_perturbed_eigenvector_le_of_one_le` recovers the `σ_j*` numerator when `1 ≤ σ_j*`).

---

### 6. Positive-Dominance Hypothesis Omitted in Lemma 4.5 (Eq. (21), `example_paper.tex:499–505, 848–895`)

- **Source discrepancy**: Bounding `|v_{k'}ᵀ Σ_{k'} v_{k'}|` by `λ_{k'} = λ₁(Σ_{k'})` at `example_paper.tex:889–894` omits a positive-dominance condition on `Σ_{k'}`: an indefinite deflated matrix can have a negative eigenvalue of magnitude strictly greater than `λ₁(Σ_{k'})`. (Also note `example_paper.tex:524–525` shifts `(λ_j*/λ_k)^{t-1}` for `(λ_j*/λ_k)^t` while absorbing `λ_{k'} ≤ 1`.)
- **Counterexample (`NeumannSubspace.lean`)**: `Papers.arxiv_2310_04283.counterexample_matrix_diff_align_indefinite` constructs an explicit 4-dimensional rational `SpectrumSetup 4` with exact unit power-iteration iterates where `Σ₂` has leading eigenvalue `2/179` and negative eigenvalue `-45/179`, violating `‖(Σ₃* - Σ₃) u₃*‖₂ ≤ ∑_{k'<3} λ₁(Σ_{k'}) |v_{k'}ᵀ u₃*|`.
- **Sharp repair**: `norm_idealDeflation_sub_empiricalDeflation_uStar_le_spectralNorm` holds unconditionally with `spectralNorm (Σ_{k'})`, and `norm_idealDeflation_sub_empiricalDeflation_uStar_le` proves the paper's `λ₁(Σ_{k'})` bound under `spectralNorm (Σ_{k'} - Σ_{k'}*) ≤ (1/2) λ_{k'}*` (automatically satisfied in Theorem 4.1).

---

### 7. Boundary Inequality in Lemma B.1 (`example_paper.tex:923–929`)

- **Source discrepancy**: The statement writes non-strict `‖H‖₂ ≤ |σ_i|` instead of strict `‖H‖₂ < |σ_i|` (from Eldridge–Belkin–Wang 2017, Theorem 7). At equality `‖H‖₂ = |σ_i|`, every Neumann series converges, while `a` can lie in the kernel of `M*` and `I - σ_i⁻¹ H`. (Minor index typos also appear in Lemma 2.3 / Theorem A.1 at `example_paper.tex:281, 670` and `σ_i^s` at `942`.)
- **Counterexample (`NeumannSubspace.lean`)**: `Papers.arxiv_2310_04283.counterexample_neumann_expansion_at_boundary` exhibits `M* = e₀ e₀ᵀ`, `H = e₁ e₁ᵀ`, `M = I₂`, `a = e₁`, `σ = 1` with `‖H‖₂ = |σ| = 1`, where all Neumann series terminate at `s = 0` yet the expansion sum equals `0 ≠ e₁`.
- **Sharp repair**: `neumann_expansion_eigenvector` proves convergence and the identity under strict `spectralNorm H < |σ|`.

---

### 8. Dropped Exponent on `λ_k*` in Lemma 4.8, Growth Constant `𝒢'_k` vs. `𝒢_k`, and Section 4 Constants (Theorem 4.1, `example_paper.tex:413–433, 442–464, 474–475, 560–569, 1008–1177`)

- **Source discrepancies**:
  1. When substituting Lemma 4.7 (`2.4 / λ_k*^2`, `example_paper.tex:555`) into `‖u_k - u_k*‖₂² ≤ 2 (1 - (u_kᵀ u_k*)²)`, Lemma 4.8 drops the square on `λ_k*` and writes `4.8 / λ_k*` (`example_paper.tex:566, 1094, 1098, 1111, 1120`), which fails for `λ_k* < 1`.
  2. Propagating the corrected Lemma 4.4 bound (without the spurious `σ_j*` numerator factor) through the proof of Lemma 4.8 (`example_paper.tex:1013–1046`) changes the per-step growth factor in **Lemma 4.8** (`pw_top_eig_diff_corrected`) from `𝒢_k = 1 + c₀ λ_k* λ_{k+1}* / 𝒯_k` (`powerIterGrowthConst`) to `𝒢'_k = 1 + c₀ λ_k* / 𝒯_k` (`correctedGrowthConst`). Under power-law decay `λ_k* = k^{-γ}` (`γ ≥ 1`) in Remark 7 (`example_paper.tex:474–475`), `𝒢 ≤ c₀ + 1` (`powerLaw_growth_constant_le`, `powerIterGrowthMax_powerLaw_le`), whereas `1 + c₀ < 𝒢'_k ≤ 1 + c₀ (k + 2)^γ` (`powerLaw_correctedGrowthConst_le`, `correctedGrowthMax_powerLaw_le`). Nevertheless, **Theorem 4.1**, **Remark 5**, **Corollary 4.2**, and **Remark 6** retain the paper's exact `𝒢_k` / `𝒢` verbatim because Eq. (16) (`ht_sum`) and Corollary 4.2's log-budget already imply `2 𝒢'_k ≤ 1120 c₀ / 𝒯_{K,min} ≤ r_{k'}^{-t}` for all `k' < k < K`.
  3. Additional localized typos in Theorem 4.1 / Remark 5 / Corollary 4.2 / Remark 6: swapped index `k'` / `k` in Eq. (15) (`417`) and Eq. (16) (`424`) with `8^{K - 1 - k'}` scaling in 0-based form, omitted `c₀` factor in `‖δ_k‖₂ ≤ 2 (λ₂(Σ_k)/λ_k)^t` (`1159`), explicit outer constant `11` for `Ω(·)` in Corollary 4.2 and Remark 6, and `min ε 1` inside `log(c₀ K / (min ε 1 · 𝒯_{K,min}))` when `ε > 1` so the Remark 5 budget holds for all `ε > 0` (with `powerIter_deflation_eps_accuracy_of_le_one` and `powerIter_deflation_eps_accuracy_of_const_gap_of_le_one` omitting `min ε 1` when `ε ≤ 1`). Importantly, in Theorem 4.1 the missing square in Lemma 4.8 cancels against `λ_k*` (`2 λ_k* √((24/5)/λ_k*^2) Δ_k = 2 √(24/5) Δ_k < 5 Δ_k`), preserving the `8^{k - k'}` base!
- **Counterexample (`PowerIterationDeflation.lean`)**: `Papers.arxiv_2310_04283.counterexample_pw_top_eig_diff_missing_sq` exhibits a concrete 3-dimensional `SpectrumSetup 3` (`λ* = ![1, 1/30, 1/3000]`, `c₀ = 10`, `t = 3`) satisfying all stated hypotheses (and both `𝒢_k` and `𝒢'_k` logarithmic conditions) while violating the un-squared `4.8 / λ_k*` inequality.
- **Sharp repair**: `pw_top_eig_diff_corrected` restores `(24/5) / λ_k*^2` and `correctedGrowthConst` (`𝒢'_k`), while `powerIter_deflation_error_bound`, `powerIter_deflation_error_bound_remark5`, `powerIter_deflation_eps_accuracy`, and `powerIter_deflation_eps_accuracy_of_const_gap` prove Theorem 4.1, Remark 5, Corollary 4.2, and Remark 6 in full using the paper's exact `powerIterGrowthConst` (`𝒢_k`) and `powerIterGrowthMax` (`𝒢`).

---

### 9. Sign-Orientation Condition for Literal `‖v_k - u_k‖₂ ≤ ε` in Corollary 4.2 (Eq. (19), `example_paper.tex:451–461`)

- **Source discrepancy**: Theorem 4.1 and Corollary 4.2 only assume `|x_{0,k}ᵀ u_k| ≥ c₀⁻¹ > 0`, which leaves the sign of `x_{0,k}ᵀ u_k` unconstrained. Power iteration converges to `+u_k` when `x_{0,k}ᵀ u_k > 0` and to `-u_k` when `x_{0,k}ᵀ u_k < 0`, so in the negative-inner-product case `‖v_k - u_k‖₂` approaches `2` rather than `0`.
- **Counterexample (`PowerIterationWitness.lean`)**: `Papers.arxiv_2310_04283.counterexample_cor_power_iteration2_unaligned_sign` constructs a 3-dimensional instance on `exampleSpectrumSetupFinThree` (`K = 2`, `c₀ = 2`, `ε = 1/10`, `t = 400`, `x₀ 0 = -u₀*`, `x₀ 1 = u₁*`) satisfying all hypotheses of Corollary 4.2 without sign orientation (while the sign-aligned distance vanishes), yet `‖v₀ - u₀‖₂ = 2 > 1/10` and `‖v₀ - u₀*‖₂ = 2 > 1/10`.
- **Sharp repair**: `powerIter_deflation_eps_accuracy_aligned` proves `‖alignedUnitVec (v_k) u_k - u_k‖₂ ≤ ε` and `‖alignedUnitVec (v_k) u_k* - u_k*‖₂ ≤ ε` unconditionally, and `powerIter_deflation_eps_accuracy` proves literal `‖v_k - u_k‖₂ ≤ ε` and `‖v_k - u_k*‖₂ ≤ ε` under the consistent orientation condition `0 ≤ ⟪x₀ k, u_k⟫`.
