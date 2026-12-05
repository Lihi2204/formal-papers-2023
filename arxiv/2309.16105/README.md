# Differentially Private Secure Multiplication (arXiv:2309.16105v1)

Lean 4 formalization of Viveck R. Cadambe, Ateet Devulapalli, Haewon Jeong, and Flavio P. Calmon, *"Differentially Private Secure Multiplication: Hiding Information in the Rubble of Noise"* (`arXiv:2309.16105v1`).

All declarations are packaged inside `namespace Papers.arxiv_2309_16105` and compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Differentially Private Secure Multiplication: Hiding Information in the Rubble of Noise*
- **Author(s)**: Viveck R. Cadambe, Ateet Devulapalli, Haewon Jeong, Flavio P. Calmon
- **Copyright**: Copyright © 2023 Viveck R. Cadambe, Ateet Devulapalli, Haewon Jeong, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.16105 (`arXiv:2309.16105v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every compiled mathematical definition, assumption, lemma, theorem, corollary, remark, matrix extension, finite-precision quantization bound, and Appendix A/B/C baseline derivation of `arXiv:2309.16105v1` is formalized inside `Papers/arxiv_2309_16105/`:

- **Compiled-source formula and step adjustments (`arXiv:2309.16105v1`):**
  1. **Matrix inner-dimension factor `L` and second-moment wording in Theorem 6.1(ii) (`matrix.tex:84-87`, `thm:matrix`, `arXiv:2309.16105v1`):** The compiled display `LMSE(C_matrix) ≤ sup LMSE(C)` omits the inner matrix dimension factor `L` (whereas the covariance calculation at `matrix.tex:169-173` scales entrywise variance by `L`), and `matrix.tex:86` writes "standard deviation `η`" where `matrix.tex:55, 147` define `η` as the second-moment bound `E[A[m, l]²] ≤ η`. Counterexample under all standing hypotheses: `Papers.arxiv_2309_16105.counterexample_thm_matrix_missing_factor_L` (`M = 1, L = 2, K = 1, N = 1, η = 1`, giving `matrixLMSE = 3 / 2 > 3 / 4 = sup LMSE(C)`); repaired theorems: `Papers.arxiv_2309_16105.thm_matrix_lmse_le` and `Papers.arxiv_2309_16105.thm_matrix_lmse_eq_of_var_eq`.
  2. **Subtractive dithered quantizer formula (`precision.tex:44`, `arXiv:2309.16105v1`):** The compiled display writes `Q_i^(A)(x) = Q_Λ(x) + D_i^(A)` without subtracting `D_i^(A)` inside `Q_Λ`, under which the quantization error expectation varies with `x` (`Papers.arxiv_2309_16105.counterexample_precision_non_subtractive_quantizer` at `Δ = 1, x = 0` vs `x = 1 / 4`). Formalized with subtractive dithering `Q_Λ(x - d) + d` (`Papers.arxiv_2309_16105.subtractiveQuantize`) in `cryptoLemma_indep_and_law` and `cryptoLemma_prod_family`.
  3. **Fourth-order quantization product term (`precision.tex:77`, `eq:prec-delta-bound`, `arXiv:2309.16105v1`):** The compiled MSE expansion omits the nonnegative fourth-order term `∑_{i=1}^{t+1} d_i² E[Y_i²] E[Z_i²]` (`Papers.arxiv_2309_16105.counterexample_precision_fourth_order_term` at `N = 2, t = 1, Δ = 1, d = (1, 1)`, showing excess `1 / 72 > 0`). Retained in `Papers.arxiv_2309_16105.CodingScheme.quantizedLMSE_eq` and controlled in Section 7.3 achievability.
  4. **Cauchy–Schwarz denominator in Section 7.2 (`precision.tex:105`, `eq:precision-bound1`, `arXiv:2309.16105v1`):** The compiled display bounds `∑_{i=1}^{t+1} d_i²` below by `(d̄ + d_{t+1})² / t` (`Papers.arxiv_2309_16105.counterexample_precision_cauchy_schwarz_step` at `t = 1, d = (1, 1)`, where `4 > 2`). Repaired using Cauchy–Schwarz on the first `t` summands (`d̄² / t ≤ ∑_{i=1}^{t+1} d_i²`) in `Papers.arxiv_2309_16105.precision_lower_bound` and `Papers.arxiv_2309_16105.precision_lower_bound_tendsto`.
  5. **Growth of `d̄*` vs `d̄* + d_{t+1}*` in Section 7.2 (`precision.tex:135`, `arXiv:2309.16105v1`):** The compiled argument states `|d̄* + d_{t+1}*| ≥ c'' / α₁` as `α₁ → 0`, whereas `|d̄* + d_{t+1}*| ≤ 1` holds uniformly for all `α₁ > 0` and `q ≥ 0` (`Papers.arxiv_2309_16105.counterexample_precision_sum_d_bounded` at `x = 1`), while `|d̄*|` individually grows as `Ω(1 / α₁)`. Repaired via `d̄²` growth in `Papers.arxiv_2309_16105.precisionQuad_ge_gap_sub_sq`, `Papers.arxiv_2309_16105.dbar_sq_ge_of_precisionQuad_le`, and `Papers.arxiv_2309_16105.precision_lower_bound`.
  6. **Second-layer scaling exponent in Section 7.3 (`precision.tex:145, 166-167`, `arXiv:2309.16105v1`):** Setting `α₂ = α₁^(2/3)` gives `(α₂² / α₁)² = α₁^(2/3)`, which decays slower than `α₁ = Θ(δ)` (`Papers.arxiv_2309_16105.counterexample_precision_alpha2_scaling`). Choosing `α₂ = α₁^(4/5)` satisfies all limit conditions of `eq:limits` and yields `(α₂² / α₁)² = α₁^(6/5) = o(δ)`, proving `Papers.arxiv_2309_16105.precision_achievability` and `Papers.arxiv_2309_16105.precision_dp_achievability` for every `K > 3 / 2`.
- **Variational optimal single-node DP variance `optimalDPVar`:** Following `model.tex:187`, `optimalDPVar ε` is defined directly as the infimum of variances over zero-mean-shifted `L²` single-node `ε`-DP noise distributions. The strict-gap perturbation step required for Corollary 3.1.1 (`achievable.tex:183-188`) is proved directly from this variational definition by uniform convolution smoothing and exponential-tilted Laplace mixtures (`exists_singleNodeDP_lt_var`), without relying on the closed-form staircase characterization of Geng and Viswanath (`[Pramod2015]`, Theorem 7; Eq. `eq:optimalsigma` at `model.tex:189-191`).
- **Typographical notation notes:** `model.tex:187` prints `σ*(ε)` without a square on the left-hand side of the optimal-variance infimum while writing `(σ*(ε))²` elsewhere (`optimalDPVar` denotes `(σ*(ε))²` and `optimalDPStd` its square root); `matrix.tex:92` omits outer parentheses in the denominator of the prose LMSE display; and Table 1 (`precision.tex:16`) omits a closing parenthesis and exponent `2` in `(1 + (σ*(ε))²)²`.
- **Empirical figures and uncompiled draft text:** The numerical plots in `figs/DPcomp.png` (Fig. 2) and `figs/t234_simulation.pdf` (Fig. 4) and the uncompiled `\remove{...}` block in `precision.tex:169-214` are not mathematical theorems; the mathematical bounds underlying Fig. 2 (Appendix A Baselines 1 and 2) are formalized in `Papers/arxiv_2309_16105/Baselines.lean`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2309_16105` | Root umbrella importing all 11 modules |
| `Papers.arxiv_2309_16105.Defs` | `CodingScheme`, `IsTNodeDP`, `IsSingleNodeDP`, `optimalDPVar`/`Std`, `IsInputDist`, `lmse`, `mmseQuad`, `privSNR`, `accSNR` (and `ENNReal` variants) |
| `Papers.arxiv_2309_16105.SNR` | Lemma 3.1 (`lem_theSNRlemma`), Lemma 3.2 (`lmse_withDecoder_optimal_le_of_posDef`), `optimalDPVar` bounds, strict-gap perturbation (`exists_singleNodeDP_lt_var`) |
| `Papers.arxiv_2309_16105.DitherQuantizer` | 1D subtractive dithered lattice quantizer, Zamir Crypto Lemma (`cryptoLemma_indep_and_law`, `cryptoLemma_prod_family`), Shannon/differential entropy step bounds |
| `Papers.arxiv_2309_16105.LayeredScheme` | Vandermonde parity matrix `(C1)`–`(C2)`, scaling sequences `seqAlpha1`/`2`, `layeredScheme`, covariance positive definiteness |
| `Papers.arxiv_2309_16105.Achievability` | Privacy SNR upper bound, accuracy SNR lower bound, Theorem 3.1 (`thm_main_achievability`) |
| `Papers.arxiv_2309_16105.AchievabilityDP` | `t`-node `ε`-DP analysis, Corollary 3.1.1 (`cor_achievability`), Remark 1 real-valued BGW (`bgwScheme`, `remark1_real_bgw`) |
| `Papers.arxiv_2309_16105.Converse` | Lemma 5.1 (`lem_nullvector_SNR_*`), Theorem 5.1 (`thm_converse`), Theorem 3.2 (`thm_main_converse`), Corollary 3.2.1 (`cor_converse`), Remark 2 (`N = t`) |
| `Papers.arxiv_2309_16105.Matrix` | `MatrixCodingScheme`, `matrixExtension`, `IsMatrixTNodeDP`, `IsMatrixInputPair`, Theorem 6.1(i) (`thm_matrix_dp_iff`), repaired Theorem 6.1(ii) (`thm_matrix_lmse_le`, `thm_matrix_lmse_eq_of_var_eq`) |
| `Papers.arxiv_2309_16105.Precision` | `QuantSpace`, `quantizedLMSE_eq`, `precisionQuad`, Section 7.2 `≥ 3/2` precision lower bound (`precision_lower_bound`, `precision_lower_bound_tendsto`) |
| `Papers.arxiv_2309_16105.PrecisionBGW` | `HasQuantizedBitBudget`, Section 7.3 `K > 3/2` achievability (`precision_achievability`, `precision_dp_achievability`), Appendix C BGW `1/2` precision bounds (`bgw_precision_achievability`, `bgw_precision_lower_bound`) |
| `Papers.arxiv_2309_16105.Baselines` | Appendix A Baselines 1 & 2, 6 compiling counterexamples for compiled-source formula adjustments, 3 joint non-vacuity witnesses |

## Correspondence with Source Paper

| Source Item | Location | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| System model & `t`-node `ε`-DP | `model.tex:9-42` (`def:edp`) | `CodingScheme`, `IsTNodeDP` | Faithful |
| Assumption 3.1 & `LMSE` | `model.tex:52-68` (`assumption1`, `eq:lmsedef`) | `IsInputDist`, `CodingScheme.lmse`, `CodingScheme.lmseENNReal` | Faithful |
| Lemma 3.1 & Appendix B | `model.tex:101-122`, `appendix1.tex:37-90` (`lem:theSNRlemma`) | `lem_theSNRlemma`, `mmseQuad_eq_of_posDef`, `one_add_snrENNReal_inv` | Faithful |
| Privacy & accuracy SNRs | `model.tex:127-154` (`def:SNRp`, `def:SNRa`) | `CodingScheme.privSNR`, `CodingScheme.accSNR` (+ `ENNReal`) | Faithful |
| Lemma 3.2 | `model.tex:160-165` (`lem:LMSE_SNR`) | `CodingScheme.lmse_withDecoder_optimal_le_of_posDef` | Faithful |
| Theorem 3.1 | `model.tex:179-183`, `achievable.tex:1-171` (`thm:main_achievability`) | `thm_main_achievability`, `thm_main_achievability_le` | Faithful |
| Variational `(σ*(ε))²` & strict-gap step | `model.tex:187`, `achievable.tex:183-188` | `optimalDPVar`, `optimalDPVar_ge`, `optimalDPVar_le_laplace`, `exists_singleNodeDP_lt_var` | Faithful (variational) |
| Corollary 3.1.1 | `model.tex:194-198`, `achievable.tex:176-211` (`cor:achievability`) | `cor_achievability` | Faithful (`t < N` from `model.tex:169`) |
| Remark 1 (real-valued BGW, `N ≥ 2t + 1`) | `model.tex:204-214` (`eq:remark5`) | `bgwScheme`, `bgwScheme_lmse_eq_zero`, `remark1_real_bgw` | Faithful |
| Remark 2 (`N = t` benchmark) | `model.tex:215-225` | `CodingScheme.remark2_accSNRENNReal_le`, `remark2_dp_lmse_ge` | Faithful |
| Theorem 3.2 | `model.tex:232-236` (`thm:main_converse`) | `CodingScheme.thm_main_converse`, `CodingScheme.thm_main_converse_ennreal` | Faithful (`t ≤ N` from `def:SNRp`) |
| Corollary 3.2.1 | `model.tex:240-244`, `converse.tex:116-125` (`cor:converse`) | `CodingScheme.cor_converse`, `CodingScheme.cor_converse_of_eq_sq` | Faithful (`t ≤ N` from `def:SNRp`) |
| Lemma 5.1 | `converse.tex:32-80` (`lem:nullvector_SNR`) | `CodingScheme.lem_nullvector_SNR_A`, `CodingScheme.lem_nullvector_SNR_B` | Generalizes (all PSD covs) |
| Theorem 5.1 | `converse.tex:20-26, 83-113` (`thm:converse`) | `CodingScheme.thm_converse`, `thm_converse_of_posDef` | Generalizes (all `N, T`) |
| Matrix model, `t`-node DP & Assumption 6.1 | `matrix.tex:13-65` (`def:edp_matrix`, `assumption2`) | `MatrixCodingScheme`, `IsMatrixTNodeDP`, `IsMatrixInputPair`, `MatrixCodingScheme.matrixLMSE` | Faithful |
| Theorem 6.1(i) | `matrix.tex:79-83` (`thm:matrix`) | `thm_matrix_dp_iff` | Faithful |
| Theorem 6.1(ii) & matrix SNR invariance | `matrix.tex:84-89, 187` (`thm:matrix`) | `thm_matrix_lmse_le`, `thm_matrix_lmse_eq_of_var_eq`, `matrix_snr_eq_scalar_snr`, `counterexample_thm_matrix_missing_factor_L` | Repaired (`L` factor & variance `η`) |
| Subtractive dithered quantizer & Crypto Lemma | `precision.tex:40-49` | `subtractiveQuantize`, `cryptoLemma_indep_and_law`, `cryptoLemma_prod_family`, `counterexample_precision_non_subtractive_quantizer` | Repaired (subtractive) |
| Entropy bit-rate step lower bound | `precision.tex:47` | `quantizer_step_lower_bound`, `quantizer_step_lower_bound_add`, `quantizer_step_lower_bound_of_shareA` | Faithful |
| Exact quantized MSE decomposition | `precision.tex:70-83` (`eq:prec-delta-bound`) | `CodingScheme.quantizedLMSE_eq`, `counterexample_precision_fourth_order_term` | Repaired (4th-order term retained) |
| Section 7.2 `≥ 3/2` precision lower bound | `precision.tex:56-57, 86-139` | `precision_lower_bound`, `precision_lower_bound_tendsto`, `counterexample_precision_cauchy_schwarz_step`, `counterexample_precision_sum_d_bounded` | Repaired (`d̄² / t` & `dbar` growth) |
| Section 7.3 `K > 3/2` precision achievability & Table 1 Row 2 (`ε`-DP) | `precision.tex:16, 19, 58-62, 144-168` | `precision_achievability`, `precision_dp_achievability`, `counterexample_precision_alpha2_scaling` | Repaired (`α₂ = α₁^(4/5)`) |
| Table 1 & Appendix C real-valued BGW precision | `precision.tex:15-24`, `appendix1.tex:94-123` (`app:BGWprecision`) | `bgw_precision_achievability`, `bgw_precision_lower_bound`, `bgw_precision_lower_bound_tendsto` | Faithful |
| Appendix A Baseline 1 (complex Shamir) | `appendix1.tex:5-18`, `main.tex:204-210` | `baseline1_det_snr_01`, `baseline1_det_snr_02`, `baseline1_optimal_combining_01`, `baseline1_dp_variance_bound` | Faithful |
| Appendix A Baseline 2 (i.i.d. additive) | `appendix1.tex:21-33`, `main.tex:213-215` | `iidAdditiveScheme_inf_lmse`, `iidAdditiveScheme_inf_lmse_three_unit`, `iidAdditiveScheme_isTNodeDP`, `iidAdditiveScheme_optimal_noise_at_fixed_var` | Faithful |
| Non-vacuity checks | — | `nonvacuity_achievability_and_converse`, `nonvacuity_bgw_remark1`, `nonvacuity_bgw_precision` | Verified |

## Verification

Run the following commands from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2309_16105
```
