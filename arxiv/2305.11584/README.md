# Dynamic Regularized Sharpness Aware Minimization in Federated Learning (`arXiv:2305.11584v2`)

Lean 4 formalization of the mathematical definitions, lemmas, theorems, and proofs in:

> **Dynamic Regularized Sharpness Aware Minimization in Federated Learning: Approaching Global Consistency and Smooth Landscape**
> Yan Sun, Li Shen, Shixiang Chen, Liang Ding, Dacheng Tao
> `arXiv:2305.11584v2` (`cs.LG`, `cs.DC`, `math.OC`; PMLR 202:32991–33013, 2023)

## Formalization Scope

- **Namespace**: All paper-specific declarations live inside `namespace Papers.«arxiv-2305.11584»` and are re-exported by [`Papers/arxiv-2305.11584.lean`](Papers/arxiv_2305_11584/).
- **Scope**: Formalizes all mathematical definitions, algorithmic update rules, standing assumptions, intermediate lemmas, main convergence and generalization theorems, asymptotic consistency remarks, non-vacuity witnesses, and formalization notes repairs from Sections 3–4 and Appendix C of `arXiv:2305.11584v2`. Empirical benchmarks, dataset splits, and training curves in Section 5 and Appendices A–B are not formal mathematical claims and are outside scope.

## Module Map

### Paper Modules (`Papers/arxiv-2305.11584/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2305_11584/Defs.lean) | Section 3 (FL, SAM, FedSAM, global SAM, augmented Lagrangians, Algorithm 1), Section 4.1 (Assumptions 1–2) | `fedObjective`, `samObjective`, `ballRayMax`, `fedSAMObjective`, `globalSAMObjective`, `globalSAMObjective_eq_consensus_sSup`, `globalSAMObjective_le_fedSAMObjective`, `exists_two_client_globalSAM_lt_fedSAM`, `localPerturbAugLagrangian_le_at_ballRayMax`, `globalPerturbObj_le_at_ballRayMax`, `globalParamAugLagrangian_ge_at_serverUpdate`, `fedSMOOServerDualUpdate_eq_avg`, `AllClientsLSmooth`, `IsUnbiasedBoundedVarEstimator` |
| [`ConvergenceLemmas.lean`](Papers/arxiv_2305_11584/ConvergenceLemmas.lean) | Appendix C.1 (Preliminary Lemmas C.1–C.3; Lemmas C.4–C.6 and global step bound) | `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_add_sq_le_young`, `inner_eq_half_norm_sq_sub`, `not_prelim_lemma3_literal`, `subsetCard_sum_avg_eq`, `lemma_l1_expectation`, `bound_of_overline_w`, `lemma_l2`, `lemma_l3_general`, `lemma_l3_repaired`, `lemma_l3_full_participation`, `not_lemma_l3_partial_literal` |
| [`Convergence.lean`](Papers/arxiv_2305_11584/Convergence.lean) | Appendix C.1 (smoothness descent and Lyapunov telescoping), Section 4.1 (Theorem 4.1, Remark 4.3) | `smoothness_descent_step`, `smoothness_descent_step_integral`, `FedSMOORoundTrajectory`, `lyapunov_telescope`, `theorem1_repaired`, `theorem1_repaired_rate`, `theorem1_full_participation`, `not_theorem1_literal_negative_kappa_r`, `not_theorem1_remainder_linear_in_kappa_r`, `remark_local_global_consistency_identity`, `remark_asymptotic_consistency`, `exists_fedSMOO_trajectory_witness` |
| [`Generalization.lean`](Papers/arxiv_2305_11584/Generalization.lean) | Section 4.2 (margin risk and Theorem 4.4), Appendix C.2 (Lemmas C.7–C.8 and KL bound) | `globalMarginRisk`, `globalMisclassRisk`, `empiricalMarginRisk`, `fedPredictor`, `fedSAMSplitMarginRisk`, `pacBayes_margin_derandomization_fed`, `pacBayes_margin_derandomization_fed_family`, `nn_spectral_perturbation_bound`, `four_layer_spectral_perturbation_sharpness`, `layerGaussian_spectralNorm_union_bound`, `layerGaussian_output_perturbation_half_prob`, `toReal_klDiv_layerGaussianPosterior`, `not_unbalanced_complexity_step`, `theorem_generalization_bound_balanced`, `theorem_generalization_bound_rebalanced`, `exists_generalization_bound_nontrivial_witness` |

### Reusable Mathematical Library Modules (`PaperLib/`)

- `PaperLib/Probability/RandomMatrix/GaussianMatrixTail.lean`: Tropp's matrix Gaussian series Laplace transform bound and rectangular / i.i.d. Gaussian operator-norm tail bounds.
- `PaperLib/Probability/PacBayes/MarginDerandomization.lean`: KL conditioning on positive-probability events, independent heterogeneous-sample Hoeffding–McAllester PAC-Bayes inequalities, and McAllester–Neyshabur–Bhojanapalli–Srebro multi-class margin derandomization.
- `PaperLib/NumericalAnalysis/NeuralNetwork/SpectralPerturbation.lean`: zero-bias feedforward `ANNChain` realization, spectral-norm forward and perturbation bounds, positive `1`-homogeneity layer balancing, and four-layer sharpness counterexample.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of:

> Yan Sun, Li Shen, Shixiang Chen, Liang Ding, Dacheng Tao,
> *Dynamic Regularized Sharpness Aware Minimization in Federated Learning: Approaching Global Consistency and Smooth Landscape*,
> `arXiv:2305.11584v2` (PMLR 202:32991–33013, 2023).

Each discrepancy below is accompanied by a compiling formal counterexample under all standing paper assumptions and a sharp amended theorem in `namespace Papers.«arxiv-2305.11584»`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing `(1 / 2) ‖y‖²` Term in Appendix C.1 Preliminary Lemma 3

- **Location**: `text/appendix.tex`, lines 292 and 302 (Appendix C.1, third preliminary lemma).
- **Compiled statement**: For `x, y ∈ ℝ^d`, the lemma asserts
  `⟨x, y⟩ ≤ (1 / 2) ‖x‖² - (1 / 2) ‖x - y‖²`,
  dropping the positive term `(1 / 2) ‖y‖²` from the exact polarization identity
  `⟨x, y⟩ = (1 / 2) ‖x‖² + (1 / 2) ‖y‖² - (1 / 2) ‖x - y‖²`.
- **Counterexample (`Papers.«arxiv-2305.11584».not_prelim_lemma3_literal`)**: In `ConvergenceLemmas.lean`, taking `x = 0` and `y = 1` in `ℝ` gives `⟨x, y⟩ = 0`, whereas `(1 / 2) ‖x‖² - (1 / 2) ‖x - y‖² = -1 / 2 < 0`.
- **Repair (`Papers.«arxiv-2305.11584».inner_eq_half_norm_sq_sub`, `neg_inner_eq_half_norm_sq_sub`)**: Retains both squared norms in the exact polarization identity `⟪x, y⟫ = (1 / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2)`, which is used in the downstream smoothness descent proof (`smoothness_descent_step`).

---

### 2. Partial-Participation Client-Drift Coefficient in Appendix C.1, Lemma C.6

- **Location**: `text/appendix.tex`, lines 391 and 401–405 (Appendix C.1, Lemma C.6).
- **Compiled statement**: In `arXiv:2305.11584v2`, for active client subset size `1 ≤ n ≤ m` and `c = n / (2m - n)`, Lemma C.6 states
  `δ^t ≤ ((2m - 2n) / n) δ^{t-1} + ((6m - 2n) / (2m - n)) υ^t`
  (obtained from `((m - n) / m) (1 + 1 / c) = (2m - 2n) / n`, which is mathematically valid via `lemma_l3_general`). However, for `3n ≤ 2m` (including 5%–10% partial participation), the contraction factor `(2m - 2n) / n ≥ 1` is non-contractive, preventing the Lyapunov telescoping argument in Theorem 4.1. In the earlier `v1` preprint, line 391 instead stated `((2m - 2n) / (2m - n)) δ^{t-1} + ((6m - 2n) / (2m - n)) υ^t` (from swapping `(1 + 1 / c)` and `(1 + c)` on the inactive fraction).
- **Counterexample (`Papers.«arxiv-2305.11584».not_lemma_l3_partial_literal`)**: In `ConvergenceLemmas.lean`, for `m = 10`, `n = 1` on `ℝ` with `w̄^t = 0`, `w_i^{t-1} = 1`, and `w̃_i^t = -1 / 5` for all `i ∈ Fin 10`, we have `δ^{t-1} = 1`, `υ^t = 1 / 25`, and exact uniform-subset average drift `δ^t = 162 / 125 = 1.296`, whereas the `v1` right-hand side evaluates to `(18 / 19) · 1 + (58 / 19) · (1 / 25) = 508 / 475 ≈ 1.0695 < 162 / 125`.
- **Repair (`Papers.«arxiv-2305.11584».lemma_l3_general`, `lemma_l3_repaired`, `lemma_l3_full_participation`)**: In `ConvergenceLemmas.lean`, `lemma_l3_general` proves the recursion for arbitrary `c > 0` (covering `v2`'s `c = n / (2m - n)`). Choosing `c = (2m - n) / n` (i.e., `1 + c⁻¹ = 2m / (2m - n)` and `1 + c = 2m / n`) in `lemma_l3_repaired` yields the strictly contractive recursion
  `δ^t ≤ ((2m - 2n) / (2m - n)) δ^{t-1} + (2n / (2m - n) + 2m / n) υ^t`
  for all `0 < n ≤ m`, which reduces to `δ^t ≤ 4 υ^t` at full participation `n = m`.

---

### 3. Perturbation Scaling, Sign of `κ_r`, and Lyapunov Constants in Theorem 4.1

- **Location**: `text/theoretical_analysis.tex`, lines 19–26 (Theorem 4.1), and `text/appendix.tex`, lines 449, 459–460, 465, and 469 (Appendix C.1).
- **Compiled statement**: Theorem 4.1 allows `κ_r ∈ ℝ` with `r ≤ 4 κ_r / √(n T)` and states
  `(1 / T) ∑_{t=1}^T 𝔼‖∇f(w̄^t)‖² ≤ (ζ β T)⁻¹ [κ_f + (1 / n) 3 β L κ_r + (m / n) 72 β² L² δ^0]`.
  In the appendix derivation:
  1. `κ_r ∈ ℝ` lacks the nonnegativity hypothesis `0 ≤ κ_r` (and `0 ≤ r`).
  2. Line 460 writes `q = 36 n β² L² p / (3n - 2m)` (which includes `p` in `v2` and solves `q = 36 p β² L² + ((2m - 2n) / n) q`), but requires `3n > 2m` for `q > 0` and fails/turns negative when `3n ≤ 2m`.
  3. Line 449 writes `(1 + 30 p β) β² L² r²` instead of `(1 + 30 p β) β L² r²` (since the one-round smoothness descent inequality has `β L² r²`, not `β² L² r²`), line 469 omits dividing that term by `ζ`, and line 23 substitutes `r = 4 κ_r / √(n T)` linearly in `κ_r` (`(1 / n) 3 β L κ_r`) rather than quadratically in `r² ≤ 16 κ_r² / (n T)`.
- **Counterexamples (`Papers.«arxiv-2305.11584».not_theorem1_literal_negative_kappa_r`, `not_theorem1_remainder_linear_in_kappa_r`)**: In `Convergence.lean`:
  1. For `T = 1, m = 1, n = 1, L = 1, β = 1 / 30, ζ = 1 / 4`, `f_0(w) = (1 / 2) w²` (`f⋆ = 0`) initialized at `w̄^0 = 0`, and `κ_r = -1`, the left-hand side is `‖∇f(w̄^0)‖² = 0` while the literal right-hand side is `-12 < 0`.
  2. For `T = 1, m = 1, n = 1, L = 1, β = 1 / 30, κ_r = 1`, and `r = 4 κ_r / √(n T) = 4`, the true `r²` remainder `((1 + 30 p β) L² / ζ) r²` strictly exceeds the literal linear-in-`κ_r` remainder `(ζ β T)⁻¹ ((1 / n) 3 β L κ_r)`.
- **Repair (`Papers.«arxiv-2305.11584».theorem1_repaired`, `theorem1_repaired_rate`, `theorem1_full_participation`)**: In `Convergence.lean`, `FedSMOORoundTrajectory` formalizes deterministic exact-argmin virtual iterates (`hopt`, without stochastic gradient variance `σ_l` from Assumption 2) and tightens the step-size bound from `β ≤ √n / (6 √(6m) L)` to `0 < β ≤ n / (30 m L)`. With `c_{m,n} = 84 + 72 m (2m - n) / n²`, `p = L (1 + 2 β L) / (2 (1 - c_{m,n} β² L²)) > 0`, `q = 36 (2m - n) β² L² p / n > 0`, and `ζ = 1 / 2 - 12 p β > 0`, the time-averaged squared gradient norm obeys
  `(1 / T) ∑_{t=0}^{T-1} 𝔼‖∇f(w̄^t)‖² ≤ (ζ β T)⁻¹ ((𝔼[f(w̄^0)] - f⋆) + q δ^0) + ((1 + 30 p β) L² / ζ) r²`
  for all `0 < n ≤ m` (removing the `3n > 2m` restriction via `lemma_l3_repaired`), and substituting `0 ≤ r ≤ 4 κ_r / √(n T)` yields the `O(1 / T)` rate with quadratic `κ_r² / n` perturbation term.

---

### 4. Unbalanced Layer Spectral-Norm Inequality in Theorem 4.4 / Appendix C.2

- **Location**: `text/appendix.tex`, line 523 (Appendix C.2, KL divergence bound for Theorem 4.4).
- **Compiled statement**: Without assuming that the layer weight matrices `w_1, …, w_L` have equal spectral norms (via `1`-homogeneous layer balancing), line 523 bounds
  `∑_{l=1}^L ‖w_l‖_F² / (∏_{k=1}^L ‖w_k‖₂^{2 / L}) ≤ ∑_{l=1}^L ‖w_l‖_F² / ‖w_l‖₂²`.
  Because `∏_{k=1}^L ‖w_k‖₂^{1 / L}` is the geometric mean of the layer spectral norms, individual layers can have `‖w_l‖₂` smaller than the geometric mean, reversing the inequality.
- **Counterexample (`Papers.«arxiv-2305.11584».not_unbalanced_complexity_step`)**: In `Generalization.lean`, for the 2-layer diagonal ReLU network `w_0 = diag(10, 0)`, `w_1 = diag(1 / 10, 0)` on `ℝ²`, we have `‖w_0‖₂ = 10`, `‖w_1‖₂ = 1 / 10`, `∏_k ‖w_k‖₂ = 1`, `‖w_0‖_F² = 100`, and `‖w_1‖_F² = 1 / 100`, so the left-hand side equals `100.01 = 10001 / 100` whereas the right-hand side equals `2`.
- **Repair (`Papers.«arxiv-2305.11584».theorem_generalization_bound_balanced`, `theorem_generalization_bound_rebalanced`)**: In `Generalization.lean` and `PaperLib/NumericalAnalysis/NeuralNetwork/SpectralPerturbation.lean`, applying `1`-homogeneous layer balancing (`NeuralNetwork.balancedWeights`) preserves both the network predictor and the spectral-Frobenius complexity `𝒱_L = (∏_l ‖w_l‖₂²) ∑_l (‖w_l‖_F² / ‖w_l‖₂²)` while making all layer spectral norms equal to `(∏_k ‖w_k‖₂)^{1 / L}`, restoring exact equality in line 523 and establishing Theorem 4.4 both for balanced networks and for arbitrary nonzero-layer positively `1`-homogeneous networks.

---

### 5. Layer-Wise Perturbation Hypothesis in Appendix C.2, Lemma C.8

- **Location**: `text/appendix.tex`, lines 495–501 (Appendix C.2, Lemma C.8).
- **Compiled statement**: Lemma C.8 asserts that for a uniform-width `L`-layer network with `1`-Lipschitz zero-bias activations, if `‖s_l‖₂ ≤ ‖w_l‖₂` for each layer `l`, then
  `‖f(w + s, ε) - f(w, ε)‖ ≤ e L_n (∏_{l=1}^L ‖w_l‖₂) ∑_{l=1}^L ‖s_l‖₂ / ‖w_l‖₂`.
- **Counterexample (`Papers.«arxiv-2305.11584».four_layer_spectral_perturbation_sharpness`)**: In `Generalization.lean` (wrapping `NeuralNetwork.not_spectral_perturbation_of_le_one_four_layers`), requiring only `∀ l, ‖S l‖₂ ≤ ‖W l‖₂` rather than `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1` falsifies the bound in 4 layers (`4 e < 15`).
- **Repair (`Papers.«arxiv-2305.11584».nn_spectral_perturbation_bound`)**: In `Generalization.lean`, replacing the per-layer condition with the standard Neyshabur et al. (2018, Lemma 2) total relative perturbation hypothesis `∑ l, ‖S l‖₂ / ‖W l‖₂ ≤ 1` (together with `a 0 = 0` and `0 < ‖W l‖₂`) yields the valid perturbation bound used in Theorem 4.4.

## Source & Attribution

- **Title**: *Dynamic Regularized Sharpness Aware Minimization in Federated Learning: Approaching Global Consistency and Smooth Landscape*
- **Author(s)**: Yan Sun, Li Shen, Shixiang Chen, Liang Ding, Dacheng Tao
- **Copyright**: Copyright © 2023 Yan Sun, Li Shen, Shixiang Chen, Liang Ding, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.11584 (`arXiv:2305.11584v2`); PMLR 202:32991-33013, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
