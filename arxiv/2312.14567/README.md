# Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient Noise

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rui Pan, Yuxing Liu, Xiaoyu Wang, and Tong Zhang**, *"Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient Noise"*, `arXiv:2312.14567v2` (2023).

## Source & Attribution

- **Title**: *Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient Noise*
- **Author(s)**: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong Zhang
- **Copyright**: Copyright © 2023 Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.14567 (`arXiv:2312.14567v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, remark, lemma, theorem, and corollary in the compiled preprint (`main.tex` and `new_proof.tex` in `arXiv:2312.14567v2`) is formalized inside `namespace Papers.arxiv_2312_14567`.

Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib.Optimization.FirstOrder.HeavyBall` (`Optimization.heavyBallCompanion`, `Optimization.quadObj`, `Optimization.heavyBallIter`, `Optimization.companionSpectralBound`, `Matrix.PosDef`, `Matrix.PosSemidef`, `ProbabilityTheory.IndepFun`, `MeasureTheory.MemLp`, `Matrix.Norms.Frobenius`, and `Matrix.Norms.L2Operator`) are used directly and bridged to both additive-noise and sample-oracle stochastic minibatch trajectories (`sampleSgdIter`, `sampleShbIter`, `sampleGradNoise`).

Implicit convention clarifications and minor boundary-hypothesis omissions in Remark 1 (`main.tex:414–426`), Lemmas 6–11 (`new_proof.tex:71–584`), Theorem 1 (`1 ≤ M`), and `new_proof.tex:594` (`2^{14} T^6 κ` vs `2^{14} T^8`) are documented with concrete counterexample theorems and sharp repairs in [Formalization Notes](#formalization-notes).

Section 4 of `main.tex` (`Experiments`, including Figure 1 comparing SGD and SHB on synthetic ridge regression and CIFAR-10 classification with ResNet18, DenseNet121, and MobileNetV2, and the hyperparameter tables) reports empirical training curves rather than mathematical claims and is outside the theorem scope.

## Module Map

| Module | Source Anchors (`arXiv:2312.14567v2`) | Principal Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section 3.1 (Eqs. (3.1)–(3.8)), Section 3.2 (Eq. (3.10)), Section 3.3 (Eqs. (3.11)–(3.12), Algorithm 1), Appendix C.1 Lemma 1 | `sampleQuadObj`, `sampleQuadGrad`, `quadObj`, `quadOptimum`, `quadObj_eq_optimization_quadObj`, `quadObj_sub_opt_eq_half_hessianNormSq`, `sortedEigenvalues`, `sortedEigenmatrix`, `minEigenvalue`, `maxEigenvalue`, `condNum`, `IsPairwiseIndepNoise`, `IsUnbiasedNoise`, `noiseCov`, `IsAnisotropicNoise`, `sgdIter`, `shbIter`, `sampleSgdIter`, `sampleShbState`, `sampleShbIter`, `sampleGradNoise`, `sampleSgdIter_eq_sgdIter_sampleGradNoise`, `sampleShbIter_eq_shbIter_sampleGradNoise`, `shbIter_const_zeroNoise_eq_heavyBallIter`, `multistageLr`, `stepDecayLr`, `pairSlice`, `shbTransitionMatrix`, `shbTransitionProd` |
| `SpectralRadius.lean` | Appendix C.2 Lemma 6, Appendix C.3 Lemmas 9–10 | `momentumDiscriminant`, `momentumSpectralRadius`, `isGreatest_norm_spectrum_momentumMatrix`, `ennreal_momentumSpectralRadius_eq_spectralRadius`, `momentumSpectralRadius_eq_companionSpectralBound`, `momentumSpectralRadius_antitone`, `momentumSpectralRadius_le_one_sub`, `momentumSpectralRadius_le_one_sub_quarter`, `frobenius_norm_fin2_sq`, `l2_opNorm_le_frobenius_fin2`, `frobenius_norm_momentumMatrix_pow_le_min`, `frobenius_norm_heavyBallCompanion_pow_le_min`, `lem1_fails_without_*`, `lem_rho_monotonic_*`, `lem_rho_eta_beta_fails_*` |
| `MatrixProducts.lean` | Appendix C.2 Lemmas 7–8, Appendix C.4 Lemma 11 | `topLeftPerturb`, `frobenius_norm_perturbProdLeft_mono`, `frobenius_norm_prod_add_topLeftPerturb_le_pow`, `momentumProd`, `momentumProdLeft`, `frobenius_norm_momentumProd_le_pow`, `frobenius_norm_momentumProdLeft_le_pow`, `l2_opNorm_momentumProd_le_min`, `l2_opNorm_momentumProdLeft_le_min`, `frobenius_norm_momentumMatrix_pow_stage_le_one`, `l2_opNorm_momentumMatrix_pow_stage_le_one`, `l2_opNorm_momentumMatrix_pow_le_eight_mul`, `lem2_fails_without_one_add_beta_sub_eta_lam_nonneg`, `lem_matrix_main_fails_without_nonincreasing_lr`, `lem_stage_less_1_fails_without_eta_lam_le_one` |
| `LoewnerQuadratics.lean` | Section 3.1 Remark 1, Section 3.2 & Appendix B Theorem 1, Appendix D Lemmas 12–18 | `integral_matrix_mul_of_indepEntries`, `posSemidef_block2x2_sub_of_topLeft`, `posSemidef_transpose_mul_sub`, `trace_le_of_posSemidef_sub`, `quad_roots_norm_sq_add`, `sqrt_one_sub_le_one_sub_half`, `one_sub_inv_rpow_le_exp_neg_one`, `integral_lsSampleLoss_eq_quadObj_add_const`, `quadOptimum_ls_eq_of_orthog`, `lsGradNoise_unbiased`, `lsGradNoise_cov_bound`, `remark1_lsGradNoise_anisotropic`, `remark1_unbiased_fails_without_residual_orthog`, `quadObj_sgdHardHessian_lower_bound`, `sampleSgdIter_sgdHardHessian_lower_bound`, `exists_quadObj_sgd_lower_bound`, `exists_sgd_suboptimal_objective`, `exists_sampleSgd_suboptimal_objective` |
| `BiasVariance.lean` | Appendix C.1 Lemmas 2–5 | `shbTransitionMatrix_eq_decomp`, `shbTransitionProd_eq_decomp`, `shb_bias_var_decomp`, `bound_var_with_momentumProd_norm`, `bound_bias_with_momentumProd_norm`, `minibatchNoise_anisotropic`, `shb_excess_risk_le_bias_add_var`, `shb_excess_risk_le_bias_add_var_const` |
| `StagewiseBounds.lean` | Section 3.3 (Eqs. (3.13)–(3.16)), Appendix C.4 (Eq. (C.27) and stagewise requirements/product bounds) | `stepDecayAuxH`, `stepDecay_main_T_ineq`, `one_le_stepDecayAuxH`, `stepDecay_stageLength_ge_sqrt_mul_log`, `stepDecay_final_stageLr_mul_L_le_div_auxH`, `stepDecay_final_stageLr_mul_L_le`, `stepDecayAuxH_eq_div_stageLength`, `stepDecay_stageLength_ge_two_mul_C_sqrt_log`, `stepDecay_stageLength_ge_half_sqrt_log`, `exists_stepDecay_scheduler`, `stepDecay_final_discriminant_pos`, `stepDecay_final_inv_sqrt_discriminant_sq_le` |
| `StagewiseModes.lean` | Appendix C.4 bias analysis & four-regime variance analysis (Cases 1.1, 1.2, 2.1, 2.2) | `l2_opNorm_sq_momentumProd_zero_T_le`, `stepDecay_bias_exp_le`, `stepDecay_var_mode_bound`, `stepDecay_var_sum_bound` |
| `MainConvergence.lean` | Section 3.3 Theorem 2 & Corollary 3 | `exists_stepDecay_scheduler_for_hessian`, `shb_stepDecay_main_convergence`, `shb_stepDecay_theorem_main`, `shb_stepDecay_main_convergence_const`, `shb_stepDecay_main_convergence_euclidean`, `shb_stepDecay_main_convergence_sample`, `stepDecay_bias_exponent_le_neg`, `shb_simplified_main_bound`, `exists_shb_accelerated_schedule`, `shb_main_theorem_joint_witness`, `shb_main_theorem_joint_witness_sample` |

## Formalization Notes

- **Authors**: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong Zhang
- **Source**: `arXiv:2312.14567v2` (https://arxiv.org/abs/2312.14567)

The items below record implicit conventions, minor boundary-hypothesis omissions, and notation slips in the compiled TeX source (`main.tex` and `new_proof.tex` of `arXiv:2312.14567v2`). All discrepancies are repairable without weakening any main theorem: for each item, the formalization proves a concrete standard-Lean-axioms counterexample demonstrating necessity of the condition in standalone form, together with a sharp repair from which all downstream results follow.

### Boundary-Hypothesis Clarifications and Counterexamples

1. **Remark 1 (`main.tex:414–426`, `arXiv:2312.14567v2`) — Implicit residual-feature orthogonality `𝔼[ε x] = 0` from `w_* = H⁻¹ b`**:
   - *Source context*: Translates strongly convex least squares `f(w) = (1 / 2) 𝔼[(y - ⟨x, w⟩)^2]` with `y = w_*^⊤ x + ε`, `𝔼[ε^2 x x^⊤] ⪯ σ̃^2 H`, `𝔼[‖x‖^2 x x^⊤] ⪯ R^2 H`, and `w ∈ Λ` (`‖w - w_*‖₂ ≤ D`) into the unbiased anisotropic gradient-noise setting. In Section 3.1 Eq. (3.2), `w_*` is already defined as the optimum `H⁻¹ b`, which automatically implies `𝔼[ε x] = 0` via first-order optimality (`∇f(w_*) = H w_* - b = 0`, where `b = 𝔼[y x] = H w_* + 𝔼[ε x]`).
   - *Standalone counterexample without `w_* = H⁻¹ b`*: `Papers.arxiv_2312_14567.remark1_unbiased_fails_without_residual_orthog` (`Papers/arxiv_2312_14567/LoewnerQuadratics.lean`) illustrates that if `w_*` is detached from `H⁻¹ b` (i.e., without assuming `𝔼[ε x] = 0`), a `d = 1` least-squares model (`H = 1 ≻ 0`, `σ̃ = R = D = 1`) satisfies the remaining conditions of Remark 1 while `quadOptimum H b ≠ w_*` and the stochastic gradient noise is not mean-zero.
   - *Formalized statement*: `Papers.arxiv_2312_14567.quadOptimum_ls_eq_of_orthog` and `Papers.arxiv_2312_14567.remark1_lsGradNoise_anisotropic` (`Papers/arxiv_2312_14567/LoewnerQuadratics.lean`) make `∀ i, (∫ ω, eps ω * x ω i ∂μP) = 0` explicit, establishing `quadOptimum H b = w_*`, `IsPairwiseIndepNoise`, `IsUnbiasedNoise`, and `IsAnisotropicNoise` with scale `√(2 R^2 D^2 + 2 σ̃^2)`.

2. **Lemma 6 (`new_proof.tex:71–77`, `arXiv:2312.14567v2`) — Omitted upper bound `β ≤ 1`, stepsize range `0 ≤ η_t λ_j ≤ 1`, and nonzero discriminant**:
   - *Source statement*: Assuming only `β ≥ 1 / 4` and `k ≥ 1`, claims `‖T_{t,j}^k‖_F ≤ min(8 k, 8 / √|(1 + β - η_t λ_j)^2 - 4 β|) ρ(T_{t,j})^k`.
   - *Counterexamples*: In `Papers/arxiv_2312_14567/SpectralRadius.lean`:
     - `Papers.arxiv_2312_14567.lem1_fails_without_beta_le_one` (`η = 0`, `β = 10`, `λ_j = 1`, `k = 1`, where `80 / 9 < √222`);
     - `Papers.arxiv_2312_14567.lem1_fails_without_eta_lam_le_one` (`η = 121 / 10`, `β = 1`, `λ_j = 1`, `k = 1`, where `800 / 99 < √(10401 / 100)`);
     - `Papers.arxiv_2312_14567.lem1_fails_without_eta_lam_nonneg` (`η = -81 / 10`, `β = 1`, `λ_j = 1`, `k = 1`, where `800 / 99 < √(10401 / 100)`).
   - *Repair*: `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_le_linear`, `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_le_inv_sqrt`, `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_le_min`, and `Papers.arxiv_2312_14567.frobenius_norm_heavyBallCompanion_pow_le_min` (`Papers/arxiv_2312_14567/SpectralRadius.lean`) restore `β ≤ 1`, `0 ≤ η_t λ_j ≤ 1`, and `(1 + β - η_t λ_j)^2 - 4 β ≠ 0` for the inverse-square-root branch.

3. **Lemma 7 (`new_proof.tex:301–320`, `arXiv:2312.14567v2`) — Omitted nonnegativity conditions `0 ≤ β` and `0 ≤ 1 + β - η_t λ_j`**:
   - *Source statement*: Assumes `(1 + β - η_t λ_j)^2 - 4 β ≥ 0` and `0 ≤ δ_i ≤ δ` without requiring `0 ≤ β` or `0 ≤ 1 + β - η_t λ_j` (used in `new_proof.tex:333` for nonnegative eigenvalues and entrywise sign alternation).
   - *Counterexample*: `Papers.arxiv_2312_14567.lem2_fails_without_one_add_beta_sub_eta_lam_nonneg` (`Papers/arxiv_2312_14567/MatrixProducts.lean`, at `η = 5`, `β = 1`, `λ_j = 1`, `k = 2`, `δ = [0, 3]`, `δ_max = 3`) satisfies `0 ≤ β`, `Δ = 5 ≥ 0`, and `0 ≤ δ_i ≤ δ_max`, yet `‖(T + Δ_max)^2‖_F^2 = 2 < 11 = ‖(T + Δ_0)(T + Δ_1)‖_F^2`.
   - *Repair*: `Papers.arxiv_2312_14567.frobenius_norm_perturbProdLeft_mono` and `Papers.arxiv_2312_14567.frobenius_norm_prod_add_topLeftPerturb_le_pow` (`Papers/arxiv_2312_14567/MatrixProducts.lean`) make `0 ≤ β` and `0 ≤ 1 + β - η_t λ_j` explicit.

4. **Lemma 8 (`new_proof.tex:416–439`, `arXiv:2312.14567v2`) — Omitted non-increasing stepsizes, final-step bound, nonzero discriminant, product-order swap, and sign typo**:
   - *Source statement*: Statement omits the Theorem 2 / Lemma 6 assumptions that stepsizes are non-increasing (`η_{t+1} ≥ ⋯ ≥ η_{t+k} ≥ 0`), `η_{t+k} λ_j ≤ 1`, and `Δ_{t+k} ≠ 0` in the `8 / √|Δ|` branch; `new_proof.tex:420` writes the left-to-right product `T_{t+1,j}⋯T_{t+k,j}` in place of `T_{t+k,j}⋯T_{t+1,j}` (`new_proof.tex:43`); and `new_proof.tex:428` writes `(η_{t'} - η_t) λ_j` instead of `(η_t - η_{t'}) λ_j` for the top-left entry of `T_{t',j} - T_{t,j}`.
   - *Counterexample*: `Papers.arxiv_2312_14567.lem_matrix_main_fails_without_nonincreasing_lr` (`Papers/arxiv_2312_14567/MatrixProducts.lean`, at `start = 0`, `k = 5`, `β = 1 / 4`, `λ_j = 1`, `η s = if s = 4 then 1 else 0`) satisfies `β ∈ [1 / 4, 1)`, `0 ≤ η_s λ_j ≤ 1`, `Δ_{start} ≥ 0`, and `Δ_{end} ≠ 0`, yet violates the bound for both `momentumProd` (`341 / 256 > 1 / √15`) and `momentumProdLeft` (`85 / 256 > 1 / √15`).
   - *Repair*: `Papers.arxiv_2312_14567.frobenius_norm_momentumProd_le_pow`, `Papers.arxiv_2312_14567.frobenius_norm_momentumProdLeft_le_pow`, `Papers.arxiv_2312_14567.l2_opNorm_momentumProd_le_min`, and `Papers.arxiv_2312_14567.l2_opNorm_momentumProdLeft_le_min` (`Papers/arxiv_2312_14567/MatrixProducts.lean`) state and prove the bound under non-increasing nonnegative stepsizes for both product orders.

5. **Lemma 9 (`new_proof.tex:444–502`, `arXiv:2312.14567v2`) — Discriminant boundary (`Δ > 0` vs `Δ ≥ 0`), missing `|1 + β - η λ|`, and omitted `0 ≤ β`**:
   - *Source statement*: Line 451 writes `(1 + β - η λ)^2 - 4 β > 0` in the statement while line 477 uses `Δ ≥ 0`; line 454 omits `|·|` around `1 + β - η λ` in `( |1 + β - η λ| + √Δ ) / 2`; and line 460 omits `0 ≤ β` for monotonicity in `η λ ≤ 1`.
   - *Counterexamples and witness*: In `Papers/arxiv_2312_14567/SpectralRadius.lean`:
     - `Papers.arxiv_2312_14567.lem_rho_monotonic_eq_real_at_zero_disc` (`η = 1 / 4`, `β = 1 / 4`, `λ = 1`, where `Δ = 0` and `1 / 2` is a real eigenvalue);
     - `Papers.arxiv_2312_14567.lem_rho_monotonic_formula_fails_without_abs` (`η = 2`, `β = 0`, `λ = 1`, where `ρ(T) = 1 ≠ 0 = (1 + β - η λ + √Δ) / 2`);
     - `Papers.arxiv_2312_14567.lem_rho_monotonic_antitone_fails_without_beta_nonneg` (`β = -2`, `η_1 λ_1 = 0 < 1 = η_2 λ_2`, where `2 = ρ(0) < 1 + √3 = ρ(1)`).
   - *Repair*: `Papers.arxiv_2312_14567.momentumSpectralRadius_eq_real`, `Papers.arxiv_2312_14567.momentumSpectralRadius_eq_complex`, and `Papers.arxiv_2312_14567.momentumSpectralRadius_antitone` (`Papers/arxiv_2312_14567/SpectralRadius.lean`).

6. **Lemma 10 (`new_proof.tex:504–516`, `arXiv:2312.14567v2`) — Omitted `0 ≤ β < 1` and `0 ≤ η λ ≤ 1 + β`**:
   - *Source statement*: Claims `ρ(T) ≤ 1 - η λ / 2 - η λ / (4 (1 - √β))` assuming only `(1 + β - η λ)^2 - 4 β > 0`.
   - *Counterexamples*: In `Papers/arxiv_2312_14567/SpectralRadius.lean`:
     - `Papers.arxiv_2312_14567.lem_rho_eta_beta_fails_without_beta_lt_one` (`η = 1 / 2`, `β = 4`, `λ = 1`);
     - `Papers.arxiv_2312_14567.lem_rho_eta_beta_fails_without_eta_lam_nonneg` (`η = -4`, `β = 1 / 4`, `λ = 1`);
     - `Papers.arxiv_2312_14567.lem_rho_eta_beta_fails_without_eta_lam_le_one_add_beta` (`η = 4`, `β = 1 / 4`, `λ = 1`).
   - *Repair*: `Papers.arxiv_2312_14567.momentumSpectralRadius_le_one_sub` and `Papers.arxiv_2312_14567.momentumSpectralRadius_le_one_sub_quarter` (`Papers/arxiv_2312_14567/SpectralRadius.lean`) restore `0 ≤ β < 1` and `0 ≤ η λ ≤ 1 + β`, proving both the exact bound and the simplified quarter-factor bound.

7. **Lemma 11 (`new_proof.tex:557–584`, `arXiv:2312.14567v2`) — Omitted Theorem 2 context (`κ ≥ 4`, `β = (1 - 1 / √κ)^2`, `1 ≤ K ≤ T`, and `η'_ℓ λ_j ≤ 1`)**:
   - *Source statement*: Claims `‖(T'_{ℓ,j})^K‖ ≤ 1` from `ℓ > 1`, `η'_ℓ λ_j > (1 - √β)^2`, and `K ≥ √κ ln(8 T)`, omitting the standing Theorem 2 condition `η'_ℓ λ_j ≤ 1` (needed to remain in the complex-conjugate eigenvalue regime `Δ ≤ 0`).
   - *Counterexample*: `Papers.arxiv_2312_14567.lem_stage_less_1_fails_without_eta_lam_le_one` (`Papers/arxiv_2312_14567/MatrixProducts.lean`, at `κ = 4`, `β = 1 / 4`, `η = 4`, `λ_j = 1`, `K = T = 16`, where `‖T^K‖ > 1`).
   - *Repair*: `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_stage_le_one` and `Papers.arxiv_2312_14567.l2_opNorm_momentumMatrix_pow_stage_le_one` (`Papers/arxiv_2312_14567/MatrixProducts.lean`).

### Proof-Step and Convention Notes

- **Theorem 1 (`main.tex:446–454`)**: The SGD update Eq. (3.10) (`main.tex:437`) divides by `|\mathcal{B}_t| = M` (Eq. (3.8), `main.tex:406`), so positive batch size `1 ≤ M` is written explicitly in `quadObj_sgdHardHessian_lower_bound`, `sampleSgdIter_sgdHardHessian_lower_bound`, `exists_quadObj_sgd_lower_bound`, `exists_sgd_suboptimal_objective`, and `exists_sampleSgd_suboptimal_objective` (`Papers/arxiv_2312_14567/LoewnerQuadratics.lean`).
- **Theorem 2 proof (Eq. (C.27), `new_proof.tex:594`)**: Eq. (C.27) writes `ln(2^{14} T^6 κ)` whereas Theorem 2 (Eq. (3.16), `main.tex:544`) and `new_proof.tex:612` assume `ln(2^{14} T^8)`. Because `T ≥ 2 C √κ ≥ √κ` implies `2^{14} T^6 κ ≤ 2^{14} T^8`, this step holds cleanly and is verified in `Papers.arxiv_2312_14567.stepDecay_main_T_ineq` (`Papers/arxiv_2312_14567/StagewiseBounds.lean`).
