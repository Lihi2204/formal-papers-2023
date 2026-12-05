module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litu Rout, Advait Parulekar, Constantine
   Caramanis, Sanjay Shakkottai, "A Theoretical Justification for Image Inpainting using
   Denoising Diffusion Probabilistic Models", arXiv:2302.01217 (v1),
   https://arxiv.org/abs/2302.01217v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01217.TwoStateNoisyInpainting

/-!
# Analytical Experimental Benchmark (`arXiv:2302.01217v1`, Appendix B.1)

This module formalizes the concrete $d = 2, k = 1$ analytical experimental benchmark from Section 1
(`fig:repaint`, `fig:repaintplus`) and Appendix B.1 (`sec:exps`, `subsec:impl-det`, lines
3355–3435) of Rout, Parulekar, Caramanis, and Shakkottai (`arXiv:2302.01217v1`):

1. **Concrete Model, Mask, and Variance Schedule**:
   - `experimentA`: $\mathbf{A} = [2/\sqrt{13}; 3/\sqrt{13}] \in \mathbb{R}^{2 \times 1}$.
   - `experimentMask`: $\mathbf{m} = [0; 1] \in \{0, 1\}^2$.
   - `experimentBeta`: $\beta = 9/10$.
2. **Verification of Standing Assumptions & Exact Spectral Norm**:
   - `experimentA_isOrthonormalModel`: $\mathbf{A}^T \mathbf{A} = \mathbf{I}_1$ (Assumption 1).
   - `experimentMask_isBinary`, `experiment_maskSpectralNorm_le`, and exact evaluation
     `experiment_maskSpectralNorm_eq`:
     $\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\| = 3 / \sqrt{13} < 1$,
     yielding `experiment_isValidInpaintingMask` (Assumption 2) and
     `experiment_isValidNoisyInpaintingMask` (Assumption 5).
3. **Intended-Domain Instantiation of Main Theorems**:
   - `experiment_repaintPlus_tendsto` and `experiment_repaintPlus_iteration_bound`: exact
     RePaint$^+$ sample recovery and logarithmic iteration bound (Theorem 4) on the benchmark.
   - `experiment_noisy_sSup_recovery` and `experiment_noisy_sSup_recovery_of_init`: uniform
     compact-support noisy-generator recovery (Corollary 7) instantiated on the benchmark.
   - `experiment_baselineRepaint_bias_limit`: exact asymptotic fixed point of baseline RePaint
     (`baselineRepaintTwoState`, `fig:repaint`, `fig:repaintplus`, Table 1 RMSE `22.97`) on the
     $d = 2, k = 1$ benchmark, preserving the observed first coordinate and converging along the
     $\sim 10^\circ$ line with slope $\frac{6\sqrt{1 - \beta}}{13 - 9\sqrt{1 - \beta}}$.
   - `experiment_repaintPlusRevSDE_bias_limit`: exact asymptotic fixed point of `RePaint+RevSDE`
     (`repaintPlusRevSDETwoState`, `fig:repaint-sde`, Section B.2 lines 3435–3445, Table 1 RMSE
     `27.61`), projecting onto the $\sim 56^\circ$ data manifold at the strictly attenuated vector
     $\frac{4\sqrt{1 - \beta}}{13 - 9\sqrt{1 - \beta}}\overrightarrow{\mathbf{x}_0}$, with strictly
     larger $\ell_2$ reconstruction error than baseline RePaint
     (`experiment_baselineRepaint_limit_err_lt_repaintPlusRevSDE`).

## Main declarations

* `Papers.arxiv_2302_01217.experimentA`
* `Papers.arxiv_2302_01217.experimentMask`
* `Papers.arxiv_2302_01217.experimentBeta`
* `Papers.arxiv_2302_01217.experimentA_isOrthonormalModel`
* `Papers.arxiv_2302_01217.experimentMask_isBinary`
* `Papers.arxiv_2302_01217.experiment_maskSpectralNorm_le`
* `Papers.arxiv_2302_01217.experiment_maskSpectralNorm_eq`
* `Papers.arxiv_2302_01217.experiment_isValidInpaintingMask`
* `Papers.arxiv_2302_01217.experiment_isValidNoisyInpaintingMask`
* `Papers.arxiv_2302_01217.experiment_repaintPlus_tendsto`
* `Papers.arxiv_2302_01217.experiment_repaintPlus_iteration_bound`
* `Papers.arxiv_2302_01217.experiment_noisy_sSup_recovery`
* `Papers.arxiv_2302_01217.experiment_noisy_sSup_recovery_of_init`
* `Papers.arxiv_2302_01217.experiment_baselineRepaint_bias_limit`
* `Papers.arxiv_2302_01217.experiment_repaintPlusRevSDE_bias_limit`
* `Papers.arxiv_2302_01217.experiment_baselineRepaint_limit_err_lt_repaintPlusRevSDE`

## Source correspondence

* Appendix B.1–B.2 (`sec:exps`, `subsec:impl-det`, `subsec:emp-res`, lines 3357–3445) & Section 1
  (`fig:repaint`, `fig:repaintplus`, `fig:repaint-sde`, `sample-table`, lines 671, 707):
  `experimentA`, `experimentMask`, `experimentBeta`, `experimentA_isOrthonormalModel`,
  `experimentMask_isBinary`, `experiment_maskSpectralNorm_le`, `experiment_maskSpectralNorm_eq`,
  `experiment_isValidInpaintingMask`, `experiment_isValidNoisyInpaintingMask`,
  `experiment_repaintPlus_tendsto`, `experiment_repaintPlus_iteration_bound`,
  `experiment_noisy_sSup_recovery`, `experiment_noisy_sSup_recovery_of_init`,
  `experiment_baselineRepaint_bias_limit`, `experiment_repaintPlusRevSDE_bias_limit`,
  `experiment_baselineRepaint_limit_err_lt_repaintPlusRevSDE`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix WithLp
open scoped InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2302_01217

section ExperimentalBenchmark

/-- The concrete data-generating matrix
$\mathbf{A} = \begin{bmatrix} 2/\sqrt{13} \\ 3/\sqrt{13} \end{bmatrix} \in \mathbb{R}^{2 \times 1}$
from Section B.1 (`subsec:impl-det`, line 3357). -/
noncomputable def experimentA : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 2 / Real.sqrt 13 else 3 / Real.sqrt 13

/-- The concrete inpainting mask $\mathbf{m} = \begin{bmatrix} 0 \\ 1 \end{bmatrix} \in \{0, 1\}^2$
from Section B.1 (`subsec:impl-det`, line 3359), masking the second coordinate while keeping the
first coordinate observed. -/
def experimentMask : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else 1

/-- The concrete variance parameter $\beta = 0.9 = 9/10$ from Section B.1 (`subsec:impl-det`,
line 3361). -/
noncomputable def experimentBeta : ℝ := (9 : ℝ) / 10

/-- The experimental model matrix $\mathbf{A} = [2/\sqrt{13}; 3/\sqrt{13}]$ has orthonormal
columns: $\mathbf{A}^T \mathbf{A} = \mathbf{I}_1$ (Assumption 1). -/
theorem experimentA_isOrthonormalModel : IsOrthonormalModel experimentA := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [experimentA, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Matrix.one_apply_eq]
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have hSq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt h13
  calc
    2 / Real.sqrt 13 * (2 / Real.sqrt 13) + 3 / Real.sqrt 13 * (3 / Real.sqrt 13)
      = (4 + 9) / (Real.sqrt 13 * Real.sqrt 13) := by ring
    _ = 13 / 13 := by rw [hSq]; ring
    _ = 1 := by norm_num

/-- The experimental mask $\mathbf{m} = [0; 1]$ is a binary mask in $\{0, 1\}^2$. -/
theorem experimentMask_isBinary : IsBinaryMask experimentMask := by
  intro i
  fin_cases i
  · left; rfl
  · right; rfl

private lemma experimentMasked_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask) x).ofLp 0 =
      (6 / 13) * x.ofLp 1 := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have hSq13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt h13
  simp only [matVecMul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.mul_apply, experimentA, Matrix.transpose_apply, Matrix.of_apply,
    ↓reduceIte, Fin.one_eq_zero_iff, maskDiag_def, experimentMask, diagonal_apply]
  have hEntries :
      (2 / Real.sqrt 13 * (2 / Real.sqrt 13) * 0) * x.ofLp 0 +
        (2 / Real.sqrt 13 * (3 / Real.sqrt 13) * 1) * x.ofLp 1 =
        (6 / 13) * x.ofLp 1 := by
    calc
      (2 / Real.sqrt 13 * (2 / Real.sqrt 13) * 0) * x.ofLp 0 +
          (2 / Real.sqrt 13 * (3 / Real.sqrt 13) * 1) * x.ofLp 1
        = (6 / (Real.sqrt 13 * Real.sqrt 13)) * x.ofLp 1 := by ring
      _ = (6 / 13) * x.ofLp 1 := by rw [hSq13]
  simpa [mul_add, add_mul, mul_assoc] using hEntries

private lemma experimentMasked_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask) x).ofLp 1 =
      (9 / 13) * x.ofLp 1 := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have hSq13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt h13
  simp only [matVecMul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.mul_apply, experimentA, Matrix.transpose_apply, Matrix.of_apply,
    ↓reduceIte, Fin.one_eq_zero_iff, maskDiag_def, experimentMask, diagonal_apply]
  have hEntries :
      (3 / Real.sqrt 13 * (2 / Real.sqrt 13) * 0) * x.ofLp 0 +
        (3 / Real.sqrt 13 * (3 / Real.sqrt 13) * 1) * x.ofLp 1 =
        (9 / 13) * x.ofLp 1 := by
    calc
      (3 / Real.sqrt 13 * (2 / Real.sqrt 13) * 0) * x.ofLp 0 +
          (3 / Real.sqrt 13 * (3 / Real.sqrt 13) * 1) * x.ofLp 1
        = (9 / (Real.sqrt 13 * Real.sqrt 13)) * x.ofLp 1 := by ring
      _ = (9 / 13) * x.ofLp 1 := by rw [hSq13]
  simpa [mul_add, add_mul, mul_assoc] using hEntries

/-- The spectral norm $\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\|$ of the
Section B.1 benchmark is bounded above by $3 / \sqrt{13} < 1$. -/
theorem experiment_maskSpectralNorm_le :
    maskSpectralNorm experimentA experimentMask ≤ 3 / Real.sqrt 13 := by
  rw [maskSpectralNorm_def, ← norm_matCLM]
  have h13Pos : (0 : ℝ) < 13 := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [matCLM_apply, EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    experimentMasked_apply_zero, experimentMasked_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt h13Pos.le]
  have hNonneg0 : 0 ≤ (x.ofLp 0) ^ 2 := sq_nonneg (x.ofLp 0)
  linarith

/-- Exact spectral norm of the Section B.1 benchmark:
$\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\| = 3 / \sqrt{13}$. -/
theorem experiment_maskSpectralNorm_eq :
    maskSpectralNorm experimentA experimentMask = 3 / Real.sqrt 13 := by
  refine le_antisymm experiment_maskSpectralNorm_le ?_
  rw [maskSpectralNorm_def, ← norm_matCLM]
  set e₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun i ↦ if i = 0 then 0 else 1)
  have hNormE1 : ‖e₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₁]
  have h13Pos : (0 : ℝ) < 13 := by norm_num
  have hImgNorm :
      ‖matCLM (experimentA * experimentAᵀ * maskDiag experimentMask) e₁‖ =
        3 / Real.sqrt 13 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [matCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      experimentMasked_apply_zero, experimentMasked_apply_one]
    have hE1_1 : e₁.ofLp 1 = 1 := by simp [e₁]
    rw [hE1_1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [div_pow, Real.sq_sqrt h13Pos.le]
    norm_num
  have hOp := (matCLM (experimentA * experimentAᵀ * maskDiag experimentMask)).le_opNorm e₁
  rw [hImgNorm, hNormE1, mul_one] at hOp
  exact hOp

/-- The Section B.1 experimental model $\mathbf{A} = [2/\sqrt{13}; 3/\sqrt{13}]$ and mask
$\mathbf{m} = [0; 1]$ satisfy the inpainting contractivity assumption
$\lambda_{\max} = \|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\| < 1$ (Assumption 2). -/
theorem experiment_isValidInpaintingMask :
    IsValidInpaintingMask experimentA experimentMask where
  isBinary := experimentMask_isBinary
  spectralNorm_lt_one := by
    refine experiment_maskSpectralNorm_le.trans_lt ?_
    have hSqrtLt : (3 : ℝ) < Real.sqrt 13 := by
      calc
        (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 9 := by norm_num
        _ < Real.sqrt 13 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hSqrtPos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
    exact (div_lt_one hSqrtPos).mpr hSqrtLt

/-- Any perturbation $\boldsymbol{\delta} \in \mathbb{R}^{2 \times 2}$ with
$\|\boldsymbol{\delta}\| < 1 - 3/\sqrt{13}$ satisfies the noisy-generator inpainting assumption
`IsValidNoisyInpaintingMask experimentA δ experimentMask` (Assumption 5) on the Section B.1
benchmark. -/
theorem experiment_isValidNoisyInpaintingMask (δ : Matrix (Fin 2) (Fin 2) ℝ)
    (hδ : ‖δ‖ < 1 - 3 / Real.sqrt 13) :
    IsValidNoisyInpaintingMask experimentA δ experimentMask where
  isBinary := experimentMask_isBinary
  spectralNorm_lt_one := by
    rw [noisyMaskSpectralNorm_def, Matrix.add_mul]
    have hMaskNorm : ‖maskDiag experimentMask‖ ≤ 1 :=
      experimentMask_isBinary.norm_maskDiag_le_one
    have h1 : ‖experimentA * experimentAᵀ * maskDiag experimentMask‖ ≤
        3 / Real.sqrt 13 := experiment_maskSpectralNorm_le
    have h2 : ‖δ * maskDiag experimentMask‖ ≤ ‖δ‖ := by
      calc
        ‖δ * maskDiag experimentMask‖ ≤ ‖δ‖ * ‖maskDiag experimentMask‖ :=
          l2_opNorm_mul δ (maskDiag experimentMask)
        _ ≤ ‖δ‖ * 1 :=
          mul_le_mul_of_nonneg_left hMaskNorm (norm_nonneg δ)
        _ = ‖δ‖ := mul_one ‖δ‖
    calc
      ‖experimentA * experimentAᵀ * maskDiag experimentMask +
          δ * maskDiag experimentMask‖
        ≤ ‖experimentA * experimentAᵀ * maskDiag experimentMask‖ +
            ‖δ * maskDiag experimentMask‖ := norm_add_le _ _
      _ ≤ 3 / Real.sqrt 13 + ‖δ‖ := add_le_add h1 h2
      _ < 1 := by linarith

/-- Exact asymptotic sample recovery of two-state RePaint$^+$ instantiated on the Section B.1
experimental benchmark $(\mathbf{A}, \mathbf{m}) = ([2/\sqrt{13}; 3/\sqrt{13}], [0; 1])$. -/
theorem experiment_repaintPlus_tendsto (z0 : EuclideanSpace ℝ (Fin 1))
    (x1Rev : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun r ↦ repaintPlusTwoState experimentA experimentMask
        (dataSample experimentA z0) x1Rev r)
      atTop (nhds (dataSample experimentA z0)) :=
  tendsto_repaintPlusTwoState experimentA_isOrthonormalModel
    experiment_isValidInpaintingMask z0 x1Rev

/-- Uniform compact-support noisy-generator recovery (Corollary 7) instantiated on the Section B.1
experimental benchmark. -/
theorem experiment_noisy_sSup_recovery (δ : Matrix (Fin 2) (Fin 2) ℝ)
    (hδNorm : ‖δ‖ < 1 - 3 / Real.sqrt 13)
    {θHat : Matrix (Fin 2) (Fin 2) ℝ}
    (hθHat : θHat =
      optimalTwoStateWeights experimentA experimentBeta +
        Real.sqrt (1 - experimentBeta) • δ)
    {κ ε R₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hR₀ : 0 ≤ R₀)
    (hδ : ‖δ‖ ≤ (ε / 2) * (1 - noisyMaskSpectralNorm experimentA δ experimentMask) / κ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x1Rev : EuclideanSpace ℝ (Fin 2), ‖x1Rev‖ ≤ R₀ →
      sSup ((fun z0 : EuclideanSpace ℝ (Fin 1) ↦
        ‖repaintPlusNoisyTwoState experimentA δ experimentMask
          (dataSample experimentA z0) x1Rev r - dataSample experimentA z0‖) ''
          {z0 | ‖dataSample experimentA z0‖ ≤ κ}) ≤ ε := by
  have hβ : experimentBeta < 1 := by
    rw [experimentBeta]
    norm_num
  exact sSup_noisy_error_le_eps_eventually experimentA_isOrthonormalModel
    (experiment_isValidNoisyInpaintingMask δ hδNorm) hβ hθHat hκ hε hR₀ hδ

/-- Explicit logarithmic iteration complexity guarantee (Theorem 4, `thm:inp-d-dim`) instantiated on
the Section B.1 analytical benchmark with $\lambda_{\max} = 3 / \sqrt{13}$. -/
theorem experiment_repaintPlus_iteration_bound {ε : ℝ} (hε : 0 < ε)
    (z0 : EuclideanSpace ℝ (Fin 1)) (x1Rev : EuclideanSpace ℝ (Fin 2)) :
    ∃ r₀ : ℕ,
      (r₀ : ℝ) ≤ max 0
        (Real.log (‖optimalTwoStateWeights experimentA experimentBeta‖ *
            ‖x1Rev - dataSample experimentA z0‖ /
            (ε * Real.sqrt (1 - experimentBeta))) /
          Real.log (1 / (3 / Real.sqrt 13))) + 1 ∧
      ∀ r ≥ r₀,
        ‖repaintPlusTwoState experimentA experimentMask
            (dataSample experimentA z0) x1Rev r - dataSample experimentA z0‖ ≤
          (3 / Real.sqrt 13) ^ r *
            (‖optimalTwoStateWeights experimentA experimentBeta‖ *
              ‖x1Rev - dataSample experimentA z0‖ / Real.sqrt (1 - experimentBeta)) ∧
        (3 / Real.sqrt 13) ^ r *
          (‖optimalTwoStateWeights experimentA experimentBeta‖ *
            ‖x1Rev - dataSample experimentA z0‖ / Real.sqrt (1 - experimentBeta)) ≤ ε := by
  have hβ : experimentBeta < 1 := by
    rw [experimentBeta]
    norm_num
  simpa only [experiment_maskSpectralNorm_eq] using
    exists_repaintPlusTwoState_le_eps experimentA_isOrthonormalModel
      experiment_isValidInpaintingMask hβ hε z0 x1Rev

/-- Uniform compact-support noisy-generator recovery (`cor:thm-inp-d-dim-noise`) instantiated on
the Section B.1 benchmark for fixed reverse initialization $\overleftarrow{\mathbf{x}_1}$. -/
theorem experiment_noisy_sSup_recovery_of_init (δ : Matrix (Fin 2) (Fin 2) ℝ)
    (hδNorm : ‖δ‖ < 1 - 3 / Real.sqrt 13)
    {θHat : Matrix (Fin 2) (Fin 2) ℝ}
    (hθHat : θHat =
      optimalTwoStateWeights experimentA experimentBeta +
        Real.sqrt (1 - experimentBeta) • δ)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hδ : ‖δ‖ ≤ (ε / 2) * (1 - noisyMaskSpectralNorm experimentA δ experimentMask) / κ)
    (x1Rev : EuclideanSpace ℝ (Fin 2)) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      sSup ((fun z0 : EuclideanSpace ℝ (Fin 1) ↦
        ‖repaintPlusNoisyTwoState experimentA δ experimentMask
          (dataSample experimentA z0) x1Rev r - dataSample experimentA z0‖) ''
          {z0 | ‖dataSample experimentA z0‖ ≤ κ}) ≤ ε := by
  have hβ : experimentBeta < 1 := by
    rw [experimentBeta]
    norm_num
  exact sSup_noisy_error_le_eps_of_init experimentA_isOrthonormalModel
    (experiment_isValidNoisyInpaintingMask δ hδNorm) hβ hθHat hκ hε hδ x1Rev

private lemma experimentProj_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (matVecMul (experimentA * experimentAᵀ) x).ofLp 1 =
      (6 / 13) * x.ofLp 0 + (9 / 13) * x.ofLp 1 := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have hSq13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt h13
  simp only [matVecMul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.mul_apply, experimentA, Matrix.transpose_apply, Matrix.of_apply,
    ↓reduceIte, Fin.one_eq_zero_iff]
  have hEntries :
      (3 / Real.sqrt 13 * (2 / Real.sqrt 13)) * x.ofLp 0 +
        (3 / Real.sqrt 13 * (3 / Real.sqrt 13)) * x.ofLp 1 =
        (6 / 13) * x.ofLp 0 + (9 / 13) * x.ofLp 1 := by
    calc
      (3 / Real.sqrt 13 * (2 / Real.sqrt 13)) * x.ofLp 0 +
          (3 / Real.sqrt 13 * (3 / Real.sqrt 13)) * x.ofLp 1
        = (6 / (Real.sqrt 13 * Real.sqrt 13)) * x.ofLp 0 +
            (9 / (Real.sqrt 13 * Real.sqrt 13)) * x.ofLp 1 := by ring
      _ = (6 / 13) * x.ofLp 0 + (9 / 13) * x.ofLp 1 := by rw [hSq13]
  simpa [mul_add, add_mul, mul_assoc] using hEntries

/-- Exact asymptotic bias limit of baseline unaligned RePaint (`baselineRepaintTwoState`) on the
Section B.1 benchmark (`fig:repaint`, `fig:repaintplus`, `sample-table` RMSE `22.97`): for
$\beta = 9/10$, $\mathbf{A} = [2/\sqrt{13}; 3/\sqrt{13}]$, and $\mathbf{m} = [0; 1]$, the
iterates converge to `[x₀.ofLp 0, (4 * c / (13 - 9 * c)) * x₀.ofLp 1]` where
$c = \sqrt{1 - \beta}$, preserving the observed first coordinate identically and lying along the
$\sim 10^\circ$ line with slope $\frac{6 c}{13 - 9 c}$, strictly distinct from
$\overrightarrow{\mathbf{x}_0}$ whenever $\mathbf{z}_0 \ne \mathbf{0}$. -/
theorem experiment_baselineRepaint_bias_limit
    {z0 : EuclideanSpace ℝ (Fin 1)} (hz0 : z0 ≠ 0) (x1Rev : EuclideanSpace ℝ (Fin 2)) :
    let c := Real.sqrt (1 - experimentBeta)
    let x0 := dataSample experimentA z0
    let baselineLimit : EuclideanSpace ℝ (Fin 2) :=
      toLp 2 (fun i ↦ if i = 0 then x0.ofLp 0 else (4 * c / (13 - 9 * c)) * x0.ofLp 1)
    Tendsto
        (fun r ↦ baselineRepaintTwoState experimentA experimentBeta experimentMask
          x0 x1Rev r)
        atTop (nhds baselineLimit) ∧
      baselineLimit.ofLp 0 = x0.ofLp 0 ∧
      baselineLimit.ofLp 1 = (6 * c / (13 - 9 * c)) * baselineLimit.ofLp 0 ∧
      baselineLimit ≠ x0 := by
  dsimp only
  set c : ℝ := Real.sqrt (1 - experimentBeta)
  set x0 : EuclideanSpace ℝ (Fin 2) := dataSample experimentA z0
  set limitScale : ℝ := 4 * c / (13 - 9 * c)
  set baselineLimit : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 (fun i ↦ if i = 0 then x0.ofLp 0 else limitScale * x0.ofLp 1)
  set v : ℕ → EuclideanSpace ℝ (Fin 2) :=
    baselineRepaintTwoState experimentA experimentBeta experimentMask x0 x1Rev
  have hcPos : 0 < c := by
    dsimp [c, experimentBeta]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hcLt1 : c < 1 := by
    dsimp [c, experimentBeta]
    calc
      Real.sqrt (1 - 9 / 10) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hDenomPos : 0 < 13 - 9 * c := by linarith
  have hDenomNe : 13 - 9 * c ≠ 0 := hDenomPos.ne'
  have hSample0 : x0.ofLp 0 = (2 / Real.sqrt 13) * z0.ofLp 0 := by
    simp [x0, mulVec, dotProduct, experimentA]
  have hSample1 : x0.ofLp 1 = (3 / Real.sqrt 13) * z0.ofLp 0 := by
    simp [x0, mulVec, dotProduct, experimentA]
  have hCoord0 : ∀ r : ℕ, (v (r + 1)).ofLp 0 = x0.ofLp 0 := by
    intro r
    simp [v, baselineRepaintTwoState_succ, inpaintCombine_def, maskDiag_def,
      experimentMask, complMask_def, mulVec, dotProduct]
  have hCoord1Step : ∀ r : ℕ,
      (v (r + 1)).ofLp 1 =
        c * ((6 / 13) * (v r).ofLp 0 + (9 / 13) * (v r).ofLp 1) := by
    intro r
    have hVal : (v (r + 1)).ofLp 1 =
        c * (matVecMul (experimentA * experimentAᵀ) (v r)).ofLp 1 := by
      dsimp [c]
      simp [v, baselineRepaintTwoState_succ, inpaintCombine_def, maskDiag_def,
        complMask_def, optimalTwoStateWeights_def, experimentMask, mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hVal, experimentProj_apply_one]
  have hCross01 : (6 / 13 : ℝ) * x0.ofLp 0 = (4 / 13 : ℝ) * x0.ofLp 1 := by
    rw [hSample0, hSample1]
    ring
  have hFixedY : c * ((6 / 13) * x0.ofLp 0 + (9 / 13) * (limitScale * x0.ofLp 1)) =
      limitScale * x0.ofLp 1 := by
    have hMul : limitScale * (13 - 9 * c) = 4 * c := by
      dsimp [limitScale]
      exact div_mul_cancel₀ _ hDenomNe
    rw [hCross01]
    linear_combination -(x0.ofLp 1 / 13) * hMul
  have hIter1 : ∀ n : ℕ,
      (v (n + 1)).ofLp 1 - limitScale * x0.ofLp 1 =
        (c * (9 / 13)) ^ n * ((v 1).ofLp 1 - limitScale * x0.ofLp 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hCoord1Step (n + 1), hCoord0 n]
      calc
        c * ((6 / 13) * x0.ofLp 0 + (9 / 13) * (v (n + 1)).ofLp 1) - limitScale * x0.ofLp 1
          = (c * ((6 / 13) * x0.ofLp 0 + (9 / 13) * (v (n + 1)).ofLp 1)) -
              (c * ((6 / 13) * x0.ofLp 0 + (9 / 13) * (limitScale * x0.ofLp 1))) := by
              rw [hFixedY]
        _ = (c * (9 / 13)) * ((v (n + 1)).ofLp 1 - limitScale * x0.ofLp 1) := by ring
        _ = (c * (9 / 13)) ^ (n + 1) * ((v 1).ofLp 1 - limitScale * x0.ofLp 1) := by
              rw [ih, pow_succ']
              ring
  have hNormBound : ∀ n : ℕ,
      ‖v (n + 1) - baselineLimit‖ ≤
        (c * (9 / 13)) ^ n * |(v 1).ofLp 1 - limitScale * x0.ofLp 1| := by
    intro n
    have hDiff0 : (v (n + 1) - baselineLimit).ofLp 0 = 0 := by
      simp [baselineLimit, hCoord0 n]
    have hDiff1 : (v (n + 1) - baselineLimit).ofLp 1 =
        (v (n + 1)).ofLp 1 - limitScale * x0.ofLp 1 := by
      simp [baselineLimit]
    have hNormSq : ‖v (n + 1) - baselineLimit‖ ^ 2 =
        ((c * (9 / 13)) ^ n * |(v 1).ofLp 1 - limitScale * x0.ofLp 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hDiff0, hDiff1, norm_zero,
        zero_pow two_ne_zero, zero_add, hIter1 n]
      simp_rw [Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hNormSq)
  have hTendShift : Tendsto (fun n ↦ v (n + 1)) atTop (nhds baselineLimit) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) hNormBound ?_
    have hc913_nonneg : 0 ≤ c * (9 / 13) := by positivity
    have hc913_lt_one : c * (9 / 13) < 1 := by linarith
    have hPowTend :
        Tendsto (fun n : ℕ ↦ (c * (9 / 13)) ^ n * |(v 1).ofLp 1 - limitScale * x0.ofLp 1|)
          atTop (nhds (0 * |(v 1).ofLp 1 - limitScale * x0.ofLp 1|)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc913_nonneg hc913_lt_one).mul_const _
    simpa using hPowTend
  have hTend : Tendsto v atTop (nhds baselineLimit) :=
    (tendsto_add_atTop_iff_nat 1).mp hTendShift
  have hLimit0 : baselineLimit.ofLp 0 = x0.ofLp 0 := by simp [baselineLimit]
  have hSlope : baselineLimit.ofLp 1 = (6 * c / (13 - 9 * c)) * baselineLimit.ofLp 0 := by
    have hLimit1 : baselineLimit.ofLp 1 = limitScale * x0.ofLp 1 := by simp [baselineLimit]
    rw [hLimit1, hLimit0, hSample0, hSample1]
    dsimp [limitScale]
    ring
  have hNe : baselineLimit ≠ x0 := by
    intro hEq
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hEq
    have hLimit1 : baselineLimit.ofLp 1 = limitScale * x0.ofLp 1 := by simp [baselineLimit]
    rw [hLimit1] at h1
    have hz00 : z0.ofLp 0 ≠ 0 := by
      intro h0
      apply hz0
      ext i
      fin_cases i
      exact h0
    have hx01 : x0.ofLp 1 ≠ 0 := by
      rw [hSample1]
      exact mul_ne_zero (div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hz00
    have hScale1 : limitScale = 1 := by
      have hMul : (limitScale - 1) * x0.ofLp 1 = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hx01)
    dsimp [limitScale] at hScale1
    have hMul := (div_eq_one_iff_eq hDenomNe).mp hScale1
    linarith
  exact ⟨hTend, hLimit0, hSlope, hNe⟩

/-- Exact asymptotic attenuation bias of `RePaint+RevSDE` (`repaintPlusRevSDETwoState`, appending
one unaligned reverse DDPM step without $1 / \sqrt{1 - \beta}$ alignment; `fig:repaint-sde`,
Section B.2 lines 3435–3445, `sample-table` RMSE `27.61`) on the Section B.1 benchmark: for
$\beta = 9/10$, $\mathbf{A} = [2/\sqrt{13}; 3/\sqrt{13}]$, and $\mathbf{m} = [0; 1]$, the
`RePaint+RevSDE` iterates project onto the $\sim 56^\circ$ data manifold at the strictly attenuated
vector $\frac{4\sqrt{1 - \beta}}{13 - 9\sqrt{1 - \beta}}\overrightarrow{\mathbf{x}_0} \ne
\overrightarrow{\mathbf{x}_0}$ whenever $\mathbf{z}_0 \ne \mathbf{0}$. -/
theorem experiment_repaintPlusRevSDE_bias_limit
    {z0 : EuclideanSpace ℝ (Fin 1)} (hz0 : z0 ≠ 0) (x1Rev : EuclideanSpace ℝ (Fin 2)) :
    let c := Real.sqrt (1 - experimentBeta)
    let limitScale := 4 * c / (13 - 9 * c)
    Tendsto
      (fun r ↦ repaintPlusRevSDETwoState experimentA experimentBeta experimentMask
        (dataSample experimentA z0) x1Rev r)
      atTop (nhds (limitScale • dataSample experimentA z0)) ∧
    limitScale • dataSample experimentA z0 ≠ dataSample experimentA z0 := by
  dsimp only
  set c : ℝ := Real.sqrt (1 - experimentBeta)
  set limitScale : ℝ := 4 * c / (13 - 9 * c)
  have hcPos : 0 < c := by
    dsimp [c, experimentBeta]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hcLt1 : c < 1 := by
    dsimp [c, experimentBeta]
    calc
      Real.sqrt (1 - 9 / 10) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hDenomPos : 0 < 13 - 9 * c := by linarith
  have hDenomNe : 13 - 9 * c ≠ 0 := hDenomPos.ne'
  have hSample0 : ∀ z : EuclideanSpace ℝ (Fin 1),
      (dataSample experimentA z).ofLp 0 = (2 / Real.sqrt 13) * z.ofLp 0 := by
    intro z
    simp [mulVec, dotProduct, experimentA]
  have hSample1 : ∀ z : EuclideanSpace ℝ (Fin 1),
      (dataSample experimentA z).ofLp 1 = (3 / Real.sqrt 13) * z.ofLp 0 := by
    intro z
    simp [mulVec, dotProduct, experimentA]
  have hMaskedAction : ∀ z : EuclideanSpace ℝ (Fin 1),
      matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask)
        (dataSample experimentA z) =
      (9 / 13 : ℝ) • dataSample experimentA z := by
    intro z
    ext i
    fin_cases i
    · change (matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask)
          (dataSample experimentA z)).ofLp 0 =
        ((9 / 13 : ℝ) • dataSample experimentA z).ofLp 0
      rw [experimentMasked_apply_zero, hSample1 z, PiLp.smul_apply, smul_eq_mul, hSample0 z]
      ring
    · change (matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask)
          (dataSample experimentA z)).ofLp 1 =
        ((9 / 13 : ℝ) • dataSample experimentA z).ofLp 1
      rw [experimentMasked_apply_one, hSample1 z, PiLp.smul_apply, smul_eq_mul, hSample1 z]
  have hComplAction : ∀ z : EuclideanSpace ℝ (Fin 1),
      matVecMul (experimentA * experimentAᵀ * maskDiag (complMask experimentMask))
        (dataSample experimentA z) =
      (4 / 13 : ℝ) • dataSample experimentA z := by
    intro z
    calc
      matVecMul (experimentA * experimentAᵀ * maskDiag (complMask experimentMask))
          (dataSample experimentA z)
        = matVecMul (experimentA * experimentAᵀ * (1 - maskDiag experimentMask))
            (dataSample experimentA z) := by rw [maskDiag_complMask]
      _ = matVecMul (experimentA * experimentAᵀ) (dataSample experimentA z) -
            matVecMul (experimentA * experimentAᵀ * maskDiag experimentMask)
              (dataSample experimentA z) := by
          rw [Matrix.mul_sub, Matrix.mul_one, sub_matVecMul]
      _ = dataSample experimentA z - (9 / 13 : ℝ) • dataSample experimentA z := by
          rw [← projMatrix_def, dataSample_def,
            experimentA_isOrthonormalModel.matVecMul_projMatrix_matVecMul,
            ← dataSample_def, projMatrix_def, hMaskedAction]
      _ = (4 / 13 : ℝ) • dataSample experimentA z := by
          have hSub : (1 : ℝ) - 9 / 13 = 4 / 13 := by norm_num
          rw [← hSub, sub_smul, one_smul]
  have hInitSubspace : ∃ zInit : EuclideanSpace ℝ (Fin 1),
      matVecMul (optimalTwoStateWeights experimentA experimentBeta) x1Rev =
        dataSample experimentA zInit := by
    refine ⟨c • matVecMul experimentAᵀ x1Rev, ?_⟩
    rw [optimalTwoStateWeights_def, dataSample_def, smul_matVecMul, matVecMul_smul, matVecMul_mul]
  obtain ⟨zInit, hzInit⟩ := hInitSubspace
  have hIterForm : ∀ r : ℕ, ∃ z_r : EuclideanSpace ℝ (Fin 1),
      repaintPlusRevSDETwoState experimentA experimentBeta experimentMask
        (dataSample experimentA z0) x1Rev r = dataSample experimentA z_r ∧
      z_r - limitScale • z0 = (c * (9 / 13)) ^ r • (zInit - limitScale • z0) := by
    intro r
    induction r with
    | zero =>
      refine ⟨zInit, ?_, by simp⟩
      rw [repaintPlusRevSDETwoState_def, repaintPlusIter_zero, hzInit]
    | succ r ih =>
      obtain ⟨z_r, hEq, hDiff⟩ := ih
      refine ⟨(c * (9 / 13)) • z_r + (c * (4 / 13)) • z0, ?_, ?_⟩
      · rw [repaintPlusRevSDETwoState_def] at hEq ⊢
        rw [repaintPlusIter_succ, repaintPlusStep_def, hEq, optimalTwoStateWeights_def,
          Matrix.smul_mul, Matrix.smul_mul, smul_matVecMul, smul_matVecMul,
          hMaskedAction z_r, hComplAction z0]
        simp only [dataSample_def, matVecMul_add, matVecMul_smul, smul_smul]
        rfl
      · have hFixedScalar : (c * (9 / 13)) * limitScale + c * (4 / 13) = limitScale := by
          have hDenomNe' : 13 - c * 9 ≠ 0 := by linarith
          dsimp [limitScale]
          field_simp [hDenomNe, hDenomNe']
          ring
        calc
          (c * (9 / 13)) • z_r + (c * (4 / 13)) • z0 - limitScale • z0
            = (c * (9 / 13)) • (z_r - limitScale • z0) +
                ((c * (9 / 13)) * limitScale + c * (4 / 13) - limitScale) • z0 := by
              module
          _ = (c * (9 / 13)) • (z_r - limitScale • z0) := by
              rw [hFixedScalar, sub_self, zero_smul, add_zero]
          _ = (c * (9 / 13)) ^ (r + 1) • (zInit - limitScale • z0) := by
              rw [hDiff, smul_smul, pow_succ']
  have hNormBound : ∀ r : ℕ,
      ‖repaintPlusRevSDETwoState experimentA experimentBeta experimentMask
          (dataSample experimentA z0) x1Rev r -
        limitScale • dataSample experimentA z0‖ ≤
      (c * (9 / 13)) ^ r * ‖zInit - limitScale • z0‖ := by
    intro r
    obtain ⟨z_r, hEq, hDiff⟩ := hIterForm r
    rw [hEq]
    simp only [dataSample_def]
    rw [← matVecMul_smul, ← matVecMul_sub,
      experimentA_isOrthonormalModel.norm_matVecMul_eq, hDiff, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by positivity) r)]
  have hTend :
      Tendsto
        (fun r ↦ repaintPlusRevSDETwoState experimentA experimentBeta experimentMask
          (dataSample experimentA z0) x1Rev r)
        atTop (nhds (limitScale • dataSample experimentA z0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun r ↦ norm_nonneg _) hNormBound ?_
    have hc913_nonneg : 0 ≤ c * (9 / 13) := by positivity
    have hc913_lt_one : c * (9 / 13) < 1 := by linarith
    have hPowTend :
        Tendsto (fun r : ℕ ↦ (c * (9 / 13)) ^ r * ‖zInit - limitScale • z0‖)
          atTop (nhds (0 * ‖zInit - limitScale • z0‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc913_nonneg hc913_lt_one).mul_const _
    simpa using hPowTend
  refine ⟨hTend, ?_⟩
  intro hEq
  have hDataNe : dataSample experimentA z0 ≠ 0 := by
    intro h0
    apply hz0
    have hNorm0 : ‖z0‖ = 0 := by
      rw [← experimentA_isOrthonormalModel.norm_matVecMul_eq z0, ← dataSample_def, h0, norm_zero]
    exact norm_eq_zero.mp hNorm0
  have hScaleNe : limitScale ≠ 1 := by
    dsimp [limitScale]
    intro hOne
    have hMul := (div_eq_one_iff_eq hDenomNe).mp hOne
    linarith
  have hSub : (limitScale - 1) • dataSample experimentA z0 = 0 := by
    rw [sub_smul, one_smul, hEq, sub_self]
  rcases smul_eq_zero.mp hSub with h0 | h0
  · exact hScaleNe (sub_eq_zero.mp h0)
  · exact hDataNe h0

/-- Comparing the asymptotic reconstruction errors on the Section B.1–B.2 benchmark
(`sample-table`: `22.97` vs `27.61`): for every $\mathbf{z}_0 \ne \mathbf{0}$, the limiting
$\ell_2$ reconstruction error of baseline RePaint is strictly smaller than that of
`RePaint+RevSDE`, because `RePaint+RevSDE` introduces attenuation bias even on the observed
coordinate $0$. -/
theorem experiment_baselineRepaint_limit_err_lt_repaintPlusRevSDE
    {z0 : EuclideanSpace ℝ (Fin 1)} (hz0 : z0 ≠ 0) :
    let c := Real.sqrt (1 - experimentBeta)
    let x0 := dataSample experimentA z0
    let limitScale := 4 * c / (13 - 9 * c)
    let baselineLimit : EuclideanSpace ℝ (Fin 2) :=
      toLp 2 (fun i ↦ if i = 0 then x0.ofLp 0 else limitScale * x0.ofLp 1)
    ‖baselineLimit - x0‖ < ‖limitScale • x0 - x0‖ := by
  dsimp only
  set c : ℝ := Real.sqrt (1 - experimentBeta)
  set x0 : EuclideanSpace ℝ (Fin 2) := dataSample experimentA z0
  set limitScale : ℝ := 4 * c / (13 - 9 * c)
  set baselineLimit : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 (fun i ↦ if i = 0 then x0.ofLp 0 else limitScale * x0.ofLp 1)
  have hcLt1 : c < 1 := by
    dsimp [c, experimentBeta]
    calc
      Real.sqrt (1 - 9 / 10) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hcPos : 0 < c := by
    dsimp [c, experimentBeta]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hDenomPos : 0 < 13 - 9 * c := by linarith
  have hScaleLt1 : limitScale < 1 := by
    dsimp [limitScale]
    rw [div_lt_one hDenomPos]
    linarith
  have hz00 : z0.ofLp 0 ≠ 0 := by
    intro h0
    apply hz0
    ext i
    fin_cases i
    exact h0
  have hx00 : x0.ofLp 0 ≠ 0 := by
    have hSample0 : x0.ofLp 0 = (2 / Real.sqrt 13) * z0.ofLp 0 := by
      simp [x0, mulVec, dotProduct, experimentA]
    rw [hSample0]
    exact mul_ne_zero (div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hz00
  have hTerm0Pos : 0 < ((limitScale - 1) * x0.ofLp 0) ^ 2 := by
    have hNe : (limitScale - 1) * x0.ofLp 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hScaleLt1.ne) hx00
    exact sq_pos_iff.mpr hNe
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have hBL0 : (baselineLimit - x0).ofLp 0 = 0 := by simp [baselineLimit]
  have hBL1 : (baselineLimit - x0).ofLp 1 = (limitScale - 1) * x0.ofLp 1 := by
    simp [baselineLimit]
    ring
  have hRS0 : (limitScale • x0 - x0).ofLp 0 = (limitScale - 1) * x0.ofLp 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hRS1 : (limitScale • x0 - x0).ofLp 1 = (limitScale - 1) * x0.ofLp 1 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hBL0, hBL1, hRS0, hRS1, norm_zero, zero_pow two_ne_zero, zero_add]
  simp_rw [Real.norm_eq_abs, sq_abs]
  linarith

end ExperimentalBenchmark

end Papers.arxiv_2302_01217

end
