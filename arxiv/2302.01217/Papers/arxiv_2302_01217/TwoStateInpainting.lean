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

public import Papers.arxiv_2302_01217.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Two-State DDPM Generative Modeling and RePaint$^+$ Convergence (`arXiv:2302.01217v1`)

This module formalizes the theoretical results for exact two-state Denoising Diffusion
Probabilistic Models (DDPMs) and the RePaint$^+$ image inpainting algorithm from Sections
3.2.1–3.2.2 and Appendices A.1–A.2 of Rout, Parulekar, Caramanis, and Shakkottai
(`arXiv:2302.01217v1`):

1. **Two-State DDPM Generative Modeling (Section 3.2.1, Theorem 3 & Appendix A.1)**:
   - Closed-form expected MMSE training objective `twoStateLoss` and its exact quadratic
     decomposition around $\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$.
   - Woodbury normal-equation identity `twoState_woodbury_normal_equation` showing that
     $((1 - \beta)\mathbf{A}\mathbf{A}^T + \beta \mathbf{I}_d)^{-1}
     (\sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T) = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$.
   - Proof that $\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ is the unique
     global minimizer of the two-state DDPM training objective (`twoStateLoss_ge_optimal`,
     `twoStateLoss_eq_optimal_iff`), and that renormalization by $1/\sqrt{1 - \beta}$ recovers
     the exact subspace distribution $q(\overrightarrow{\mathbf{x}_0})$ with zero total variation
     distance (`twoState_renormalized_reverse_law_eq`, `twoState_renormalized_tvDist_eq_zero`,
     `theorem3_twoState_generative_modeling`).
2. **Exact-Generator Image Inpainting via RePaint$^+$ (Section 3.2.2, Theorem 4 & Appendix A.2)**:
   - Closed-form $r$-step geometric series expansion `repaintPlusTwoState_eq_geom_sum` and error
     formula `repaintPlusTwoState_eq_pow_add_dataSample`.
   - Contraction error bound `norm_repaintPlusTwoState_sub_le`:
     $\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
     \lambda_{\max}^r \frac{\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
     \overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}}$.
   - Exact sample recovery in the limit `tendsto_repaintPlusTwoState`
     ($\lim_{r \to \infty} \overleftarrow{\mathbf{x}_0^r} = \overrightarrow{\mathbf{x}_0}$),
     explicit logarithmic iteration complexity bound `repaintPlusTwoState_le_eps_of_log_bound`,
     and full Theorem 4 existence guarantee `exists_repaintPlusTwoState_le_eps`.
   - Comparison between aligned RePaint$^+$ (which fixes $\overrightarrow{\mathbf{x}_0}$ for every
     mask), baseline RePaint (`baselineRepaint_exact_on_full_observation`, zero bias when all
     coordinates are observed), and unaligned `RePaint+RevSDE`
     (`repaintPlusRevSDE_bias_on_full_observation`, which suffers a multiplicative attenuation bias
     $\sqrt{1 - \beta}$ even when $\mathbf{m} = \mathbf{0}$).

## Main declarations

* `Papers.arxiv_2302_01217.twoStateLoss`
* `Papers.arxiv_2302_01217.twoStateExpectedLoss`
* `Papers.arxiv_2302_01217.twoState_woodbury_normal_equation`
* `Papers.arxiv_2302_01217.twoStateLoss_sub_optimal`
* `Papers.arxiv_2302_01217.twoStateLoss_ge_optimal`
* `Papers.arxiv_2302_01217.twoStateLoss_eq_optimal_iff`
* `Papers.arxiv_2302_01217.twoStateExpectedLoss_ge_optimal`
* `Papers.arxiv_2302_01217.twoStateExpectedLoss_eq_optimal_iff`
* `Papers.arxiv_2302_01217.twoState_renormalized_latent_law_eq`
* `Papers.arxiv_2302_01217.twoState_renormalized_reverse_law_eq`
* `Papers.arxiv_2302_01217.twoState_renormalized_reverse_bind_eq`
* `Papers.arxiv_2302_01217.twoState_renormalized_tvDist_eq_zero`
* `Papers.arxiv_2302_01217.theorem3_twoState_generative_modeling`
* `Papers.arxiv_2302_01217.repaintPlusTwoState_eq_geom_sum`
* `Papers.arxiv_2302_01217.repaintPlusTwoState_eq_pow_add_dataSample`
* `Papers.arxiv_2302_01217.norm_repaintPlusTwoState_sub_le`
* `Papers.arxiv_2302_01217.tendsto_repaintPlusTwoState`
* `Papers.arxiv_2302_01217.repaintPlusTwoState_le_eps_of_log_bound`
* `Papers.arxiv_2302_01217.exists_repaintPlusTwoState_le_eps`
* `Papers.arxiv_2302_01217.baselineRepaint_exact_on_full_observation`
* `Papers.arxiv_2302_01217.repaintPlusRevSDE_bias_on_full_observation`

## Source correspondence

* Section 3.2.1 (`subsec:gen-model`), Theorem 3 (`thm:gen-d-dim`) & Appendix A.1
  (`subsec:prf-gen-d-dim`, Equations `eq:lem-obj-d-dim`, `eq:lem-obj-d-dim-1`,
  `eq:lem-obj-d-dim-2`): `twoStateLoss`, `twoStateExpectedLoss`,
  `twoState_woodbury_normal_equation`, `twoStateLoss_sub_optimal`, `twoStateLoss_ge_optimal`,
  `twoStateLoss_eq_optimal_iff`, `twoStateExpectedLoss_ge_optimal`,
  `twoStateExpectedLoss_eq_optimal_iff`, `twoState_renormalized_latent_law_eq`,
  `twoState_renormalized_reverse_law_eq`, `twoState_renormalized_reverse_bind_eq`,
  `twoState_renormalized_tvDist_eq_zero`, `theorem3_twoState_generative_modeling`.
* Section 3.2.2 (`subsec:image-inpainting`), Theorem 4 (`thm:inp-d-dim`), Appendix A.2
  (`subsec:prf-inp-d-dim`, Equations `eq:thm-inp-d-dim-1`, `eq:thm-inp-d-dim-2`), &
  Algorithm 2 (`alg:repaint-inference-special`): `repaintPlusTwoState_eq_geom_sum`,
  `repaintPlusTwoState_eq_pow_add_dataSample`, `norm_repaintPlusTwoState_sub_le`,
  `tendsto_repaintPlusTwoState`, `repaintPlusTwoState_le_eps_of_log_bound`,
  `exists_repaintPlusTwoState_le_eps`, `baselineRepaint_exact_on_full_observation`,
  `repaintPlusRevSDE_bias_on_full_observation`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2302_01217

/-! ### Section 3.2.1 & Appendix A.1: Two-State Generative Modeling -/

section TwoStateGenerativeModeling

variable {d k : ℕ}

/-- The expected two-state DDPM MMSE training objective
$\mathcal{L}(\boldsymbol{\theta}) =
\mathbb{E}_{\overrightarrow{\mathbf{x}_0}, \overrightarrow{\boldsymbol{\epsilon}}}
[\|\overrightarrow{\mathbf{x}_0} - \boldsymbol{\theta}(\sqrt{1 - \beta}\overrightarrow{\mathbf{x}_0}
+ \sqrt{\beta}\overrightarrow{\boldsymbol{\epsilon}})\|^2] =
\mathrm{Tr}((\mathbf{I}_d - \sqrt{1 - \beta}\boldsymbol{\theta})\mathbf{A}\mathbf{A}^T
(\mathbf{I}_d - \sqrt{1 - \beta}\boldsymbol{\theta})^T +
\beta \boldsymbol{\theta}\boldsymbol{\theta}^T)$ for a linear denoiser
$\mu_{\boldsymbol{\theta}}(\overrightarrow{\mathbf{x}_1}) =
\boldsymbol{\theta}\overrightarrow{\mathbf{x}_1}$. -/
noncomputable def twoStateLoss (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (θ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ) * (A * Aᵀ) *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ)ᵀ +
    β • (θ * θᵀ)).trace

lemma twoStateLoss_def (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateLoss A β θ =
      (((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ) * (A * Aᵀ) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ)ᵀ +
        β • (θ * θᵀ)).trace := rfl

/-- Second-moment identity for the standard Gaussian measure on `EuclideanSpace ℝ (Fin n)`:
$\mathbb{E}_{\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_n)}
[\langle \mathbf{x}, \mathbf{z} \rangle \langle \mathbf{y}, \mathbf{z} \rangle] =
\langle \mathbf{x}, \mathbf{y} \rangle$. -/
theorem integral_inner_mul_inner_stdGaussian {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∫ z, ⟪x, z⟫ * ⟪y, z⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = ⟪x, y⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    IsGaussian.memLp_two_id x y
  simpa [id_eq, covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] using h.symm

/-- Coordinatewise unit-covariance identity
$\mathbb{E}_{\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_n)}[z_i z_j] =
(\mathbf{I}_n)_{i, j}$ for the standard Gaussian measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_eval_mul_eval_stdGaussian {n : ℕ} (i j : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z.ofLp i * z.ofLp j
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have h_inner : ∀ (l : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      z.ofLp l = ⟪EuclideanSpace.single l (1 : ℝ), z⟫ := by
    intro l z
    simp [PiLp.inner_apply]
  simp_rw [h_inner i, h_inner j, integral_inner_mul_inner_stdGaussian]
  simp [PiLp.inner_apply, Matrix.one_apply]

/-- Matrix outer-product expectation identity
$\mathbb{E}_{\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_n)}
[(\mathbf{M}\mathbf{z})_i (\mathbf{N}\mathbf{z})_j] = (\mathbf{M}\mathbf{N}^T)_{i, j}$. -/
theorem integral_matVecMul_mul_matVecMul_stdGaussian {n : ℕ}
    (M N : Matrix (Fin d) (Fin n) ℝ) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin n),
      (matVecMul M z).ofLp i * (matVecMul N z).ofLp j
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = (M * Nᵀ) i j := by
  have h_row : ∀ (B : Matrix (Fin d) (Fin n) ℝ) (l : Fin d)
      (z : EuclideanSpace ℝ (Fin n)),
      (matVecMul B z).ofLp l = ⟪toLp 2 (B l), z⟫ := by
    intro B l z
    simp only [matVecMul_apply, mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp_rw [h_row M i, h_row N j, integral_inner_mul_inner_stdGaussian]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Expected squared Euclidean norm of a linear transformation of a standard Gaussian random
vector: $\mathbb{E}_{\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_n)}
[\|\mathbf{M}\mathbf{z}\|^2] = \mathrm{Tr}(\mathbf{M}\mathbf{M}^T)$. -/
theorem integral_norm_sq_matVecMul_stdGaussian {n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖matVecMul M z‖ ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = (M * Mᵀ).trace := by
  have h_norm : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖matVecMul M z‖ ^ 2 =
        ∑ i : Fin d, (matVecMul M z).ofLp i * (matVecMul M z).ofLp i := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp_rw [h_norm]
  rw [integral_finsetSum]
  · simp_rw [integral_matVecMul_mul_matVecMul_stdGaussian]
    rfl
  · intro i _
    have h_row : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (matVecMul M z).ofLp i * (matVecMul M z).ofLp i) =
        fun z ↦ (⟪toLp 2 (M i), z⟫) ^ 2 := by
      ext z
      have hz : (matVecMul M z).ofLp i = ⟪toLp 2 (M i), z⟫ := by
        simp only [matVecMul_apply, mulVec, dotProduct, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hz, sq]
    rw [h_row]
    exact (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (toLp 2 (M i)))
      2 (by simp)).integrable_sq

/-- Expected squared Euclidean norm of an affine Gaussian combination
$\mathbb{E}_{\mathbf{z}_1, \mathbf{z}_2}
[\|\mathbf{M}_1 \mathbf{z}_1 + \mathbf{M}_2 \mathbf{z}_2 + \mathbf{c}\|^2] =
\mathrm{Tr}(\mathbf{M}_1 \mathbf{M}_1^T) +
\mathrm{Tr}(\mathbf{M}_2 \mathbf{M}_2^T) + \|\mathbf{c}\|^2$
for independent standard Gaussian vectors
$(\mathbf{z}_1, \mathbf{z}_2) \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_{n_1}) \times
\mathcal{N}(\mathbf{0}, \mathbf{I}_{n_2})$. -/
theorem integral_norm_sq_matVecMul_add_stdGaussian_prod {n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin d) (Fin n₁) ℝ) (M₂ : Matrix (Fin d) (Fin n₂) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∫ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      ‖matVecMul M₁ p.1 + matVecMul M₂ p.2 + c‖ ^ 2
        ∂((stdGaussian (EuclideanSpace ℝ (Fin n₁))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin n₂)))) =
      (M₁ * M₁ᵀ).trace + (M₂ * M₂ᵀ).trace + ‖c‖ ^ 2 := by
  set μ₁ := stdGaussian (EuclideanSpace ℝ (Fin n₁))
  set μ₂ := stdGaussian (EuclideanSpace ℝ (Fin n₂))
  have hL₁ : MemLp (fun z₁ : EuclideanSpace ℝ (Fin n₁) ↦ matVecMul M₁ z₁) 2 μ₁ := by
    change MemLp (fun z₁ ↦ matCLM M₁ z₁) 2 μ₁
    exact (matCLM M₁).comp_memLp' IsGaussian.memLp_two_id
  have hL₂ : MemLp (fun z₂ : EuclideanSpace ℝ (Fin n₂) ↦ matVecMul M₂ z₂) 2 μ₂ := by
    change MemLp (fun z₂ ↦ matCLM M₂ z₂) 2 μ₂
    exact (matCLM M₂).comp_memLp' IsGaussian.memLp_two_id
  have hP₁ : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      matVecMul M₁ p.1) 2 (μ₁.prod μ₂) := hL₁.comp_fst μ₂
  have hP₂ : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      matVecMul M₂ p.2) 2 (μ₁.prod μ₂) := hL₂.comp_snd μ₁
  have hIntSq₁ : Integrable (fun z₁ : EuclideanSpace ℝ (Fin n₁) ↦ ‖matVecMul M₁ z₁‖ ^ 2) μ₁ :=
    (memLp_two_iff_integrable_sq_norm hL₁.aestronglyMeasurable).mp hL₁
  have hIntSq₂ : Integrable (fun z₂ : EuclideanSpace ℝ (Fin n₂) ↦ ‖matVecMul M₂ z₂‖ ^ 2) μ₂ :=
    (memLp_two_iff_integrable_sq_norm hL₂.aestronglyMeasurable).mp hL₂
  have hIntProd₁ : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      ‖matVecMul M₁ p.1‖ ^ 2) (μ₁.prod μ₂) :=
    (memLp_two_iff_integrable_sq_norm hP₁.aestronglyMeasurable).mp hP₁
  have hIntProd₂ : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      ‖matVecMul M₂ p.2‖ ^ 2) (μ₁.prod μ₂) :=
    (memLp_two_iff_integrable_sq_norm hP₂.aestronglyMeasurable).mp hP₂
  have hAES₁ : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ matVecMul M₁ p.1)
      (μ₁.prod μ₂) :=
    hP₁.aestronglyMeasurable
  have hAES₂ : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ matVecMul M₂ p.2)
      (μ₁.prod μ₂) :=
    hP₂.aestronglyMeasurable
  have hInnInt : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫) (μ₁.prod μ₂) := by
    have hProd : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖matVecMul M₁ p.1‖ * ‖matVecMul M₂ p.2‖) (μ₁.prod μ₂) :=
      hP₁.norm.integrable_mul hP₂.norm
    refine hProd.mono' (AEStronglyMeasurable.inner (𝕜 := ℝ) hAES₁ hAES₂)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (matVecMul M₁ p.1) (matVecMul M₂ p.2)
  have hIntCross₁₂ : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫) (μ₁.prod μ₂) :=
    hInnInt.const_mul 2
  have hIntLin₁ : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      matVecMul M₁ p.1) (μ₁.prod μ₂) :=
    hP₁.integrable one_le_two
  have hIntLin₂ : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      matVecMul M₂ p.2) (μ₁.prod μ₂) :=
    hP₂.integrable one_le_two
  have hIntCrossC : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      2 * ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫) (μ₁.prod μ₂) :=
    ((hIntLin₁.add hIntLin₂).inner_const c).const_mul 2
  have hZero₁ : ∫ z₁ : EuclideanSpace ℝ (Fin n₁), matVecMul M₁ z₁ ∂μ₁ = 0 := by
    change ∫ z₁, matCLM M₁ z₁ ∂μ₁ = 0
    rw [(matCLM M₁).integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian,
      map_zero]
  have hZero₂ : ∫ z₂ : EuclideanSpace ℝ (Fin n₂), matVecMul M₂ z₂ ∂μ₂ = 0 := by
    change ∫ z₂, matCLM M₂ z₂ ∂μ₂ = 0
    rw [(matCLM M₂).integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian,
      map_zero]
  have hExp :
      (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖matVecMul M₁ p.1 + matVecMul M₂ p.2 + c‖ ^ 2) =
      (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ((‖matVecMul M₁ p.1‖ ^ 2 + 2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫ +
          ‖matVecMul M₂ p.2‖ ^ 2) +
          2 * ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫) + ‖c‖ ^ 2) := by
    ext p
    rw [norm_add_sq_real, norm_add_sq_real]
  rw [hExp]
  rw [MeasureTheory.integral_add
      (f := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        (‖matVecMul M₁ p.1‖ ^ 2 + 2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫ +
          ‖matVecMul M₂ p.2‖ ^ 2) +
          2 * ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫)
      (g := fun _ ↦ ‖c‖ ^ 2)
      (((hIntProd₁.add hIntCross₁₂).add hIntProd₂).add hIntCrossC) (integrable_const _)]
  rw [MeasureTheory.integral_add
      (f := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖matVecMul M₁ p.1‖ ^ 2 + 2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫ +
          ‖matVecMul M₂ p.2‖ ^ 2)
      (g := fun p ↦ 2 * ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫)
      ((hIntProd₁.add hIntCross₁₂).add hIntProd₂) hIntCrossC]
  rw [MeasureTheory.integral_add
      (f := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖matVecMul M₁ p.1‖ ^ 2 + 2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫)
      (g := fun p ↦ ‖matVecMul M₂ p.2‖ ^ 2)
      (hIntProd₁.add hIntCross₁₂) hIntProd₂]
  rw [MeasureTheory.integral_add
      (f := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ ‖matVecMul M₁ p.1‖ ^ 2)
      (g := fun p ↦ 2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫)
      hIntProd₁ hIntCross₁₂]
  have hTerm₁ : ∫ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      ‖matVecMul M₁ p.1‖ ^ 2 ∂(μ₁.prod μ₂) = (M₁ * M₁ᵀ).trace := by
    rw [integral_fun_fst (fun z₁ ↦ ‖matVecMul M₁ z₁‖ ^ 2), probReal_univ, one_smul,
      integral_norm_sq_matVecMul_stdGaussian]
  have hTerm₂ : ∫ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      ‖matVecMul M₂ p.2‖ ^ 2 ∂(μ₁.prod μ₂) = (M₂ * M₂ᵀ).trace := by
    rw [integral_fun_snd (fun z₂ ↦ ‖matVecMul M₂ z₂‖ ^ 2), probReal_univ, one_smul,
      integral_norm_sq_matVecMul_stdGaussian]
  have hCross₁₂Val : ∫ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      2 * ⟪matVecMul M₁ p.1, matVecMul M₂ p.2⟫ ∂(μ₁.prod μ₂) = 0 := by
    rw [integral_const_mul, integral_prod _ hInnInt]
    have hInner0 : ∀ z₁ : EuclideanSpace ℝ (Fin n₁),
        ∫ z₂ : EuclideanSpace ℝ (Fin n₂), ⟪matVecMul M₁ z₁, matVecMul M₂ z₂⟫ ∂μ₂ = 0 := by
      intro z₁
      rw [integral_inner (hL₂.integrable one_le_two), hZero₂, inner_zero_right]
    rw [integral_congr_ae (Eventually.of_forall hInner0), integral_zero, mul_zero]
  have hCrossCVal : ∫ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      2 * ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫ ∂(μ₁.prod μ₂) = 0 := by
    rw [integral_const_mul]
    have hSwap : (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ⟪matVecMul M₁ p.1 + matVecMul M₂ p.2, c⟫) =
        fun p ↦ innerSL ℝ c (matVecMul M₁ p.1 + matVecMul M₂ p.2) := by
      ext p
      rw [innerSL_apply_apply, real_inner_comm]
    rw [hSwap, (innerSL ℝ c).integral_comp_comm
        (φ := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          matVecMul M₁ p.1 + matVecMul M₂ p.2) (hIntLin₁.add hIntLin₂),
      MeasureTheory.integral_add
        (f := fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ matVecMul M₁ p.1)
        (g := fun p ↦ matVecMul M₂ p.2) hIntLin₁ hIntLin₂,
      integral_fun_fst (fun z₁ ↦ matVecMul M₁ z₁),
      integral_fun_snd (fun z₂ ↦ matVecMul M₂ z₂),
      hZero₁, hZero₂, smul_zero, smul_zero, add_zero, map_zero, mul_zero]
  rw [hTerm₁, hTerm₂, hCross₁₂Val, hCrossCVal, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  ring

/-- Expected two-state DDPM training loss defined directly as the joint Bochner integral over the
latent Gaussian $\mathbf{z}_0 \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_k)$ (so
$\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0 \sim q$) and forward Gaussian noise
$\overrightarrow{\boldsymbol{\epsilon}} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$:
$\mathbb{E}_{\mathbf{z}_0, \overrightarrow{\boldsymbol{\epsilon}}}
[\|\overrightarrow{\mathbf{x}_0} - \boldsymbol{\theta}(\sqrt{1 - \beta}\overrightarrow{\mathbf{x}_0}
+ \sqrt{\beta}\overrightarrow{\boldsymbol{\epsilon}})\|^2]$. -/
noncomputable def twoStateExpectedLoss (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (θ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d),
    ‖dataSample A p.1 -
      matVecMul θ (forwardStepSample β (dataSample A p.1) p.2)‖ ^ 2
    ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))))

/-- Equivalence between `twoStateExpectedLoss` and the posterior-mean MMSE objective of
Theorem 3 (`thm:gen-d-dim`) using `posteriorMean (fun _ ↦ β) 1` when $\beta \ne 0$. -/
theorem twoStateExpectedLoss_eq_posteriorMean_integral (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℝ} (hβ : β ≠ 0) (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateExpectedLoss A β θ =
      ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d),
        ‖posteriorMean (fun _ ↦ β) 1
            (forwardMarginalSample (fun _ ↦ β) 1 (dataSample A p.1) p.2)
            (dataSample A p.1) -
          matVecMul θ (forwardMarginalSample (fun _ ↦ β) 1 (dataSample A p.1) p.2)‖ ^ 2
        ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  simp_rw [forwardMarginalSample_one, posteriorMean_one (fun _ ↦ β) hβ, twoStateExpectedLoss]

/-- For $\beta \ge 0$, the joint Gaussian integral objective `twoStateExpectedLoss A β θ`
evaluates to the closed-form matrix trace loss `twoStateLoss A β θ`. -/
theorem twoStateExpectedLoss_eq_twoStateLoss (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateExpectedLoss A β θ = twoStateLoss A β θ := by
  have hIntegrand :
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦
        ‖dataSample A p.1 -
          matVecMul θ (forwardStepSample β (dataSample A p.1) p.2)‖ ^ 2) =
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) ↦
        ‖matVecMul (((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ) * A) p.1 +
          matVecMul (-(Real.sqrt β • θ)) p.2 + 0‖ ^ 2) := by
    ext p
    rw [forwardStepSample_def, dataSample_def, matVecMul_add, matVecMul_smul, matVecMul_smul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_matVecMul, neg_matVecMul,
      smul_matVecMul, smul_matVecMul, matVecMul_mul, add_zero]
    congr 1
    rw [sub_eq_add_neg, neg_add]
    abel_nf
  rw [twoStateExpectedLoss, hIntegrand, integral_norm_sq_matVecMul_add_stdGaussian_prod,
    norm_zero, sq, mul_zero, add_zero, twoStateLoss, ← trace_add]
  congr 1
  rw [transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc A Aᵀ ((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ)ᵀ,
    ← Matrix.mul_assoc ((1 : Matrix (Fin d) (Fin d) ℝ) - Real.sqrt (1 - β) • θ) (A * Aᵀ),
    transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hβ]

/-- The forward state covariance matrix
$\mathbb{E}[\overrightarrow{\mathbf{x}_1}\overrightarrow{\mathbf{x}_1}^T] =
(1 - \beta)\mathbf{A}\mathbf{A}^T + \beta \mathbf{I}_d$ in the two-state diffusion model. -/
def twoStateForwardCov (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - β) • (A * Aᵀ) + β • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- The Woodbury inverse matrix
$\beta^{-1}(\mathbf{I}_d - (1 - \beta)\mathbf{A}\mathbf{A}^T)$ of `twoStateForwardCov A β` under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$. -/
noncomputable def twoStateForwardCovInv (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  β⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℝ) - (1 - β) • (A * Aᵀ))

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\beta \ne 0$, `twoStateForwardCovInv A β`
is the two-sided matrix inverse of `twoStateForwardCov A β`. -/
theorem twoStateForwardCov_mul_inv {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β ≠ 0) :
    twoStateForwardCov A β * twoStateForwardCovInv A β = 1 ∧
      twoStateForwardCovInv A β * twoStateForwardCov A β = 1 := by
  have hc : 1 - (1 - β) ≠ 0 := by simpa using hβ
  have h1 := hA.woodbury_mul_inv (c := 1 - β) hc
  have h2 := hA.inv_mul_woodbury (c := 1 - β) hc
  simp only [sub_sub_cancel] at h1 h2
  exact ⟨h1, h2⟩

/-- Closed-form Woodbury normal-equation solution for two-state DDPM training: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\beta \ne 0$, multiplying the inverse covariance
$\beta^{-1}(\mathbf{I}_d - (1 - \beta)\mathbf{A}\mathbf{A}^T)$ by the cross-covariance
$\sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ yields
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$. -/
theorem twoState_woodbury_normal_equation {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β ≠ 0) :
    twoStateForwardCovInv A β * (Real.sqrt (1 - β) • (A * Aᵀ)) =
      optimalTwoStateWeights A β := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  rw [twoStateForwardCovInv, optimalTwoStateWeights_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hP, smul_comm]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  calc
    β⁻¹ * ((A * Aᵀ) i j - (1 - β) * (A * Aᵀ) i j)
      = β⁻¹ * (β * (A * Aᵀ) i j) := by ring
    _ = (β⁻¹ * β) * (A * Aᵀ) i j := by ring
    _ = (A * Aᵀ) i j := by rw [inv_mul_cancel₀ hβ, one_mul]

/-- The optimal weight matrix $\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$
satisfies the normal equation
$\boldsymbol{\theta}^*((1 - \beta)\mathbf{A}\mathbf{A}^T + \beta \mathbf{I}_d) =
\sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$. -/
theorem optimalTwoStateWeights_mul_forwardCov {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (β : ℝ) :
    optimalTwoStateWeights A β * twoStateForwardCov A β =
      Real.sqrt (1 - β) • (A * Aᵀ) := by
  have hP : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  rw [optimalTwoStateWeights_def, twoStateForwardCov, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hP]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Trace of $M M^T$ equals the sum of squared entries $\sum_{i, j} (M_{i, j})^2$. -/
private lemma trace_mul_transpose_eq_sum_sq (M : Matrix (Fin d) (Fin k) ℝ) :
    (M * Mᵀ).trace = ∑ i : Fin d, ∑ j : Fin k, (M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma trace_mul_transpose_nonneg (M : Matrix (Fin d) (Fin k) ℝ) :
    0 ≤ (M * Mᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  positivity

lemma trace_mul_transpose_eq_zero_iff (M : Matrix (Fin d) (Fin k) ℝ) :
    (M * Mᵀ).trace = 0 ↔ M = 0 := by
  rw [trace_mul_transpose_eq_sum_sq]
  constructor
  · intro h
    have h_inner : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∑ j : Fin k, (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).mp h
    ext i j
    have hij : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg (M i j')).mp
        (h_inner i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

/-- Exact quadratic decomposition of the two-state DDPM training objective around the optimal
weights $\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\beta \le 1$,
$\mathcal{L}(\boldsymbol{\theta}) - \mathcal{L}(\boldsymbol{\theta}^*) =
(1 - \beta)\mathrm{Tr}((\boldsymbol{\theta} - \boldsymbol{\theta}^*)\mathbf{A}
((\boldsymbol{\theta} - \boldsymbol{\theta}^*)\mathbf{A})^T) +
\beta \mathrm{Tr}((\boldsymbol{\theta} - \boldsymbol{\theta}^*)
(\boldsymbol{\theta} - \boldsymbol{\theta}^*)^T)$. -/
theorem twoStateLoss_sub_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β ≤ 1)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateLoss A β θ - twoStateLoss A β (optimalTwoStateWeights A β) =
      (1 - β) * (((θ - optimalTwoStateWeights A β) * A) *
          ((θ - optimalTwoStateWeights A β) * A)ᵀ).trace +
        β * ((θ - optimalTwoStateWeights A β) *
          (θ - optimalTwoStateWeights A β)ᵀ).trace := by
  set P := A * Aᵀ
  set s := Real.sqrt (1 - β)
  set Δ := θ - optimalTwoStateWeights A β
  have hs2 : s * s = 1 - β := Real.mul_self_sqrt (sub_nonneg.mpr hβ)
  have hP_symm : Pᵀ = P := by simp [P, transpose_mul]
  have hP_idem : P * P = P := hA.mul_transpose_mul_self
  have hθ : θ = s • P + Δ := by
    simp [Δ, optimalTwoStateWeights_def, P, s]
  have hOptFactor :
      ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P)) * P = β • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, smul_smul, hs2, Matrix.smul_mul, hP_idem]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hOptFactorT :
      P * ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P))ᵀ = β • P := by
    rw [transpose_sub, transpose_one, transpose_smul, transpose_smul, hP_symm,
      Matrix.mul_sub, Matrix.mul_one, smul_smul, hs2, Matrix.mul_smul, hP_idem]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P)) * P *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P))ᵀ = β ^ 2 • P := by
    rw [hOptFactor, Matrix.smul_mul, hOptFactorT, smul_smul, sq]
  have h2 : (s • P) * (s • P)ᵀ = (1 - β) • P := by
    rw [transpose_smul, hP_symm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, hP_idem]
  have hOpt : twoStateLoss A β (optimalTwoStateWeights A β) = β * P.trace := by
    rw [twoStateLoss, optimalTwoStateWeights_def]
    change (((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P)) * P *
        ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P))ᵀ +
      β • ((s • P) * (s • P)ᵀ)).trace = β * P.trace
    rw [h1, h2, smul_smul, ← add_smul, trace_smul, smul_eq_mul]
    ring
  have h3L : ((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ) * P = β • P - s • (Δ * P) := by
    rw [hθ, smul_add, ← sub_sub, Matrix.sub_mul, hOptFactor, Matrix.smul_mul]
  have h3R : ((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ)ᵀ =
      ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P))ᵀ - s • Δᵀ := by
    rw [hθ, smul_add, ← sub_sub, transpose_sub, transpose_smul]
  have hΔPOpt :
      (Δ * P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - s • (s • P))ᵀ = β • (Δ * P) := by
    rw [Matrix.mul_assoc, hOptFactorT, Matrix.mul_smul]
  have h3 : ((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ) * P *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ)ᵀ =
      β ^ 2 • P - (β * s) • (P * Δᵀ + Δ * P) + (1 - β) • (Δ * P * Δᵀ) := by
    rw [h3L, h3R, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      hOptFactorT, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hΔPOpt,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul, hs2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h4 : θ * θᵀ = (1 - β) • P + s • (P * Δᵀ + Δ * P) + Δ * Δᵀ := by
    rw [hθ, transpose_add, transpose_smul, hP_symm]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hP_idem]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      s * (s * P i j + (Δ * P) i j) + (s * (P * Δᵀ) i j + (Δ * Δᵀ) i j)
        = (s * s) * P i j + s * ((P * Δᵀ) i j + (Δ * P) i j) + (Δ * Δᵀ) i j := by ring
      _ = (1 - β) * P i j + s * ((P * Δᵀ) i j + (Δ * P) i j) + (Δ * Δᵀ) i j := by rw [hs2]
  have h5 : (Δ * A) * (Δ * A)ᵀ = Δ * P * Δᵀ := by
    dsimp [P]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A Aᵀ Δᵀ,
      ← Matrix.mul_assoc Δ (A * Aᵀ) Δᵀ]
  rw [twoStateLoss]
  change (((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ) * P *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - s • θ)ᵀ + β • (θ * θᵀ)).trace -
    twoStateLoss A β (optimalTwoStateWeights A β) =
    (1 - β) * ((Δ * A) * (Δ * A)ᵀ).trace + β * (Δ * Δᵀ).trace
  rw [hOpt, h3, h4, h5]
  simp only [smul_add, smul_smul, trace_add, trace_sub, trace_smul, smul_eq_mul]
  ring

/-- For $0 \le \beta \le 1$ and $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the closed-form solution
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ minimizes the two-state DDPM
training objective $\mathcal{L}(\boldsymbol{\theta})$. -/
theorem twoStateLoss_ge_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateLoss A β (optimalTwoStateWeights A β) ≤ twoStateLoss A β θ := by
  rw [← sub_nonneg, twoStateLoss_sub_optimal hA hβ1 θ]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h2 : 0 ≤ (((θ - optimalTwoStateWeights A β) * A) *
      ((θ - optimalTwoStateWeights A β) * A)ᵀ).trace :=
    trace_mul_transpose_nonneg _
  have h3 : 0 ≤ ((θ - optimalTwoStateWeights A β) *
      (θ - optimalTwoStateWeights A β)ᵀ).trace :=
    trace_mul_transpose_nonneg _
  positivity

/-- For $0 < \beta \le 1$ and $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$,
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ is the **unique** global
minimizer of the two-state DDPM training objective $\mathcal{L}(\boldsymbol{\theta})$. -/
theorem twoStateLoss_eq_optimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateLoss A β θ = twoStateLoss A β (optimalTwoStateWeights A β) ↔
      θ = optimalTwoStateWeights A β := by
  rw [← sub_eq_zero, twoStateLoss_sub_optimal hA hβ1 θ]
  constructor
  · intro h
    have h1 : 0 ≤ (1 - β) * (((θ - optimalTwoStateWeights A β) * A) *
        ((θ - optimalTwoStateWeights A β) * A)ᵀ).trace :=
      mul_nonneg (sub_nonneg.mpr hβ1) (trace_mul_transpose_nonneg _)
    have h2 : 0 ≤ ((θ - optimalTwoStateWeights A β) *
        (θ - optimalTwoStateWeights A β)ᵀ).trace :=
      trace_mul_transpose_nonneg _
    have h3 : ((θ - optimalTwoStateWeights A β) *
        (θ - optimalTwoStateWeights A β)ᵀ).trace = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((trace_mul_transpose_eq_zero_iff _).mp h3)
  · rintro rfl
    simp

/-- For $0 \le \beta \le 1$ and $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the closed-form solution
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ minimizes the joint Gaussian
integral training objective `twoStateExpectedLoss A β θ`. -/
theorem twoStateExpectedLoss_ge_optimal {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateExpectedLoss A β (optimalTwoStateWeights A β) ≤ twoStateExpectedLoss A β θ := by
  rw [twoStateExpectedLoss_eq_twoStateLoss A hβ0, twoStateExpectedLoss_eq_twoStateLoss A hβ0]
  exact twoStateLoss_ge_optimal hA hβ0 hβ1 θ

/-- For $0 < \beta \le 1$ and $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$,
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ is the **unique** global
minimizer of the joint Gaussian integral training objective `twoStateExpectedLoss A β θ`. -/
theorem twoStateExpectedLoss_eq_optimal_iff {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (θ : Matrix (Fin d) (Fin d) ℝ) :
    twoStateExpectedLoss A β θ = twoStateExpectedLoss A β (optimalTwoStateWeights A β) ↔
      θ = optimalTwoStateWeights A β := by
  rw [twoStateExpectedLoss_eq_twoStateLoss A hβ0.le,
    twoStateExpectedLoss_eq_twoStateLoss A hβ0.le]
  exact twoStateLoss_eq_optimal_iff hA hβ0 hβ1 θ

/-- For $\overleftarrow{\mathbf{x}_1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ and
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the projected latent vector
$\mathbf{A}^T \overleftarrow{\mathbf{x}_1}$ is distributed according to the standard Gaussian
$\mathcal{N}(\mathbf{0}, \mathbf{I}_k)$ on `EuclideanSpace ℝ (Fin k)` (hence unbiased with zero
mean and identity covariance $\mathbf{I}_k$). -/
theorem twoState_renormalized_latent_law_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (matCLM Aᵀ) =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  apply IsGaussian.ext
  · simp [id_eq, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      covarianceBilin_stdGaussian, innerSL_apply_apply, innerSL_apply_apply]
    have hAdj : ∀ u : EuclideanSpace ℝ (Fin k),
        (ContinuousLinearMap.adjoint (matCLM Aᵀ)) u = matVecMul A u := by
      intro u
      apply ext_inner_left ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right, matCLM_apply, inner_matVecMul_left,
        transpose_transpose]
    rw [hAdj x, hAdj y, inner_matVecMul_left, matVecMul_mul, hA.transpose_mul_self,
      one_matVecMul]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\beta < 1$, the renormalized two-state
reverse process output
$\overleftarrow{\mathbf{x}_0} = \frac{1}{\sqrt{1 - \beta}}\boldsymbol{\theta}^*
\overleftarrow{\mathbf{x}_1} = \mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_1}$ initialized at
$\overleftarrow{\mathbf{x}_1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ has the exact target
data distribution $q(\overrightarrow{\mathbf{x}_0}) = \mathrm{dataDistribution}\ \mathbf{A}$. -/
theorem twoState_renormalized_reverse_law_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β < 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (matCLM ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β)) =
      dataDistribution A := by
  rw [inv_sqrt_smul_optimalTwoStateWeights A hβ, dataDistribution_def,
    ← twoState_renormalized_latent_law_eq hA,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x i
  simp [matVecMul_mul]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\beta < 1$, the total variation distance
between the renormalized two-state reverse distribution and the true data distribution
$q(\overrightarrow{\mathbf{x}_0})$ is zero. -/
theorem twoState_renormalized_tvDist_eq_zero {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β < 1) :
    tvDist
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (matCLM ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β)))
      (dataDistribution A) = 0 := by
  rw [twoState_renormalized_reverse_law_eq hA hβ, tvDist_self]

/-- Marginalizing the degenerate aligned reverse transition kernel `reverseTransitionMeasure` over
$\overleftarrow{\mathbf{x}_1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ equals the pushforward
data distribution `dataDistribution A` with zero total variation distance. -/
theorem twoState_renormalized_reverse_bind_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ : β < 1) :
    let μ_rev : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d) :=
      fun x₁ _ ↦ matVecMul ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β) x₁
    (stdGaussian (EuclideanSpace ℝ (Fin d))).bind
        (reverseTransitionMeasure μ_rev (fun _ _ ↦ 0) 1) =
      dataDistribution A := by
  dsimp only
  set f := matCLM ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β)
  have hKernel :
      reverseTransitionMeasure (fun x₁ _ ↦ matVecMul ((Real.sqrt (1 - β))⁻¹ •
          optimalTwoStateWeights A β) x₁) (fun _ _ ↦ 0) 1 =
        fun x₁ ↦ Measure.dirac (f x₁) := by
    funext x₁
    rw [reverseTransitionMeasure_def, multivariateGaussian_zero_eq_dirac]
    rfl
  rw [hKernel]
  have hfMeas : Measurable (fun x₁ : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (f x₁)) :=
    Measure.measurable_dirac.comp f.continuous.measurable
  rw [← twoState_renormalized_reverse_law_eq hA hβ]
  ext s hs
  rw [Measure.bind_apply hs hfMeas.aemeasurable, Measure.map_apply f.continuous.measurable hs]
  have hInd :
      (fun x₁ : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (f x₁) s) =
        (f ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin d) → ENNReal) := by
    funext x₁
    by_cases hx : f x₁ ∈ s <;> simp [Measure.dirac_apply' _ hs, hx]
  rw [hInd, lintegral_indicator_one (hs.preimage f.continuous.measurable)]

/-- Theorem 3 (`thm:gen-d-dim`): under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and fixed
variance $0 < \beta < 1$, the two-state population objective `twoStateExpectedLoss` equals the
posterior-mean MMSE objective, attains its unique global minimum at
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$, and renormalizing by
$1 / \sqrt{1 - \beta}$ yields an unbiased identity-covariance latent projection
$\mathbf{A}^T \overleftarrow{\mathbf{x}_1} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_k)$ and
recovers the exact subspace distribution $q(\overrightarrow{\mathbf{x}_0})$ (both as pushforward
and `reverseTransitionMeasure` bind) with zero total variation distance. -/
theorem theorem3_twoState_generative_modeling {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ θ : Matrix (Fin d) (Fin d) ℝ,
      twoStateExpectedLoss A β θ =
        ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d),
          ‖posteriorMean (fun _ ↦ β) 1
              (forwardMarginalSample (fun _ ↦ β) 1 (dataSample A p.1) p.2)
              (dataSample A p.1) -
            matVecMul θ (forwardMarginalSample (fun _ ↦ β) 1 (dataSample A p.1) p.2)‖ ^ 2
          ∂((stdGaussian (EuclideanSpace ℝ (Fin k))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d))))) ∧
    (∀ θ : Matrix (Fin d) (Fin d) ℝ,
      twoStateExpectedLoss A β (optimalTwoStateWeights A β) ≤
        twoStateExpectedLoss A β θ) ∧
    (∀ θ : Matrix (Fin d) (Fin d) ℝ,
      twoStateExpectedLoss A β θ = twoStateExpectedLoss A β (optimalTwoStateWeights A β) ↔
        θ = optimalTwoStateWeights A β) ∧
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (matCLM Aᵀ) =
      stdGaussian (EuclideanSpace ℝ (Fin k))) ∧
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (matCLM ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β)) =
      dataDistribution A) ∧
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).bind
        (reverseTransitionMeasure
          (fun x₁ _ ↦ matVecMul ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β) x₁)
          (fun _ _ ↦ 0) 1) =
      dataDistribution A) ∧
    (tvDist
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (matCLM ((Real.sqrt (1 - β))⁻¹ • optimalTwoStateWeights A β)))
      (dataDistribution A) = 0) := by
  refine ⟨fun θ ↦ twoStateExpectedLoss_eq_posteriorMean_integral A hβ0.ne' θ,
    twoStateExpectedLoss_ge_optimal hA hβ0.le hβ1.le,
    twoStateExpectedLoss_eq_optimal_iff hA hβ0 hβ1.le,
    twoState_renormalized_latent_law_eq hA,
    twoState_renormalized_reverse_law_eq hA hβ1,
    twoState_renormalized_reverse_bind_eq hA hβ1,
    twoState_renormalized_tvDist_eq_zero hA hβ1⟩

end TwoStateGenerativeModeling

/-! ### Section 3.2.2 & Appendix A.2: Image Inpainting using RePaint$^+$ -/

section TwoStateInpainting

variable {d k : ℕ}

private lemma matrix_mul_geom_sum_add_one (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    M * (∑ i ∈ Finset.range r, M ^ i) + 1 = ∑ i ∈ Finset.range (r + 1), M ^ i := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' M i).symm

/-- General geometric series expansion of $r$ steps of `repaintPlusIter W m x0True xInit`:
$\overleftarrow{\mathbf{x}_0^r} = (\mathbf{W}\mathbf{D}(\mathbf{m}))^r \mathbf{x}_{\mathrm{init}} +
(\sum_{i=0}^{r-1} (\mathbf{W}\mathbf{D}(\mathbf{m}))^i)
(\mathbf{W}\mathbf{D}(\mathbf{1} - \mathbf{m})\overrightarrow{\mathbf{x}_0})$. -/
theorem repaintPlusIter_eq_geom_sum (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ)
    (x0True xInit : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusIter W m x0True xInit r =
      matVecMul ((W * maskDiag m) ^ r) xInit +
        matVecMul (∑ i ∈ Finset.range r, (W * maskDiag m) ^ i)
          (matVecMul (W * maskDiag (complMask m)) x0True) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repaintPlusIter_succ, repaintPlusStep_def, ih, matVecMul_add, matVecMul_mul,
      matVecMul_mul, ← pow_succ', add_assoc]
    congr 1
    rw [← matrix_mul_geom_sum_add_one (W * maskDiag m) r, add_matVecMul, one_matVecMul]

/-- Exact geometric series expansion of the two-state RePaint$^+$ iterate
$\overleftarrow{\mathbf{x}_0^r}$ after $r$ resampling rounds (Equation `eq:thm-inp-d-dim-1`). -/
theorem repaintPlusTwoState_eq_geom_sum (A : Matrix (Fin d) (Fin k) ℝ) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusTwoState A m (dataSample A z0) x1Rev r =
      matVecMul ((A * Aᵀ * maskDiag m) ^ r) (matVecMul (A * Aᵀ) x1Rev) +
        matVecMul (∑ i ∈ Finset.range r, (A * Aᵀ * maskDiag m) ^ i)
          (matVecMul (A * Aᵀ * maskDiag (complMask m)) (dataSample A z0)) :=
  repaintPlusIter_eq_geom_sum (A * Aᵀ) m (dataSample A z0) (matVecMul (A * Aᵀ) x1Rev) r

/-- Single-step error contraction identity for two-state RePaint$^+$ under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$: for any $\overrightarrow{\mathbf{x}_0} =
\mathbf{A}\mathbf{z}_0$,
$\overleftarrow{\mathbf{x}_0^{r+1}} - \overrightarrow{\mathbf{x}_0} =
(\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))
(\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0})$. -/
lemma repaintPlusTwoState_succ_sub_dataSample {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusTwoState A m (dataSample A z0) x1Rev (r + 1) - dataSample A z0 =
      matVecMul (A * Aᵀ * maskDiag m)
        (repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0) := by
  have hFixed : matVecMul (A * Aᵀ) (dataSample A z0) = dataSample A z0 :=
    hA.matVecMul_projMatrix_matVecMul z0
  calc
    repaintPlusTwoState A m (dataSample A z0) x1Rev (r + 1) - dataSample A z0
      = matVecMul (A * Aᵀ)
          (inpaintCombine m (repaintPlusTwoState A m (dataSample A z0) x1Rev r)
            (dataSample A z0)) -
        matVecMul (A * Aᵀ) (dataSample A z0) := by
        rw [repaintPlusTwoState_succ, hFixed]
    _ = matVecMul (A * Aᵀ)
          (inpaintCombine m (repaintPlusTwoState A m (dataSample A z0) x1Rev r)
            (dataSample A z0) - dataSample A z0) := by
        rw [← matVecMul_sub]
    _ = matVecMul (A * Aᵀ * maskDiag m)
          (repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0) := by
        rw [inpaintCombine_sub_right, matVecMul_mul]

/-- Closed-form representation of the $r$-step RePaint$^+$ difference
$\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0} =
(\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))^r
(\mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_1} - \mathbf{A}\mathbf{z}_0)$ under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$. -/
theorem repaintPlusTwoState_sub_dataSample {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0 =
      matVecMul ((A * Aᵀ * maskDiag m) ^ r)
        (matVecMul (A * Aᵀ) x1Rev - dataSample A z0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repaintPlusTwoState_succ_sub_dataSample hA, ih, matVecMul_mul, ← pow_succ']

/-- Exact closed-form expression for the $r$-step RePaint$^+$ output
$\overleftarrow{\mathbf{x}_0^r} = (\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m}))^r
(\mathbf{A}\mathbf{A}^T \overleftarrow{\mathbf{x}_1} - \mathbf{A}\mathbf{z}_0) +
\mathbf{A}\mathbf{z}_0$ (Equation `eq:thm-inp-d-dim-2`). -/
theorem repaintPlusTwoState_eq_pow_add_dataSample {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (m : Fin d → ℝ)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    repaintPlusTwoState A m (dataSample A z0) x1Rev r =
      matVecMul ((A * Aᵀ * maskDiag m) ^ r)
        (matVecMul (A * Aᵀ) x1Rev - dataSample A z0) + dataSample A z0 := by
  rw [← repaintPlusTwoState_sub_dataSample hA, sub_add_cancel]

/-- Two-state RePaint$^+$ linear convergence bound: under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$
and $\beta < 1$, for any mask $\mathbf{m}$, true sample
$\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$, and initialization
$\overleftarrow{\mathbf{x}_1}$, the reconstruction error after $r$ resampling rounds satisfies
$\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
\lambda_{\max}^r \frac{\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}}$. -/
theorem norm_repaintPlusTwoState_sub_le {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (m : Fin d → ℝ) {β : ℝ} (hβ : β < 1)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ‖repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
      (maskSpectralNorm A m) ^ r *
        (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
          Real.sqrt (1 - β)) := by
  rw [repaintPlusTwoState_sub_dataSample hA]
  have hFixed : matVecMul (A * Aᵀ) (dataSample A z0) = dataSample A z0 :=
    hA.matVecMul_projMatrix_matVecMul z0
  have hDiff : matVecMul (A * Aᵀ) x1Rev - dataSample A z0 =
      matVecMul (A * Aᵀ) (x1Rev - dataSample A z0) := by
    rw [matVecMul_sub, hFixed]
  rw [hDiff]
  calc
    ‖matVecMul ((A * Aᵀ * maskDiag m) ^ r)
        (matVecMul (A * Aᵀ) (x1Rev - dataSample A z0))‖
      ≤ ‖A * Aᵀ * maskDiag m‖ ^ r *
          ‖matVecMul (A * Aᵀ) (x1Rev - dataSample A z0)‖ :=
        norm_matVecMul_pow_le (A * Aᵀ * maskDiag m) r _
    _ ≤ (maskSpectralNorm A m) ^ r *
          (‖A * Aᵀ‖ * ‖x1Rev - dataSample A z0‖) := by
        rw [maskSpectralNorm_def]
        gcongr
        exact norm_matVecMul_le (A * Aᵀ) (x1Rev - dataSample A z0)
    _ = (maskSpectralNorm A m) ^ r *
          (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
            Real.sqrt (1 - β)) := by
        rw [← norm_optimalTwoStateWeights_div_sqrt A hβ, div_mul_eq_mul_div]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$ and $\lambda_{\max} =
\|\mathbf{A}\mathbf{A}^T \mathbf{D}(\mathbf{m})\| < 1$, two-state RePaint$^+$ converges to the
exact underlying sample $\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$ as the number of
resampling steps $r \to \infty$. -/
theorem tendsto_repaintPlusTwoState {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {m : Fin d → ℝ} (hm : IsValidInpaintingMask A m)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ repaintPlusTwoState A m (dataSample A z0) x1Rev r)
      atTop (nhds (dataSample A z0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun r ↦ norm_nonneg _)
    (fun r ↦ norm_repaintPlusTwoState_sub_le hA m (β := 0) zero_lt_one z0 x1Rev r) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (maskSpectralNorm_nonneg A m) hm.spectralNorm_lt_one).mul_const
    (‖optimalTwoStateWeights A 0‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - 0))

/-- Explicit logarithmic iteration complexity guarantee for two-state RePaint$^+$: if
$0 < \lambda_{\max} < 1$, $\beta < 1$, $\epsilon > 0$, and the number of resampling steps $r$
satisfies
$\frac{\log(\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\| / (\epsilon \sqrt{1 - \beta}))}{\log(1 / \lambda_{\max})} \le r$,
then
$\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
\lambda_{\max}^r \frac{\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}} \le \epsilon$. -/
theorem repaintPlusTwoState_le_eps_of_log_bound {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {m : Fin d → ℝ} (hm : IsValidInpaintingMask A m)
    (hlam0 : 0 < maskSpectralNorm A m) {β : ℝ} (hβ : β < 1) {ε : ℝ} (hε : 0 < ε)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) {r : ℕ}
    (hr : Real.log (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
            (ε * Real.sqrt (1 - β))) /
          Real.log (1 / maskSpectralNorm A m) ≤ r) :
    ‖repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤ ε := by
  refine (norm_repaintPlusTwoState_sub_le hA m hβ z0 x1Rev r).trans ?_
  set C := ‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)
  set lam := maskSpectralNorm A m
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    exact hε.le
  · have hlam1 : lam < 1 := hm.spectralNorm_lt_one
    have hinv_gt_one : 1 < 1 / lam := one_lt_one_div hlam0 hlam1
    have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos hinv_gt_one
    have h_ratio :
        ‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
          (ε * Real.sqrt (1 - β)) = C / ε := by
      dsimp [C]
      ring
    rw [h_ratio] at hr
    have hlog_le : Real.log (C / ε) ≤ (r : ℝ) * Real.log (1 / lam) :=
      (div_le_iff₀ hlog_pos).mp hr
    have h_rlog : (r : ℝ) * Real.log (1 / lam) = Real.log ((1 / lam) ^ r) := by
      rw [Real.log_pow]
    rw [h_rlog] at hlog_le
    have h_div_le : C / ε ≤ (1 / lam) ^ r :=
      (Real.log_le_log_iff (div_pos hC_pos hε) (pow_pos (one_div_pos.mpr hlam0) r)).mp hlog_le
    rw [one_div, inv_pow] at h_div_le
    have hlamr_pos : 0 < lam ^ r := pow_pos hlam0 r
    have hC_le : C ≤ (lam ^ r)⁻¹ * ε := (div_le_iff₀ hε).mp h_div_le
    calc
      lam ^ r * C ≤ lam ^ r * ((lam ^ r)⁻¹ * ε) :=
        mul_le_mul_of_nonneg_left hC_le hlamr_pos.le
      _ = ε * (lam ^ r * (lam ^ r)⁻¹) := by ring
      _ = ε := by rw [mul_inv_cancel₀ hlamr_pos.ne', mul_one]

/-- Theorem 4 (`thm:inp-d-dim`, existence & explicit logarithmic iteration complexity bound):
under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, `IsValidInpaintingMask A m`, $\beta < 1$, and
$\epsilon > 0$, for every latent sample $\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$
and initialization $\overleftarrow{\mathbf{x}_1}$, there exists $r_0 \in \mathbb{N}$ bounded by
$\max\bigl(0, \frac{\log(\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\| / (\epsilon \sqrt{1 - \beta}))}{\log(1 / \lambda_{\max})}\bigr) + 1$
such that for all $r \ge r_0$,
$\|\overleftarrow{\mathbf{x}_0^r} - \overrightarrow{\mathbf{x}_0}\| \le
\lambda_{\max}^r \frac{\|\boldsymbol{\theta}^*\|\|\overleftarrow{\mathbf{x}_1} -
\overrightarrow{\mathbf{x}_0}\|}{\sqrt{1 - \beta}} \le \epsilon$. -/
theorem exists_repaintPlusTwoState_le_eps {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {m : Fin d → ℝ} (hm : IsValidInpaintingMask A m)
    {β : ℝ} (hβ : β < 1) {ε : ℝ} (hε : 0 < ε)
    (z0 : EuclideanSpace ℝ (Fin k)) (x1Rev : EuclideanSpace ℝ (Fin d)) :
    ∃ r₀ : ℕ,
      (r₀ : ℝ) ≤ max 0
        (Real.log (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
            (ε * Real.sqrt (1 - β))) /
          Real.log (1 / maskSpectralNorm A m)) + 1 ∧
      ∀ r ≥ r₀,
        ‖repaintPlusTwoState A m (dataSample A z0) x1Rev r - dataSample A z0‖ ≤
          (maskSpectralNorm A m) ^ r *
            (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
              Real.sqrt (1 - β)) ∧
        (maskSpectralNorm A m) ^ r *
          (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
            Real.sqrt (1 - β)) ≤ ε := by
  set lam := maskSpectralNorm A m
  set C := ‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ / Real.sqrt (1 - β)
  have hlam_nonneg : 0 ≤ lam := maskSpectralNorm_nonneg A m
  have hlam_lt : lam < 1 := hm.spectralNorm_lt_one
  have hC_nonneg : 0 ≤ C := by
    have hSqrt : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
    dsimp [C]
    positivity
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · refine ⟨1, ?_, fun r hr ↦ ?_⟩
    · have hLog0 : Real.log (1 / lam) = 0 := by rw [← hlam0, div_zero, Real.log_zero]
      rw [hLog0, div_zero, max_self]
      norm_num
    · refine ⟨norm_repaintPlusTwoState_sub_le hA m hβ z0 x1Rev r, ?_⟩
      have hrNe : r ≠ 0 := by omega
      rw [← hlam0, zero_pow hrNe, zero_mul]
      exact hε.le
  · set bound := Real.log (‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
      (ε * Real.sqrt (1 - β))) / Real.log (1 / lam)
    refine ⟨Nat.ceil (max 0 bound), ?_, fun r hr ↦ ?_⟩
    · exact (Nat.ceil_lt_add_one (le_max_left 0 bound)).le
    · refine ⟨norm_repaintPlusTwoState_sub_le hA m hβ z0 x1Rev r, ?_⟩
      rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
      · rw [← hC0, mul_zero]
        exact hε.le
      · have hBound_le : bound ≤ r :=
          (le_max_right 0 bound).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hr))
        have hinv_gt_one : 1 < 1 / lam := one_lt_one_div hlam_pos hlam_lt
        have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos hinv_gt_one
        have h_ratio :
            ‖optimalTwoStateWeights A β‖ * ‖x1Rev - dataSample A z0‖ /
              (ε * Real.sqrt (1 - β)) = C / ε := by
          dsimp [C]
          ring
        have hlog_le : Real.log (C / ε) ≤ (r : ℝ) * Real.log (1 / lam) := by
          rw [← h_ratio]
          exact (div_le_iff₀ hlog_pos).mp hBound_le
        have h_rlog : (r : ℝ) * Real.log (1 / lam) = Real.log ((1 / lam) ^ r) := by
          rw [Real.log_pow]
        rw [h_rlog] at hlog_le
        have h_div_le : C / ε ≤ (1 / lam) ^ r :=
          (Real.log_le_log_iff (div_pos hC_pos hε)
            (pow_pos (one_div_pos.mpr hlam_pos) r)).mp hlog_le
        rw [one_div, inv_pow] at h_div_le
        have hlamr_pos : 0 < lam ^ r := pow_pos hlam_pos r
        have hC_le : C ≤ (lam ^ r)⁻¹ * ε := (div_le_iff₀ hε).mp h_div_le
        calc
          lam ^ r * C ≤ lam ^ r * ((lam ^ r)⁻¹ * ε) :=
            mul_le_mul_of_nonneg_left hC_le hlamr_pos.le
          _ = ε * (lam ^ r * (lam ^ r)⁻¹) := by ring
          _ = ε := by rw [mul_inv_cancel₀ hlamr_pos.ne', mul_one]

/-- Every true data sample $\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$ is an exact
fixed point of `repaintPlusStep (A * Aᵀ) m (dataSample A z0)` for every mask $\mathbf{m}$. -/
theorem repaintPlusStep_fixed_point {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) (m : Fin d → ℝ) (z0 : EuclideanSpace ℝ (Fin k)) :
    repaintPlusStep (A * Aᵀ) m (dataSample A z0) (dataSample A z0) = dataSample A z0 := by
  rw [repaintPlusStep_def, dataSample_def, ← projMatrix_def, ← add_matVecMul, ← Matrix.mul_add,
    maskDiag_add_maskDiag_complMask, Matrix.mul_one, hA.matVecMul_projMatrix_matVecMul]

/-- When $\mathbf{m} = \mathbf{0}$ (all coordinates observed), baseline two-state RePaint
(`baselineRepaintTwoState`, terminating on `inpaintCombine`) recovers
$\overrightarrow{\mathbf{x}_0}$ with zero bias after any $r \ge 1$ rounds. -/
theorem baselineRepaint_exact_on_full_observation (A : Matrix (Fin d) (Fin k) ℝ) (β : ℝ)
    (x0True x1Rev : EuclideanSpace ℝ (Fin d)) {r : ℕ} (hr : 1 ≤ r) :
    baselineRepaintTwoState A β 0 x0True x1Rev r = x0True := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [baselineRepaintTwoState_succ, inpaintCombine_def, maskDiag_zero, zero_matVecMul,
    zero_add, maskDiag_complMask, maskDiag_zero, sub_zero, one_matVecMul]

/-- Under `RePaint+RevSDE` (`repaintPlusRevSDETwoState`, appending an unaligned reverse DDPM step
$\boldsymbol{\theta}^* = \sqrt{1 - \beta}\mathbf{A}\mathbf{A}^T$ without $1 / \sqrt{1 - \beta}$
alignment after `inpaintCombine`; `fig:repaint-sde`, Section B.2 lines 3435–3445), any true data
sample $\overrightarrow{\mathbf{x}_0} = \mathbf{A}\mathbf{z}_0$ is attenuated to
$\sqrt{1 - \beta}\overrightarrow{\mathbf{x}_0} \ne \overrightarrow{\mathbf{x}_0}$ even when
$\mathbf{m} = \mathbf{0}$, whenever $0 < \beta \le 1$ and $\mathbf{z}_0 \ne \mathbf{0}$. -/
theorem repaintPlusRevSDE_bias_on_full_observation {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {z0 : EuclideanSpace ℝ (Fin k)} (hz0 : z0 ≠ 0) (x1Rev : EuclideanSpace ℝ (Fin d))
    (r : ℕ) (hr : 1 ≤ r) :
    repaintPlusRevSDETwoState A β 0 (dataSample A z0) x1Rev r =
      Real.sqrt (1 - β) • dataSample A z0 ∧
    repaintPlusRevSDETwoState A β 0 (dataSample A z0) x1Rev r ≠ dataSample A z0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hStep :
      repaintPlusRevSDETwoState A β 0 (dataSample A z0) x1Rev (r' + 1) =
        Real.sqrt (1 - β) • dataSample A z0 := by
    simp only [repaintPlusRevSDETwoState_def, repaintPlusIter_succ, repaintPlusStep_def,
      optimalTwoStateWeights_def, dataSample_def, ← projMatrix_def]
    rw [Matrix.smul_mul, maskDiag_zero, Matrix.mul_zero, smul_zero, zero_matVecMul, zero_add,
      Matrix.smul_mul, maskDiag_complMask, maskDiag_zero, sub_zero, Matrix.mul_one, smul_matVecMul,
      matVecMul_mul, hA.projMatrix_mul_right]
  refine ⟨hStep, ?_⟩
  rw [hStep]
  intro hEq
  have hDataNe : dataSample A z0 ≠ 0 := by
    intro h0
    apply hz0
    have hnorm : ‖z0‖ = 0 := by
      rw [← hA.norm_matVecMul_eq z0, ← dataSample_def, h0, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hSqrtLt : Real.sqrt (1 - β) < 1 := by
    calc
      Real.sqrt (1 - β) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr hβ1) (by linarith)
      _ = 1 := Real.sqrt_one
  have hNormEq := congrArg (‖·‖) hEq
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hNormEq
  have hPos : 0 < ‖dataSample A z0‖ := norm_pos_iff.mpr hDataNe
  nlinarith

end TwoStateInpainting

end Papers.arxiv_2302_01217

end
