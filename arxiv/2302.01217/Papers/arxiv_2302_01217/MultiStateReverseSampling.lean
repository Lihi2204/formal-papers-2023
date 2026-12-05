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

public import Papers.arxiv_2302_01217.MultiStateIndepLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multi-State Reverse Sampling and Total Variation (`arXiv:2302.01217v1`)

This module formalizes Theorem 11 (`thm:gen-d-dim-t-states-sample`) and Appendix A.7
(`subsec:prf-thm-gen-d-dim-t-states-sample`) of Rout, Parulekar, Caramanis, and Shakkottai
(`arXiv:2302.01217v1`), together with general characteristic-function pushforward laws for
independent Gaussian noise combinations over `Measure.pi`:

1. **IID Gaussian Linear-Combination Laws (`map_pi_sum_matVecMul_stdGaussian`,
   `map_prod_pi_add_matVecMul_stdGaussian`, `map_prod_pi_pair_add_matVecMul_stdGaussian`)**:
   - Exact characteristic-function proofs identifying the distribution of finite affine
     combinations of independent standard Gaussians with `multivariateGaussian`.
2. **Aligned Drift/Dispersion Coefficients & Per-Step Covariance Identities**:
   - Drift coefficient `multiStateDriftCoeff` ($\omega_t = \frac{1}{\bar{\nu}\sqrt{2}^{1/T}}$) and
     dispersion coefficient `multiStateDispersionCoeff`
     ($\xi_t = \sqrt{\frac{2^{(t-1)/T}}{2\beta_t(T - 1)}}$).
   - Step-power cancellations `multiStateDriftCoeff_mul_pow` and
     `multiStateDispersion_step_weight_sq`, per-step dispersion covariance
     `multiStateDispersionTerm_cov` ($\frac{1}{2(T - 1)}\mathbf{A}\mathbf{A}^T$), and summed
     covariance `sum_multiStateDispersionTerm_cov` ($\frac{1}{2}\mathbf{A}\mathbf{A}^T$).
3. **Full $(T + 1)$-State Reverse Markov Process & Zero Total Variation (Theorem 11)**:
   - Step-by-step reverse Markov recursion `multiStateReverseStep`, `multiStateReverseDownward`,
     and `multiStateReverseProcess`, unrolled by `multiStateReverseProcess_eq_sum`.
   - Exact distributional equivalence `multiStateReverseProcessDistribution_eq_dataDistribution` and
     zero total variation distance `multiStateReverseProcess_tvDist_eq_zero`:
     $\mathrm{TV}(p_{\boldsymbol{\theta}^*}(\overleftarrow{\mathbf{x}_0}),
     q(\overrightarrow{\mathbf{x}_0})) = 0$, together with schedule positivity
     `multiStateBarNu_pos_of_beta`, unconditional Theorem 11 specializations
     (`multiStateReverseProcess_barNu_tvDist_eq_zero`), inductive `Measure.bind` reverse Markov
     kernel chain `multiStateReverseKernelMeasure` matching `multiStateReverseProcessDistribution`
     (`multiStateReverseKernelMeasure_eq_distribution`,
     `multiStateReverseKernelMeasure_barNu_tvDist_eq_zero`), and the combined latent
     representation (`multiStateReverseSample`, `multiStateReverseLatent_law_eq`,
     `multiStateReverse_tvDist_eq_zero`).

## Main declarations

* `Papers.arxiv_2302_01217.posSemidef_sum_mul_transpose_self`
* `Papers.arxiv_2302_01217.map_pi_sum_matVecMul_stdGaussian`
* `Papers.arxiv_2302_01217.map_prod_pi_add_matVecMul_stdGaussian`
* `Papers.arxiv_2302_01217.map_prod_pi_pair_add_matVecMul_stdGaussian`
* `Papers.arxiv_2302_01217.multiStateBarNu_pos_of_beta`
* `Papers.arxiv_2302_01217.multiStateDriftCoeff`
* `Papers.arxiv_2302_01217.multiStateDispersionCoeff`
* `Papers.arxiv_2302_01217.multiStateDispersionTerm_cov`
* `Papers.arxiv_2302_01217.sum_multiStateDispersionTerm_cov`
* `Papers.arxiv_2302_01217.multiStateReverseStep`
* `Papers.arxiv_2302_01217.multiStateReverseStepCov_posSemidef`
* `Papers.arxiv_2302_01217.multiStateReverseStep_law_eq`
* `Papers.arxiv_2302_01217.multiStateReverseStep_law_eq_of_pos`
* `Papers.arxiv_2302_01217.multiStateReverseDownward`
* `Papers.arxiv_2302_01217.multiStateReverseProcess`
* `Papers.arxiv_2302_01217.multiStateReverseProcess_eq_sum`
* `Papers.arxiv_2302_01217.multiStateReverseProcessDistribution`
* `Papers.arxiv_2302_01217.multiStateReverseProcessDistribution_eq_dataDistribution`
* `Papers.arxiv_2302_01217.multiStateReverseProcess_tvDist_eq_zero`
* `Papers.arxiv_2302_01217.multiStateReverseProcessDistribution_barNu_eq_dataDistribution`
* `Papers.arxiv_2302_01217.multiStateReverseProcess_barNu_tvDist_eq_zero`
* `Papers.arxiv_2302_01217.multiStateReverseKernelDownward`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure_eq_distribution`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure_eq_dataDistribution`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure_tvDist_eq_zero`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure_barNu_eq_dataDistribution`
* `Papers.arxiv_2302_01217.multiStateReverseKernelMeasure_barNu_tvDist_eq_zero`
* `Papers.arxiv_2302_01217.multiStateReverseLatent_law_eq`
* `Papers.arxiv_2302_01217.multiStateReverseDistribution_eq_dataDistribution`
* `Papers.arxiv_2302_01217.multiStateReverse_tvDist_eq_zero`

## Source correspondence

* Section 3.2.4 (`subsec:main-slow-jump`), Theorem 11 (`thm:gen-d-dim-t-states-sample`) &
  Appendix A.7 (`subsec:prf-thm-gen-d-dim-t-states-sample`, lines 2760–2907):
  `multiStateBarNu_pos_of_beta`, `multiStateDriftCoeff`, `multiStateDispersionCoeff`,
  `multiStateDriftCoeff_mul_pow`, `multiStateDispersion_step_weight_sq`,
  `multiStateDispersionTerm_cov`, `sum_multiStateDispersionTerm_cov`, `multiStateReverseStep`,
  `multiStateReverseStep_law_eq`, `multiStateReverseDownward`, `multiStateReverseProcess`,
  `multiStateReverseProcess_eq_sum`, `multiStateReverseProcessDistribution`,
  `multiStateReverseProcessDistribution_eq_dataDistribution`,
  `multiStateReverseProcess_tvDist_eq_zero`,
  `multiStateReverseProcessDistribution_barNu_eq_dataDistribution`,
  `multiStateReverseProcess_barNu_tvDist_eq_zero`, `multiStateReverseKernelDownward`,
  `multiStateReverseKernelMeasure`, `multiStateReverseKernelMeasure_eq_distribution`,
  `multiStateReverseKernelMeasure_eq_dataDistribution`,
  `multiStateReverseKernelMeasure_tvDist_eq_zero`,
  `multiStateReverseKernelMeasure_barNu_eq_dataDistribution`,
  `multiStateReverseKernelMeasure_barNu_tvDist_eq_zero`, `multiStateReverseSample`,
  `multiStateReverseLatent`, `multiStateReverseSample_eq_subspace`,
  `multiStateReverseLatent_law_eq`, `multiStateReverseDistribution_eq_dataDistribution`,
  `multiStateReverse_tvDist_eq_zero`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2302_01217

/-! ### Independent Gaussian Linear-Combination Pushforward Laws -/

section GaussianPiPushforward

/-- Any finite sum of Gram matrices $\sum_{i \in s} \mathbf{M}_i \mathbf{M}_i^T$ is positive
semidefinite. -/
lemma posSemidef_sum_mul_transpose_self {d n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin n) ℝ) :
    (∑ i ∈ s, M i * (M i)ᵀ).PosSemidef := by
  refine Matrix.posSemidef_sum s fun i _ ↦ ?_
  simpa using posSemidef_self_mul_conjTranspose (M i)

private lemma charFun_stdGaussian_matVecMul_integral {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ e : EuclideanSpace ℝ (Fin n),
      Complex.exp (⟪matVecMul M e, x⟫ * Complex.I)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      Complex.exp (-(x.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ x.ofLp)) / 2) := by
  have hInner :
      (fun e : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (⟪matVecMul M e, x⟫ * Complex.I)) =
      (fun e : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (⟪e, matVecMul Mᵀ x⟫ * Complex.I)) := by
    ext e
    rw [inner_matVecMul_left]
  rw [hInner]
  change charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) (matVecMul Mᵀ x) = _
  rw [charFun_stdGaussian, ← Complex.ofReal_pow, ← real_inner_self_eq_norm_sq,
    inner_matVecMul_left, matVecMul_mul, transpose_transpose, inner_matVecMul_right]

private lemma charFun_pi_sum_matVecMul_integral {d n m : ℕ}
    (M : Fin m → Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ε : Fin m → EuclideanSpace ℝ (Fin n),
      Complex.exp (⟪∑ i : Fin m, matVecMul (M i) (ε i), x⟫ * Complex.I)
        ∂(Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))))) =
      Complex.exp (-(x.ofLp ⬝ᵥ ((∑ i : Fin m, M i * (M i)ᵀ) *ᵥ x.ofLp)) / 2) := by
  have hExp :
      (fun ε : Fin m → EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (⟪∑ i : Fin m, matVecMul (M i) (ε i), x⟫ * Complex.I)) =
      (fun ε ↦ ∏ i : Fin m, Complex.exp (⟪matVecMul (M i) (ε i), x⟫ * Complex.I)) := by
    ext ε
    rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hExp, integral_fintype_prod_eq_prod
    (fun (i : Fin m) (e : EuclideanSpace ℝ (Fin n)) ↦
      Complex.exp (⟪matVecMul (M i) e, x⟫ * Complex.I))]
  have hProd :
      (∏ i : Fin m, ∫ e : EuclideanSpace ℝ (Fin n),
        Complex.exp (⟪matVecMul (M i) e, x⟫ * Complex.I)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      ∏ i : Fin m, Complex.exp (-(x.ofLp ⬝ᵥ ((M i * (M i)ᵀ) *ᵥ x.ofLp)) / 2) :=
    Finset.prod_congr rfl fun i _ ↦ charFun_stdGaussian_matVecMul_integral (M i) x
  rw [hProd, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Complex.ofReal_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]

/-- Pushforward of an i.i.d. product of standard Gaussians under a finite linear combination
$\boldsymbol{\varepsilon} \mapsto \sum_i \mathbf{M}_i \boldsymbol{\varepsilon}_i$ equals
$\mathcal{N}(\mathbf{0}, \sum_i \mathbf{M}_i \mathbf{M}_i^T)$. -/
theorem map_pi_sum_matVecMul_stdGaussian {d n m : ℕ}
    (M : Fin m → Matrix (Fin d) (Fin n) ℝ) :
    (Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun ε ↦ ∑ i : Fin m, matVecMul (M i) (ε i)) =
      multivariateGaussian 0 (∑ i : Fin m, M i * (M i)ᵀ) := by
  have hfMeas : Measurable
      (fun ε : Fin m → EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, matVecMul (M i) (ε i)) := by
    change Measurable (fun ε : Fin m → EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, matCLM (M i) (ε i))
    fun_prop
  have hS : (∑ i : Fin m, M i * (M i)ᵀ).PosSemidef :=
    posSemidef_sum_mul_transpose_self Finset.univ M
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_apply, integral_map hfMeas.aemeasurable (by fun_prop),
    charFun_pi_sum_matVecMul_integral M x, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- Pushforward of an independent prior vector and an i.i.d. noise family under an affine map
$(\mathbf{z}_0, \boldsymbol{\varepsilon}) \mapsto \boldsymbol{\mu}_0 + \mathbf{M}_0 \mathbf{z}_0 +
\sum_i \mathbf{M}_i \boldsymbol{\varepsilon}_i$ equals
$\mathcal{N}(\boldsymbol{\mu}_0, \mathbf{M}_0 \mathbf{M}_0^T + \sum_i \mathbf{M}_i
\mathbf{M}_i^T)$. -/
theorem map_prod_pi_add_matVecMul_stdGaussian {d n₀ n₁ m : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin d)) (M₀ : Matrix (Fin d) (Fin n₀) ℝ)
    (M : Fin m → Matrix (Fin d) (Fin n₁) ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).prod
        (Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n₁))))).map
        (fun p ↦ μ₀ + matVecMul M₀ p.1 + ∑ i : Fin m, matVecMul (M i) (p.2 i)) =
      multivariateGaussian μ₀ (M₀ * M₀ᵀ + ∑ i : Fin m, M i * (M i)ᵀ) := by
  set μ₀G := stdGaussian (EuclideanSpace ℝ (Fin n₀))
  set μPi := Measure.pi (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n₁)))
  set f : EuclideanSpace ℝ (Fin n₀) × (Fin m → EuclideanSpace ℝ (Fin n₁)) →
      EuclideanSpace ℝ (Fin d) :=
    fun p ↦ μ₀ + matVecMul M₀ p.1 + ∑ i : Fin m, matVecMul (M i) (p.2 i)
  have hfMeas : Measurable f := by
    change Measurable (fun p : EuclideanSpace ℝ (Fin n₀) × (Fin m → EuclideanSpace ℝ (Fin n₁)) ↦
      μ₀ + matCLM M₀ p.1 + ∑ i : Fin m, matCLM (M i) (p.2 i))
    fun_prop
  have hS : (M₀ * M₀ᵀ + ∑ i : Fin m, M i * (M i)ᵀ).PosSemidef :=
    (by simpa using posSemidef_self_mul_conjTranspose M₀ : (M₀ * M₀ᵀ).PosSemidef).add
      (posSemidef_sum_mul_transpose_self Finset.univ M)
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_apply, integral_map hfMeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS]
  have hSplit :
      (fun p : EuclideanSpace ℝ (Fin n₀) × (Fin m → EuclideanSpace ℝ (Fin n₁)) ↦
        Complex.exp (⟪f p, x⟫ * Complex.I)) =
      (fun p ↦ (Complex.exp (⟪μ₀, x⟫ * Complex.I) *
        Complex.exp (⟪matVecMul M₀ p.1, x⟫ * Complex.I)) *
        Complex.exp (⟪∑ i : Fin m, matVecMul (M i) (p.2 i), x⟫ * Complex.I)) := by
    ext p
    simp only [f, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hSplit, integral_prod_mul (μ := μ₀G) (ν := μPi)
      (fun z₀ ↦ Complex.exp (⟪μ₀, x⟫ * Complex.I) *
        Complex.exp (⟪matVecMul M₀ z₀, x⟫ * Complex.I))
      (fun ε ↦ Complex.exp (⟪∑ i : Fin m, matVecMul (M i) (ε i), x⟫ * Complex.I)),
    integral_const_mul, charFun_stdGaussian_matVecMul_integral M₀ x,
    charFun_pi_sum_matVecMul_integral M x, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [real_inner_comm x μ₀, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring

/-- Pushforward of an independent prior vector and two independent i.i.d. noise families under an
affine map
$(\mathbf{z}_0, (\boldsymbol{\varepsilon}_1, \boldsymbol{\varepsilon}_2)) \mapsto
\boldsymbol{\mu}_0 + \mathbf{M}_0 \mathbf{z}_0 +
\sum_i \mathbf{M}_1(i) \boldsymbol{\varepsilon}_1(i) +
\sum_j \mathbf{M}_2(j) \boldsymbol{\varepsilon}_2(j)$ equals
$\mathcal{N}(\boldsymbol{\mu}_0, \mathbf{M}_0 \mathbf{M}_0^T +
\sum_i \mathbf{M}_1(i)\mathbf{M}_1(i)^T + \sum_j \mathbf{M}_2(j)\mathbf{M}_2(j)^T)$. -/
theorem map_prod_pi_pair_add_matVecMul_stdGaussian {d n₀ n₁ n₂ m₁ m₂ : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin d)) (M₀ : Matrix (Fin d) (Fin n₀) ℝ)
    (M₁ : Fin m₁ → Matrix (Fin d) (Fin n₁) ℝ)
    (M₂ : Fin m₂ → Matrix (Fin d) (Fin n₂) ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).prod
        ((Measure.pi (fun _ : Fin m₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₁)))).prod
          (Measure.pi (fun _ : Fin m₂ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₂)))))).map
        (fun p ↦ μ₀ + matVecMul M₀ p.1 +
          ∑ i : Fin m₁, matVecMul (M₁ i) (p.2.1 i) +
          ∑ j : Fin m₂, matVecMul (M₂ j) (p.2.2 j)) =
      multivariateGaussian μ₀
        (M₀ * M₀ᵀ + ∑ i : Fin m₁, M₁ i * (M₁ i)ᵀ + ∑ j : Fin m₂, M₂ j * (M₂ j)ᵀ) := by
  set μ₀G := stdGaussian (EuclideanSpace ℝ (Fin n₀))
  set μPi₁ := Measure.pi (fun _ : Fin m₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₁)))
  set μPi₂ := Measure.pi (fun _ : Fin m₂ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₂)))
  set f : EuclideanSpace ℝ (Fin n₀) ×
      ((Fin m₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin m₂ → EuclideanSpace ℝ (Fin n₂))) →
      EuclideanSpace ℝ (Fin d) :=
    fun p ↦ μ₀ + matVecMul M₀ p.1 +
      ∑ i : Fin m₁, matVecMul (M₁ i) (p.2.1 i) +
      ∑ j : Fin m₂, matVecMul (M₂ j) (p.2.2 j)
  have hfMeas : Measurable f := by
    change Measurable (fun p : EuclideanSpace ℝ (Fin n₀) ×
        ((Fin m₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin m₂ → EuclideanSpace ℝ (Fin n₂))) ↦
      μ₀ + matCLM M₀ p.1 +
        ∑ i : Fin m₁, matCLM (M₁ i) (p.2.1 i) +
        ∑ j : Fin m₂, matCLM (M₂ j) (p.2.2 j))
    fun_prop
  have hS : (M₀ * M₀ᵀ + ∑ i : Fin m₁, M₁ i * (M₁ i)ᵀ +
      ∑ j : Fin m₂, M₂ j * (M₂ j)ᵀ).PosSemidef :=
    ((by simpa using posSemidef_self_mul_conjTranspose M₀ : (M₀ * M₀ᵀ).PosSemidef).add
      (posSemidef_sum_mul_transpose_self Finset.univ M₁)).add
      (posSemidef_sum_mul_transpose_self Finset.univ M₂)
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_apply, integral_map hfMeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS]
  have hSplit :
      (fun p : EuclideanSpace ℝ (Fin n₀) ×
          ((Fin m₁ → EuclideanSpace ℝ (Fin n₁)) × (Fin m₂ → EuclideanSpace ℝ (Fin n₂))) ↦
        Complex.exp (⟪f p, x⟫ * Complex.I)) =
      (fun p ↦ (Complex.exp (⟪μ₀, x⟫ * Complex.I) *
        Complex.exp (⟪matVecMul M₀ p.1, x⟫ * Complex.I)) *
        (Complex.exp (⟪∑ i : Fin m₁, matVecMul (M₁ i) (p.2.1 i), x⟫ * Complex.I) *
        Complex.exp (⟪∑ j : Fin m₂, matVecMul (M₂ j) (p.2.2 j), x⟫ * Complex.I))) := by
    ext p
    simp only [f, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [hSplit,
    integral_prod_mul (μ := μ₀G) (ν := μPi₁.prod μPi₂)
      (fun z₀ ↦ Complex.exp (⟪μ₀, x⟫ * Complex.I) *
        Complex.exp (⟪matVecMul M₀ z₀, x⟫ * Complex.I))
      (fun q ↦ Complex.exp (⟪∑ i : Fin m₁, matVecMul (M₁ i) (q.1 i), x⟫ * Complex.I) *
        Complex.exp (⟪∑ j : Fin m₂, matVecMul (M₂ j) (q.2 j), x⟫ * Complex.I)),
    integral_const_mul,
    integral_prod_mul (μ := μPi₁) (ν := μPi₂)
      (fun ε₁ ↦ Complex.exp (⟪∑ i : Fin m₁, matVecMul (M₁ i) (ε₁ i), x⟫ * Complex.I))
      (fun ε₂ ↦ Complex.exp (⟪∑ j : Fin m₂, matVecMul (M₂ j) (ε₂ j), x⟫ * Complex.I)),
    charFun_stdGaussian_matVecMul_integral M₀ x,
    charFun_pi_sum_matVecMul_integral M₁ x,
    charFun_pi_sum_matVecMul_integral M₂ x]
  simp_rw [← Complex.exp_add]
  congr 1
  rw [real_inner_comm x μ₀, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Complex.ofReal_add, Complex.ofReal_add]
  ring

end GaussianPiPushforward

/-! ### Section 3.2.4 & Appendix A.7: Multi-State Reverse Sampling and Total Variation -/

section MultiStateReverseSampling

variable {d k : ℕ}

/-- Drift alignment coefficient
$\omega_t = \omega := \frac{1}{\bar{\nu}\sqrt{2}^{1/T}}$ for the $(T + 1)$-state reverse Markov
process. -/
noncomputable def multiStateDriftCoeff (νBar : ℝ) (T : ℕ) : ℝ :=
  1 / (νBar * (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)))

lemma multiStateDriftCoeff_def (νBar : ℝ) (T : ℕ) :
    multiStateDriftCoeff νBar T = 1 / (νBar * (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ))) := rfl

/-- Dispersion alignment coefficient
$\xi_t := \sqrt{\frac{2^{(t-1)/T}}{2\beta_t(T - 1)}}$ at step $t$ of the $(T + 1)$-state reverse
Markov process. -/
noncomputable def multiStateDispersionCoeff (β : ℕ → ℝ) (T t : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) / (2 * β t * ((T : ℝ) - 1)))

lemma multiStateDispersionCoeff_def (β : ℕ → ℝ) (T t : ℕ) :
    multiStateDispersionCoeff β T t =
      Real.sqrt ((2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) / (2 * β t * ((T : ℝ) - 1))) := rfl

/-- Algebraic cancellation identity for the drift coefficient: for $\bar{\nu} \ne 0$ and
$T \ne 0$, $(\omega \bar{\nu})^T = 1 / \sqrt{2}$. -/
theorem multiStateDriftCoeff_mul_pow {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : T ≠ 0) :
    (multiStateDriftCoeff νBar T * νBar) ^ T = 1 / Real.sqrt 2 := by
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hDrift :
      multiStateDriftCoeff νBar T * νBar = 1 / (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)) := by
    rw [multiStateDriftCoeff]
    field_simp
  rw [hDrift, div_pow, one_pow,
    ← Real.rpow_natCast ((Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ))) T,
    ← Real.rpow_mul hSqrt2Pos.le, one_div_mul_cancel hTR, Real.rpow_one]

/-- Algebraic cancellation identity for each step-$t$ dispersion term ($2 \le t \le T$):
for $\bar{\nu} \ne 0$, $T \ge 2$, and $\beta_t > 0$,
$((\omega \bar{\nu})^{t-1} \xi_t \sqrt{\beta_t})^2 = \frac{1}{2(T - 1)}$. -/
theorem multiStateDispersion_step_weight_sq {νBar : ℝ} (hν : νBar ≠ 0)
    {β : ℕ → ℝ} {T t : ℕ} (hT : 2 ≤ T) (ht : 1 ≤ t) (hβt : 0 < β t) :
    ((multiStateDriftCoeff νBar T * νBar) ^ (t - 1) *
      multiStateDispersionCoeff β T t * Real.sqrt (β t)) ^ 2 =
      1 / (2 * ((T : ℝ) - 1)) := by
  have hTR : 0 < (T : ℝ) := by positivity
  have hTSub1 : 0 < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hDrift :
      multiStateDriftCoeff νBar T * νBar =
        1 / (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ)) := by
    rw [multiStateDriftCoeff]
    field_simp
  have htCast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht, Nat.cast_one]
  have hDriftPowSq :
      ((1 / (Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - 1)) ^ 2 =
        1 / (2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) := by
    rw [div_pow, one_pow,
      ← Real.rpow_natCast ((Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ))) (t - 1),
      ← Real.rpow_mul hSqrt2Pos.le, div_pow, one_pow,
      ← Real.rpow_natCast ((Real.sqrt 2) ^ ((1 : ℝ) / (T : ℝ) * ((t - 1 : ℕ) : ℝ))) 2,
      ← Real.rpow_mul hSqrt2Pos.le, htCast]
    have hExp : (1 : ℝ) / (T : ℝ) * ((t : ℝ) - 1) * ((2 : ℕ) : ℝ) =
        2 * (((t : ℝ) - 1) / (T : ℝ)) := by
      push_cast
      ring
    rw [hExp, Real.rpow_mul hSqrt2Pos.le, Real.rpow_two, Real.sq_sqrt zero_le_two]
  have hDispSq :
      (multiStateDispersionCoeff β T t) ^ 2 =
        (2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) / (2 * β t * ((T : ℝ) - 1)) := by
    rw [multiStateDispersionCoeff, Real.sq_sqrt]
    positivity
  have hBetaSq : (Real.sqrt (β t)) ^ 2 = β t := Real.sq_sqrt hβt.le
  rw [hDrift, mul_pow, mul_pow, hDriftPowSq, hDispSq, hBetaSq]
  have hPowNe : (2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hβNe : β t ≠ 0 := hβt.ne'
  have hTSubNe : (T : ℝ) - 1 ≠ 0 := hTSub1.ne'
  field_simp

/-- Covariance matrix of the $t$-th dispersion term
$(\prod_{s=1}^{t-1} (\omega_s \bar{\nu} \mathbf{A}\mathbf{A}^T))
\xi_t \sqrt{\beta_t} \overleftarrow{\boldsymbol{\epsilon}_t}$ for
$\overleftarrow{\boldsymbol{\epsilon}_t} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $T \ge 2$, $2 \le t \le T$, $\bar{\nu} \ne 0$, and
$\beta_t > 0$, each term has covariance $\frac{1}{2(T - 1)}\mathbf{A}\mathbf{A}^T$ (Appendix A.7,
lines 2788–2825). -/
theorem multiStateDispersionTerm_cov {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {νBar : ℝ} (hν : νBar ≠ 0)
    {β : ℕ → ℝ} {T t : ℕ} (hT : 2 ≤ T) (ht : 2 ≤ t) (hβt : 0 < β t)
    (i j : Fin d) :
    let M := ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) ^ (t - 1)
    let c := multiStateDispersionCoeff β T t * Real.sqrt (β t)
    ∫ ε : EuclideanSpace ℝ (Fin d),
      (matVecMul (c • M) ε).ofLp i * (matVecMul (c • M) ε).ofLp j
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ((1 / (2 * ((T : ℝ) - 1))) • (A * Aᵀ)) i j := by
  dsimp only
  rw [integral_matVecMul_mul_matVecMul_stdGaussian]
  have ht1 : 1 ≤ t := by omega
  have htSubNe : t - 1 ≠ 0 := by omega
  have hMPow :
      (((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) ^ (t - 1)) =
        ((multiStateDriftCoeff νBar T * νBar) ^ (t - 1)) • (A * Aᵀ) := by
    rw [smul_pow, ← projMatrix_def, hA.projMatrix_pow htSubNe]
  have hP_symm : (A * Aᵀ)ᵀ = A * Aᵀ := by simp [transpose_mul]
  have hP_idem : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  rw [hMPow, smul_smul, transpose_smul, hP_symm, Matrix.smul_mul, Matrix.mul_smul,
    hP_idem, smul_smul, ← sq]
  have hSq := multiStateDispersion_step_weight_sq hν hT ht1 hβt
  have hComm :
      (multiStateDispersionCoeff β T t * Real.sqrt (β t) *
        (multiStateDriftCoeff νBar T * νBar) ^ (t - 1)) ^ 2 =
      ((multiStateDriftCoeff νBar T * νBar) ^ (t - 1) *
        multiStateDispersionCoeff β T t * Real.sqrt (β t)) ^ 2 := by
    ring
  rw [hComm, hSq]

/-- Summing the $T - 1$ step dispersion covariances over $t \in \{2, \dots, T\}$ yields the total
reverse dispersion covariance $\bar{\Sigma} = \frac{1}{2}\mathbf{A}\mathbf{A}^T$ (Appendix A.7,
line 2826). -/
theorem sum_multiStateDispersionTerm_cov (A : Matrix (Fin d) (Fin k) ℝ)
    {T : ℕ} (hT : 2 ≤ T) :
    ∑ _s ∈ Finset.range (T - 1),
      ((1 / (2 * ((T : ℝ) - 1))) • (A * Aᵀ)) =
    ((1 : ℝ) / 2) • (A * Aᵀ) := by
  have hT1 : 1 ≤ T := by omega
  have hTSubNe : (T : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ (T - 1), smul_smul,
    Nat.cast_sub hT1, Nat.cast_one]
  congr 1
  field_simp

/-- Single reverse Markov transition step at time $t$ of the $(T + 1)$-state aligned DDPM
reverse process (`eq:reverse`, Appendix A.7):
$\overleftarrow{\mathbf{x}_{t-1}} =
(\omega \bar{\nu} \mathbf{A}\mathbf{A}^T)\overleftarrow{\mathbf{x}_t} +
\xi_t \sqrt{\beta_t} \overleftarrow{\boldsymbol{\epsilon}_t}$. -/
noncomputable def multiStateReverseStep (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T t : ℕ)
    (xNext εRev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) xNext +
    (multiStateDispersionCoeff β T t * Real.sqrt (β t)) • εRev

/-- Positive semidefiniteness of the squared step-$t$ reverse dispersion covariance matrix
$(\xi_t \sqrt{\beta_t})^2 \mathbf{I}_d$. -/
lemma multiStateReverseStepCov_posSemidef (β : ℕ → ℝ) (T t : ℕ) :
    (((multiStateDispersionCoeff β T t * Real.sqrt (β t)) ^ 2) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg _)

/-- Positive semidefiniteness of the step-$t$ reverse variance matrix
$\xi_t^2 \beta_t \mathbf{I}_d$ when $0 \le \beta_t$. -/
lemma multiStateReverseStepCov_posSemidef_of_nonneg (β : ℕ → ℝ) (T t : ℕ)
    (hβ : 0 ≤ β t) :
    ((multiStateDispersionCoeff β T t ^ 2 * β t) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (mul_nonneg (sq_nonneg _) hβ)

/-- Pushforward law of one aligned reverse Markov step `multiStateReverseStep` under
$\overleftarrow{\boldsymbol{\epsilon}_t} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ and
$0 \le \beta_t$: coincides with `reverseTransitionMeasure` with drift
$(\omega \bar{\nu} \mathbf{A}\mathbf{A}^T)\mathbf{x}$ and covariance
$\xi_t^2 \beta_t \mathbf{I}_d$. -/
theorem multiStateReverseStep_law_eq (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (νBar : ℝ) (T t : ℕ) (hβ : 0 ≤ β t)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (multiStateReverseStep A β νBar T t xNext) =
      reverseTransitionMeasure
        (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
        (fun _ s ↦ (multiStateDispersionCoeff β T s ^ 2 * β s) •
          (1 : Matrix (Fin d) (Fin d) ℝ))
        t xNext := by
  have hFun : multiStateReverseStep A β νBar T t xNext =
      fun εRev ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) xNext +
        (multiStateDispersionCoeff β T t * Real.sqrt (β t)) • εRev := rfl
  rw [hFun, map_add_smul_stdGaussian, mul_pow, Real.sq_sqrt hβ, reverseTransitionMeasure_def]

/-- Simplified reverse Markov kernel law for `multiStateReverseStep` when $T \ge 2$ and
$\beta_t > 0$: the step variance simplifies to
$\frac{2^{(t - 1)/T}}{2(T - 1)} \mathbf{I}_d$. -/
theorem multiStateReverseStep_law_eq_of_pos (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (νBar : ℝ) {T t : ℕ} (hT : 2 ≤ T) (hβt : 0 < β t)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (multiStateReverseStep A β νBar T t xNext) =
      reverseTransitionMeasure
        (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
        (fun _ s ↦ ((2 : ℝ) ^ (((s : ℝ) - 1) / (T : ℝ)) / (2 * ((T : ℝ) - 1))) •
          (1 : Matrix (Fin d) (Fin d) ℝ))
        t xNext := by
  rw [multiStateReverseStep_law_eq A νBar T t hβt.le xNext]
  have hTSub : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  have hDispSq : (multiStateDispersionCoeff β T t) ^ 2 =
      (2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) / (2 * β t * ((T : ℝ) - 1)) := by
    rw [multiStateDispersionCoeff, Real.sq_sqrt]
    positivity
  have hCoeff : multiStateDispersionCoeff β T t ^ 2 * β t =
      (2 : ℝ) ^ (((t : ℝ) - 1) / (T : ℝ)) / (2 * ((T : ℝ) - 1)) := by
    rw [hDispSq]
    have hβNe : β t ≠ 0 := hβt.ne'
    have hTSubNe : (T : ℝ) - 1 ≠ 0 := hTSub.ne'
    field_simp
  simp only [reverseTransitionMeasure_def, hCoeff]

/-- Downward state recursion $\overleftarrow{\mathbf{x}_{T - n}}$ after $n$ intermediate reverse
steps ($0 \le n \le T - 1$) initialized from $\overleftarrow{\mathbf{x}_T} = x_T$ with
noise sequence $\{\overleftarrow{\boldsymbol{\epsilon}_t}\}_{t=2}^T$. -/
noncomputable def multiStateReverseDownward (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) (xT : EuclideanSpace ℝ (Fin d))
    (εRev : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xT
  | n + 1 =>
      multiStateReverseStep A β νBar T (T - n)
        (multiStateReverseDownward A β νBar T xT εRev n) (εRev (T - n))

/-- The $(T + 1)$-state reverse Markov process sample $\overleftarrow{\mathbf{x}_0} =
(\omega \bar{\nu} \mathbf{A}\mathbf{A}^T) \overleftarrow{\mathbf{x}_1}$ obtained after
running all $T - 1$ intermediate noisy reverse steps from $\overleftarrow{\mathbf{x}_T}$
followed by the deterministic final step $t = 1$. -/
noncomputable def multiStateReverseProcess (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) (xT : EuclideanSpace ℝ (Fin d))
    (εRev : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
    (multiStateReverseDownward A β νBar T xT εRev (T - 1))

private lemma multiStateReverseDownward_unroll (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) (xT : EuclideanSpace ℝ (Fin d))
    (εRev : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : n ≤ T) :
    let M := (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)
    multiStateReverseDownward A β νBar T xT εRev n =
      matVecMul (M ^ n) xT +
        ∑ j ∈ Finset.range n,
          (multiStateDispersionCoeff β T (T - n + j + 1) *
              Real.sqrt (β (T - n + j + 1))) •
            matVecMul (M ^ j) (εRev (T - n + j + 1)) := by
  intro M
  induction n with
  | zero => simp [multiStateReverseDownward]
  | succ n ih =>
    have hnLt : n < T := by omega
    have hIdx : ∀ j : ℕ, T - (n + 1) + (j + 1) + 1 = T - n + j + 1 := by omega
    have hIdx0 : T - (n + 1) + 0 + 1 = T - n := by omega
    have ih' := ih (Nat.le_of_lt hnLt)
    rw [multiStateReverseDownward, multiStateReverseStep, ih']
    change matVecMul M (matVecMul (M ^ n) xT +
        ∑ j ∈ Finset.range n,
          (multiStateDispersionCoeff β T (T - n + j + 1) *
              Real.sqrt (β (T - n + j + 1))) •
            matVecMul (M ^ j) (εRev (T - n + j + 1))) +
        (multiStateDispersionCoeff β T (T - n) * Real.sqrt (β (T - n))) • εRev (T - n) =
      matVecMul (M ^ (n + 1)) xT +
        ∑ j ∈ Finset.range (n + 1),
          (multiStateDispersionCoeff β T (T - (n + 1) + j + 1) *
              Real.sqrt (β (T - (n + 1) + j + 1))) •
            matVecMul (M ^ j) (εRev (T - (n + 1) + j + 1))
    rw [matVecMul_add, matVecMul_mul, ← pow_succ', Finset.sum_range_succ']
    have hLast :
        (multiStateDispersionCoeff β T (T - n) * Real.sqrt (β (T - n))) • εRev (T - n) =
          (multiStateDispersionCoeff β T (T - (n + 1) + 0 + 1) *
              Real.sqrt (β (T - (n + 1) + 0 + 1))) •
            matVecMul (M ^ 0) (εRev (T - (n + 1) + 0 + 1)) := by
      rw [pow_zero, one_matVecMul, hIdx0]
    have hLin : ∀ s : Finset ℕ,
        matVecMul M
          (∑ j ∈ s,
            (multiStateDispersionCoeff β T (T - n + j + 1) *
                Real.sqrt (β (T - n + j + 1))) •
              matVecMul (M ^ j) (εRev (T - n + j + 1))) =
        ∑ j ∈ s,
          (multiStateDispersionCoeff β T (T - (n + 1) + (j + 1) + 1) *
              Real.sqrt (β (T - (n + 1) + (j + 1) + 1))) •
            matVecMul (M ^ (j + 1)) (εRev (T - (n + 1) + (j + 1) + 1)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hjs ihs =>
        rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, ihs, matVecMul_smul,
          matVecMul_mul, ← pow_succ', hIdx j]
    rw [hLin (Finset.range n), hLast]
    abel

/-- Exact unrolled sum expansion of the $(T + 1)$-state reverse Markov process (Appendix A.7,
lines 2766–2776): for $T \ge 1$,
$$\overleftarrow{\mathbf{x}_0} = M^T \overleftarrow{\mathbf{x}_T} +
\sum_{s=0}^{T-2} \xi_{s+2} \sqrt{\beta_{s+2}} M^{s+1} \overleftarrow{\boldsymbol{\epsilon}_{s+2}},
\qquad M := \omega \bar{\nu} \mathbf{A}\mathbf{A}^T.$$ -/
theorem multiStateReverseProcess_eq_sum (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) {T : ℕ} (hT : 1 ≤ T)
    (xT : EuclideanSpace ℝ (Fin d)) (εRev : ℕ → EuclideanSpace ℝ (Fin d)) :
    let M := (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)
    multiStateReverseProcess A β νBar T xT εRev =
      matVecMul (M ^ T) xT +
        ∑ s ∈ Finset.range (T - 1),
          (multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
            matVecMul (M ^ (s + 1)) (εRev (s + 2)) := by
  intro M
  rw [multiStateReverseProcess,
    multiStateReverseDownward_unroll A β νBar T xT εRev (T - 1) (Nat.sub_le T 1)]
  have hTSub : T - (T - 1) = 1 := by omega
  have hT1 : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hLin : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d)),
      matVecMul M (∑ j ∈ s, f j) = ∑ j ∈ s, matVecMul M (f j) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ihs => rw [Finset.sum_cons, Finset.sum_cons, matVecMul_add, ihs]
  rw [matVecMul_add, matVecMul_mul, ← pow_succ', hT1, hLin]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [matVecMul_smul, matVecMul_mul, ← pow_succ', hTSub]
  have hIdx : 1 + s + 1 = s + 2 := by omega
  rw [hIdx]

/-- Probability distribution on `EuclideanSpace ℝ (Fin d)` of the $(T + 1)$-state reverse Markov
process `multiStateReverseProcess` driven by independent standard Gaussians
$\overleftarrow{\mathbf{x}_T} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ and
$\{\overleftarrow{\boldsymbol{\epsilon}_t}\}_{t=2}^T \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
noncomputable def multiStateReverseProcessDistribution (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
    (fun p ↦ multiStateReverseProcess A β νBar T p.1
      (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0))

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\bar{\nu} \ne 0$, $T \ge 2$, and
$\beta_t > 0$ for $2 \le t \le T$, the step-by-step $(T + 1)$-state reverse Markov process
distribution `multiStateReverseProcessDistribution A β νBar T` equals the true data distribution
`dataDistribution A` (Theorem 11, `thm:gen-d-dim-t-states-sample`). -/
theorem multiStateReverseProcessDistribution_eq_dataDistribution
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A)
    {β : ℕ → ℝ} {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : 2 ≤ T)
    (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 < β t) :
    multiStateReverseProcessDistribution A β νBar T = dataDistribution A := by
  have hT1 : 1 ≤ T := by omega
  have hTNe : T ≠ 0 := by omega
  set M := (multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)
  set M₀ : Matrix (Fin d) (Fin d) ℝ := M ^ T
  set MStep : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun s ↦
    (multiStateDispersionCoeff β T (s.1 + 2) * Real.sqrt (β (s.1 + 2))) • (M ^ (s.1 + 1))
  have hFun :
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin (T - 1) → EuclideanSpace ℝ (Fin d)) ↦
        multiStateReverseProcess A β νBar T p.1
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0)) =
      (fun p ↦ 0 + matVecMul M₀ p.1 + ∑ s : Fin (T - 1), matVecMul (MStep s) (p.2 s)) := by
    funext p
    rw [zero_add, multiStateReverseProcess_eq_sum A β νBar hT1 p.1 _]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
      (multiStateDispersionCoeff β T (s + 2) * Real.sqrt (β (s + 2))) •
        matVecMul (M ^ (s + 1))
          (if h : 2 ≤ s + 2 ∧ s + 2 - 2 < T - 1 then p.2 ⟨s + 2 - 2, h.2⟩ else 0)) (T - 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h2 : 2 ≤ s.1 + 2 := by omega
    have hSub : s.1 + 2 - 2 = s.1 := by omega
    have hLt : s.1 + 2 - 2 < T - 1 := by omega
    have hIdx : (⟨s.1 + 2 - 2, hLt⟩ : Fin (T - 1)) = s := Fin.ext hSub
    rw [dite_eq_left ⟨h2, hLt⟩, hIdx, smul_matVecMul]
  rw [multiStateReverseProcessDistribution, hFun, map_prod_pi_add_matVecMul_stdGaussian]
  have hP_symm : (A * Aᵀ)ᵀ = A * Aᵀ := by simp [transpose_mul]
  have hP_idem : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := hA.mul_transpose_mul_self
  have hM₀Cov : M₀ * M₀ᵀ = ((1 : ℝ) / 2) • (A * Aᵀ) := by
    have hPow : M₀ = (1 / Real.sqrt 2) • (A * Aᵀ) := by
      dsimp [M₀, M]
      rw [smul_pow, ← projMatrix_def, hA.projMatrix_pow hTNe,
        multiStateDriftCoeff_mul_pow hν hTNe]
    rw [hPow, transpose_smul, hP_symm, Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_smul,
      div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  have hMStepCov : ∀ s : Fin (T - 1),
      MStep s * (MStep s)ᵀ = (1 / (2 * ((T : ℝ) - 1))) • (A * Aᵀ) := by
    intro s
    have hs1 : s.1 + 1 ≠ 0 := Nat.succ_ne_zero s.1
    have hPowM : M ^ (s.1 + 1) =
        ((multiStateDriftCoeff νBar T * νBar) ^ (s.1 + 1)) • (A * Aᵀ) := by
      dsimp [M]
      rw [smul_pow, ← projMatrix_def, hA.projMatrix_pow hs1]
    have hβs : 0 < β (s.1 + 2) := hβ (s.1 + 2) (by omega) (by omega)
    have hSq := multiStateDispersion_step_weight_sq hν hT (by omega : 1 ≤ s.1 + 2) hβs
    have hSub : s.1 + 2 - 1 = s.1 + 1 := by omega
    rw [hSub] at hSq
    dsimp [MStep]
    simp only [hPowM, smul_smul, transpose_smul, hP_symm, Matrix.smul_mul, Matrix.mul_smul,
      hP_idem]
    rw [← sq]
    have hComm :
        (multiStateDispersionCoeff β T (s.1 + 2) * Real.sqrt (β (s.1 + 2)) *
          (multiStateDriftCoeff νBar T * νBar) ^ (s.1 + 1)) ^ 2 =
        ((multiStateDriftCoeff νBar T * νBar) ^ (s.1 + 1) *
          multiStateDispersionCoeff β T (s.1 + 2) * Real.sqrt (β (s.1 + 2))) ^ 2 := by
      ring
    rw [hComm, hSq]
  have hSumCov : ∑ s : Fin (T - 1), MStep s * (MStep s)ᵀ = ((1 : ℝ) / 2) • (A * Aᵀ) := by
    simp_rw [hMStepCov]
    rw [Finset.sum_const, Finset.card_fin, ← Finset.card_range (T - 1), ← Finset.sum_const]
    exact sum_multiStateDispersionTerm_cov A hT
  rw [hM₀Cov, hSumCov, ← add_smul, add_halves, one_smul, dataDistribution_eq_multivariateGaussian]

/-- Theorem 11 (`thm:gen-d-dim-t-states-sample`): for $\omega_t = \omega =
\frac{1}{\bar{\nu}\sqrt{2}^{1/T}}$ and $\xi_t = \sqrt{\frac{2^{(t-1)/T}}{2\beta_t(T - 1)}}$ with
$T \ge 2$, $\bar{\nu} \ne 0$, $\beta_t > 0$ ($2 \le t \le T$), and
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the total variation distance between the step-by-step
$(T + 1)$-state reverse Markov process distribution and $q(\overrightarrow{\mathbf{x}_0})$ is
zero:
$\mathrm{TV}(p_{\boldsymbol{\theta}^*}(\overleftarrow{\mathbf{x}_0}),
q(\overrightarrow{\mathbf{x}_0})) = 0$. -/
theorem multiStateReverseProcess_tvDist_eq_zero {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : 2 ≤ T)
    (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 < β t) :
    tvDist (multiStateReverseProcessDistribution A β νBar T) (dataDistribution A) = 0 := by
  rw [multiStateReverseProcessDistribution_eq_dataDistribution hA hν hT hβ, tvDist_self]

private lemma alphaStep_pos_of_lt_one {β : ℕ → ℝ} {t : ℕ} (hβ : β t < 1) :
    0 < alphaStep β t := by
  rw [alphaStep_def]
  linarith

private lemma alphaBar_nonneg_of_le_one {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ s : ℕ, 1 ≤ s → s ≤ t → β s ≤ 1) : 0 ≤ alphaBar β t := by
  rw [alphaBar_def]
  refine Finset.prod_nonneg fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [alphaStep_def]
  linarith [hβ (s + 1) (Nat.succ_le_succ (Nat.zero_le s)) hs]

private lemma alphaBar_le_one_of_nonneg_le_one {β : ℕ → ℝ} :
    ∀ {t : ℕ}, (∀ s : ℕ, 1 ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ 1) → alphaBar β t ≤ 1
  | 0, _ => by simp
  | t + 1, hβ => by
      rw [alphaBar_succ]
      have hPrevLe : alphaBar β t ≤ 1 :=
        alphaBar_le_one_of_nonneg_le_one fun s hs1 hs2 ↦ hβ s hs1 (Nat.le_succ_of_le hs2)
      have htMem := hβ (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) le_rfl
      have hStepNonneg : 0 ≤ alphaStep β (t + 1) := by rw [alphaStep_def]; linarith [htMem.2]
      have hStepLe : alphaStep β (t + 1) ≤ 1 := by rw [alphaStep_def]; linarith [htMem.1]
      exact (mul_le_of_le_one_left hStepNonneg hPrevLe).trans hStepLe

private lemma alphaBar_lt_one_of_pos_le_one {β : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hβ : ∀ s : ℕ, 1 ≤ s → s ≤ t → 0 < β s ∧ β s ≤ 1) : alphaBar β t < 1 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  rw [alphaBar_succ]
  have hPrevLe : alphaBar β t' ≤ 1 :=
    alphaBar_le_one_of_nonneg_le_one fun s hs1 hs2 ↦
      ⟨(hβ s hs1 (Nat.le_succ_of_le hs2)).1.le, (hβ s hs1 (Nat.le_succ_of_le hs2)).2⟩
  have htMem := hβ (t' + 1) (Nat.succ_le_succ (Nat.zero_le t')) le_rfl
  have hStepNonneg : 0 ≤ alphaStep β (t' + 1) := by rw [alphaStep_def]; linarith [htMem.2]
  have hStepLt : alphaStep β (t' + 1) < 1 := by rw [alphaStep_def]; linarith [htMem.1]
  exact (mul_le_of_le_one_left hStepNonneg hPrevLe).trans_lt hStepLt

/-- Positivity of Corollary 10's scalar $\bar{\nu}$ (`multiStateBarNu β T`) for every variance
schedule satisfying $0 < \beta_t < 1$ on $1 \le t \le T$ ($T \ne 0$). -/
theorem multiStateBarNu_pos_of_beta {β : ℕ → ℝ} {T : ℕ} (hT : T ≠ 0)
    (hβ : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) :
    0 < multiStateBarNu β T := by
  have hBarLt : ∀ s ∈ Finset.range T, alphaBar β (s + 1) < 1 := by
    intro s hs
    rw [Finset.mem_range] at hs
    exact alphaBar_lt_one_of_pos_le_one (Nat.succ_le_succ (Nat.zero_le s))
      fun u hu1 hu2 ↦ ⟨(hβ u hu1 (hu2.trans hs)).1, (hβ u hu1 (hu2.trans hs)).2.le⟩
  rw [multiStateBarNu_eq hT fun s hs ↦ (hBarLt s hs).ne, uniformTimeExpectation_def]
  obtain ⟨T', hT'⟩ := Nat.exists_eq_succ_of_ne_zero hT
  rw [hT', Finset.sum_range_succ' (fun s ↦
    alphaBar β (s + 1 - 1) * Real.sqrt (alphaStep β (s + 1))) T']
  have hRestNonneg :
      0 ≤ ∑ s ∈ Finset.range T',
        alphaBar β (s + 1 + 1 - 1) * Real.sqrt (alphaStep β (s + 1 + 1)) := by
    refine Finset.sum_nonneg fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    refine mul_nonneg (alphaBar_nonneg_of_le_one fun u hu1 hu2 ↦ ?_) (Real.sqrt_nonneg _)
    exact (hβ u hu1 (by omega)).2.le
  have hFirstPos : 0 < alphaBar β (0 + 1 - 1) * Real.sqrt (alphaStep β (0 + 1)) := by
    simp only [zero_add, Nat.sub_self, alphaBar_zero, one_mul]
    exact Real.sqrt_pos.mpr (alphaStep_pos_of_lt_one (hβ 1 (by omega) (by omega)).2)
  have hSumPos :
      0 < (∑ s ∈ Finset.range T',
          alphaBar β (s + 1 + 1 - 1) * Real.sqrt (alphaStep β (s + 1 + 1))) +
        alphaBar β (0 + 1 - 1) * Real.sqrt (alphaStep β (0 + 1)) := by
    linarith
  have hInvPos : (0 : ℝ) < ((T' + 1 : ℕ) : ℝ)⁻¹ := by positivity
  exact mul_pos hInvPos hSumPos

/-- Theorem 11 (`thm:gen-d-dim-t-states-sample`) specialized directly to Corollary 10's
closed-form coefficient `νBar = multiStateBarNu β T` without an auxiliary `νBar ≠ 0` hypothesis:
for $T \ge 2$ and $0 < \beta_t < 1$ on $1 \le t \le T$, the step-by-step reverse process
distribution coincides with `dataDistribution A`. -/
theorem multiStateReverseProcessDistribution_barNu_eq_dataDistribution
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) :
    multiStateReverseProcessDistribution A β (multiStateBarNu β T) T = dataDistribution A :=
  multiStateReverseProcessDistribution_eq_dataDistribution hA
    (multiStateBarNu_pos_of_beta (by omega) hβ).ne' hT
    fun t ht2 htT ↦ (hβ t (by omega) htT).1

/-- Zero total variation distance in Theorem 11 (`thm:gen-d-dim-t-states-sample`) specialized
directly to Corollary 10's `νBar = multiStateBarNu β T` under $T \ge 2$ and $0 < \beta_t < 1$
($1 \le t \le T$). -/
theorem multiStateReverseProcess_barNu_tvDist_eq_zero
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) :
    tvDist (multiStateReverseProcessDistribution A β (multiStateBarNu β T) T)
      (dataDistribution A) = 0 := by
  rw [multiStateReverseProcessDistribution_barNu_eq_dataDistribution hA hT hβ, tvDist_self]

/-- Inductive `Measure.bind` Markov chain downward states $\overleftarrow{\mathbf{x}_{T - n}}$
($0 \le n \le T - 1$), initialized at $\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ and binding the
Gaussian `reverseTransitionMeasure` kernel at step $t = T - n$. -/
noncomputable def multiStateReverseKernelDownward (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) : ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => stdGaussian (EuclideanSpace ℝ (Fin d))
  | n + 1 =>
      (multiStateReverseKernelDownward A β νBar T n).bind
        (reverseTransitionMeasure
          (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
          (fun _ s ↦ (multiStateDispersionCoeff β T s ^ 2 * β s) •
            (1 : Matrix (Fin d) (Fin d) ℝ))
          (T - n))

/-- Full $(T + 1)$-state reverse Markov chain law
$p_{\boldsymbol{\theta}^*}(\overleftarrow{\mathbf{x}_0})$ constructed inductively by composing
all $T - 1$ intermediate stochastic `reverseTransitionMeasure` kernels via `Measure.bind`, followed
by the deterministic $t = 1$ aligned projection step ($\Sigma_1 = \mathbf{0}$). -/
noncomputable def multiStateReverseKernelMeasure (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (multiStateReverseKernelDownward A β νBar T (T - 1)).bind
    (reverseTransitionMeasure
      (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
      (fun _ _ ↦ 0) 1)

private lemma map_prod_eq_bind_map {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {g : α → γ} (hg : Measurable g) {h : γ → β → δ}
    (hh : Measurable (fun p : γ × β ↦ h p.1 p.2)) :
    (μ.prod ν).map (fun p : α × β ↦ h (g p.1) p.2) =
      (μ.map g).bind (fun c ↦ ν.map (h c)) := by
  have hh_c : ∀ c : γ, Measurable (h c) := fun c ↦
    hh.comp (measurable_const.prodMk measurable_id)
  have hMeasKernel : Measurable (fun c : γ ↦ ν.map (h c)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hEq : (fun c : γ ↦ (ν.map (h c)) s) =
        (fun c : γ ↦ ∫⁻ b : β, s.indicator 1 (h c b) ∂ν) := by
      funext c
      rw [Measure.map_apply (hh_c c) hs, ← lintegral_indicator_one (hs.preimage (hh_c c))]
      rfl
    rw [hEq]
    exact ((measurable_const.indicator hs).comp hh).lintegral_prod_right'
  have hMapMeas : Measurable (fun p : α × β ↦ h (g p.1) p.2) :=
    hh.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  ext s hs
  rw [Measure.map_apply hMapMeas hs, Measure.bind_apply hs hMeasKernel.aemeasurable,
    Measure.prod_apply (hs.preimage hMapMeas)]
  have hEvalMeas : Measurable (fun c : γ ↦ (ν.map (h c)) s) :=
    (Measure.measurable_coe hs).comp hMeasKernel
  rw [lintegral_map hEvalMeas hg]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hh_c (g a)) hs]
  rfl

private lemma map_prod_pi_succ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) :
    (μ.prod (Measure.pi (fun _ : Fin (n + 1) ↦ ν))).map
        (fun p : α × (Fin (n + 1) → β) ↦ ((p.1, fun j : Fin n ↦ p.2 j.succ), p.2 0)) =
      (μ.prod (Measure.pi (fun _ : Fin n ↦ ν))).prod ν := by
  set Pn := Measure.pi (fun _ : Fin n ↦ ν)
  set Pn1 := Measure.pi (fun _ : Fin (n + 1) ↦ ν)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
  have he_apply : ∀ ε : Fin (n + 1) → β, e ε = (ε 0, fun j : Fin n ↦ ε j.succ) := by
    intro ε
    ext1
    · rfl
    · funext j
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
  have hPair : (μ.prod Pn1).map
        (fun p : α × (Fin (n + 1) → β) ↦ (p.1, (p.2 0, fun j : Fin n ↦ p.2 j.succ))) =
      μ.prod (ν.prod Pn) := by
    have hFun : (fun p : α × (Fin (n + 1) → β) ↦
          (p.1, (p.2 0, fun j : Fin n ↦ p.2 j.succ))) = Prod.map id e := by
      funext p
      exact Prod.ext rfl (he_apply p.2).symm
    rw [hFun]
    exact ((MeasurePreserving.id μ).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0)).map_eq
  set F : α × (β × (Fin n → β)) → (α × (Fin n → β)) × β := fun p ↦ ((p.1, p.2.2), p.2.1)
  have hFMeas : Measurable F := by fun_prop
  have hGMeas : Measurable
      (fun p : α × (Fin (n + 1) → β) ↦ (p.1, (p.2 0, fun j : Fin n ↦ p.2 j.succ))) := by
    fun_prop
  have hSwap : (μ.prod (ν.prod Pn)).map F = (μ.prod Pn).prod ν := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply hFMeas (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hFMeas),
      Measure.prod_prod]
    have hPre : ∀ x : α,
        Prod.mk x ⁻¹' (F ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk x ⁻¹' s) := by
      intro x
      ext q
      simp [F, and_comm]
    simp_rw [hPre, Measure.prod_prod]
    have hMeasSlice : Measurable (fun x : α ↦ Pn (Prod.mk x ⁻¹' s)) := by
      have hEq : (fun x : α ↦ Pn (Prod.mk x ⁻¹' s)) =
          (fun x : α ↦ ∫⁻ z : Fin n → β, s.indicator 1 (x, z) ∂Pn) := by
        funext x
        have hSliceMeas : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage (by fun_prop)
        rw [← lintegral_indicator_one hSliceMeas]
        rfl
      rw [hEq]
      exact (measurable_const.indicator hs).lintegral_prod_right'
    rw [lintegral_const_mul _ hMeasSlice, mul_comm (ν t), ← Measure.prod_apply hs]
  have hComp :
      (fun p : α × (Fin (n + 1) → β) ↦ ((p.1, fun j : Fin n ↦ p.2 j.succ), p.2 0)) =
        F ∘ (fun p : α × (Fin (n + 1) → β) ↦ (p.1, (p.2 0, fun j : Fin n ↦ p.2 j.succ))) :=
    rfl
  rw [hComp, ← Measure.map_map hFMeas hGMeas, hPair, hSwap]

private lemma measurable_multiStateReverseDownward (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) (T : ℕ) {α : Type*} [MeasurableSpace α]
    {xT : α → EuclideanSpace ℝ (Fin d)} (hxT : Measurable xT)
    {ε : α → ℕ → EuclideanSpace ℝ (Fin d)} (hε : ∀ t : ℕ, Measurable (fun a ↦ ε a t)) :
    ∀ m : ℕ, Measurable (fun a ↦ multiStateReverseDownward A β νBar T (xT a) (ε a) m)
  | 0 => hxT
  | m + 1 => by
      have ih := measurable_multiStateReverseDownward A β νBar T hxT hε m
      have hStep :
          (fun a ↦ multiStateReverseDownward A β νBar T (xT a) (ε a) (m + 1)) =
          (fun a ↦ matCLM ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
            (multiStateReverseDownward A β νBar T (xT a) (ε a) m) +
            (multiStateDispersionCoeff β T (T - m) * Real.sqrt (β (T - m))) •
              ε a (T - m)) := rfl
      rw [hStep]
      exact ((matCLM _).continuous.measurable.comp ih).add
        ((continuous_const_smul _).measurable.comp (hε (T - m)))

private lemma multiStateReverseDownward_shift (A : Matrix (Fin d) (Fin k) ℝ)
    (β : ℕ → ℝ) (νBar : ℝ) {T n : ℕ} (hnT : n + 1 ≤ T)
    (xT : EuclideanSpace ℝ (Fin d)) (ε : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∀ m ≤ n,
      multiStateReverseDownward A β νBar T xT
          (fun t ↦ if h : T - (n + 1) + 1 ≤ t ∧ t - (T - (n + 1) + 1) < n + 1 then
            ε ⟨t - (T - (n + 1) + 1), h.2⟩ else 0) m =
        multiStateReverseDownward A β νBar T xT
          (fun t ↦ if h : T - n + 1 ≤ t ∧ t - (T - n + 1) < n then
            ε (⟨t - (T - n + 1), h.2⟩ : Fin n).succ else 0) m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmLt : m < n := hm
    have ih' := ih (Nat.le_of_lt hmLt)
    have ht1 : T - (n + 1) + 1 ≤ T - m ∧ T - m - (T - (n + 1) + 1) < n + 1 := by omega
    have ht2 : T - n + 1 ≤ T - m ∧ T - m - (T - n + 1) < n := by omega
    have hIdx : (⟨T - m - (T - (n + 1) + 1), ht1.2⟩ : Fin (n + 1)) =
        (⟨T - m - (T - n + 1), ht2.2⟩ : Fin n).succ := by
      ext
      simp only [Fin.val_succ]
      omega
    simp only [multiStateReverseDownward, ih']
    rw [dite_eq_left ht1, dite_eq_left ht2, hIdx]

private lemma multiStateReverseKernelDownward_eq_map (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (νBar : ℝ) {T : ℕ} (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 ≤ β t) :
    ∀ n : ℕ, n ≤ T - 1 →
      multiStateReverseKernelDownward A β νBar T n =
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
          (fun p ↦ multiStateReverseDownward A β νBar T p.1
            (fun t ↦ if h : T - n + 1 ≤ t ∧ t - (T - n + 1) < n then p.2 ⟨t - (T - n + 1), h.2⟩
              else 0) n)
  | 0, _ => by
      simp only [multiStateReverseKernelDownward, multiStateReverseDownward]
      have hFst :
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin 0 → EuclideanSpace ℝ (Fin d)) ↦ p.1) =
            Prod.fst := rfl
      rw [hFst, Measure.map_fst_prod]
      simp
  | n + 1, hn => by
      have hnPrev : n ≤ T - 1 := Nat.le_of_lt hn
      have ih := multiStateReverseKernelDownward_eq_map A νBar hβ n hnPrev
      have hStepTime2 : 2 ≤ T - n := by omega
      have hStepTimeT : T - n ≤ T := Nat.sub_le T n
      have hβStep : 0 ≤ β (T - n) := hβ (T - n) hStepTime2 hStepTimeT
      have hKernelEq :
          reverseTransitionMeasure
              (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
              (fun _ s ↦ (multiStateDispersionCoeff β T s ^ 2 * β s) •
                (1 : Matrix (Fin d) (Fin d) ℝ)) (T - n) =
            fun xNext ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).map
              (multiStateReverseStep A β νBar T (T - n) xNext) := by
        funext xNext
        exact (multiStateReverseStep_law_eq A νBar T (T - n) hβStep xNext).symm
      rw [multiStateReverseKernelDownward, ih, hKernelEq]
      set g : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) →
          EuclideanSpace ℝ (Fin d) :=
        fun p ↦ multiStateReverseDownward A β νBar T p.1
          (fun t ↦ if h : T - n + 1 ≤ t ∧ t - (T - n + 1) < n then p.2 ⟨t - (T - n + 1), h.2⟩
            else 0) n
      have hgMeas : Measurable g := by
        refine measurable_multiStateReverseDownward A β νBar T measurable_fst (fun t ↦ ?_) n
        by_cases ht : T - n + 1 ≤ t ∧ t - (T - n + 1) < n
        · simp only [ht]
          exact (measurable_pi_apply _).comp measurable_snd
        · simp only [ht]
          exact measurable_const
      have hhMeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          multiStateReverseStep A β νBar T (T - n) p.1 p.2) := by
        have hFun :
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              multiStateReverseStep A β νBar T (T - n) p.1 p.2) =
            fun p ↦ matCLM ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) p.1 +
              (multiStateDispersionCoeff β T (T - n) * Real.sqrt (β (T - n))) • p.2 := rfl
        rw [hFun]
        exact ((matCLM _).continuous.measurable.comp measurable_fst).add
          ((continuous_const_smul _).measurable.comp measurable_snd)
      rw [← map_prod_eq_bind_map hgMeas hhMeas,
        ← map_prod_pi_succ (stdGaussian (EuclideanSpace ℝ (Fin d)))
          (stdGaussian (EuclideanSpace ℝ (Fin d))) n,
        Measure.map_map]
      · congr 1
        funext p
        dsimp only [Function.comp_def, g]
        have hnT : n + 1 ≤ T := by omega
        have ht0 : T - (n + 1) + 1 ≤ T - n ∧ T - n - (T - (n + 1) + 1) < n + 1 := by omega
        have hZero : (⟨T - n - (T - (n + 1) + 1), ht0.2⟩ : Fin (n + 1)) = 0 := by
          ext
          simp only [Fin.val_zero]
          omega
        rw [multiStateReverseDownward,
          multiStateReverseDownward_shift A β νBar hnT p.1 p.2 n le_rfl]
        congr 1
        rw [dite_eq_left ht0, hZero]
      · refine hhMeas.comp ((hgMeas.comp measurable_fst).prodMk measurable_snd)
      · fun_prop

/-- Exact equivalence between the inductive `Measure.bind` reverse Markov chain law
`multiStateReverseKernelMeasure` and the joint-product pushforward
`multiStateReverseProcessDistribution` (for $T \ge 1$ and $\beta_t \ge 0$ on $2 \le t \le T$). -/
theorem multiStateReverseKernelMeasure_eq_distribution (A : Matrix (Fin d) (Fin k) ℝ)
    {β : ℕ → ℝ} (νBar : ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 ≤ β t) :
    multiStateReverseKernelMeasure A β νBar T =
      multiStateReverseProcessDistribution A β νBar T := by
  have hDown :
      multiStateReverseKernelDownward A β νBar T (T - 1) =
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
          (fun p ↦ multiStateReverseDownward A β νBar T p.1
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1)) := by
    have hEq := multiStateReverseKernelDownward_eq_map A νBar hβ (T - 1) le_rfl
    have hTime : T - (T - 1) + 1 = 2 := by omega
    simpa only [hTime] using hEq
  set f := matCLM ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ))
  have hKernel :
      reverseTransitionMeasure
          (fun x _ ↦ matVecMul ((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) x)
          (fun _ _ ↦ 0) 1 =
        fun x ↦ Measure.dirac (f x) := by
    funext x
    rw [reverseTransitionMeasure_def, multivariateGaussian_zero_eq_dirac]
    rfl
  have hfMeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (f x)) :=
    Measure.measurable_dirac.comp f.continuous.measurable
  have hgMeas : Measurable (fun p :
      EuclideanSpace ℝ (Fin d) × (Fin (T - 1) → EuclideanSpace ℝ (Fin d)) ↦
      multiStateReverseDownward A β νBar T p.1
        (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1)) := by
    refine measurable_multiStateReverseDownward A β νBar T measurable_fst (fun t ↦ ?_) (T - 1)
    by_cases ht : 2 ≤ t ∧ t - 2 < T - 1
    · simp only [ht]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [ht]
      exact measurable_const
  rw [multiStateReverseKernelMeasure, hDown, hKernel]
  have hfCompMeas : Measurable (fun p :
      EuclideanSpace ℝ (Fin d) × (Fin (T - 1) → EuclideanSpace ℝ (Fin d)) ↦
      f (multiStateReverseDownward A β νBar T p.1
        (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1))) :=
    f.continuous.measurable.comp hgMeas
  have hBindMap :
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
          (fun p ↦ f (multiStateReverseDownward A β νBar T p.1
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1))) =
        (((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (Measure.pi (fun _ : Fin (T - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).map
          (fun p ↦ multiStateReverseDownward A β νBar T p.1
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1))).bind
          (fun x ↦ Measure.dirac (f x)) := by
    ext s hs
    rw [Measure.map_apply hfCompMeas hs,
      Measure.bind_apply hs hfMeas.aemeasurable]
    have hEvalMeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.dirac (f x) s) :=
      (Measure.measurable_coe hs).comp hfMeas
    rw [lintegral_map hEvalMeas hgMeas]
    have hInd :
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin (T - 1) → EuclideanSpace ℝ (Fin d)) ↦
            Measure.dirac (f (multiStateReverseDownward A β νBar T p.1
              (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0)
              (T - 1))) s) =
          ((fun p ↦ f (multiStateReverseDownward A β νBar T p.1
            (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0)
            (T - 1))) ⁻¹' s).indicator 1 := by
      funext p
      by_cases hp : f (multiStateReverseDownward A β νBar T p.1
          (fun t ↦ if h : 2 ≤ t ∧ t - 2 < T - 1 then p.2 ⟨t - 2, h.2⟩ else 0) (T - 1)) ∈ s <;>
        simp [Measure.dirac_apply' _ hs, hp]
    rw [hInd, lintegral_indicator_one (hs.preimage hfCompMeas)]
  rw [← hBindMap, multiStateReverseProcessDistribution]
  rfl

/-- Theorem 11 (`thm:gen-d-dim-t-states-sample`) formulated directly on the inductive
`Measure.bind` Markov chain `multiStateReverseKernelMeasure`: under
$\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\bar{\nu} \ne 0$, $T \ge 2$, and $\beta_t > 0$
($2 \le t \le T$), the Markov chain marginal equals `dataDistribution A`. -/
theorem multiStateReverseKernelMeasure_eq_dataDistribution
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {νBar : ℝ}
    (hν : νBar ≠ 0) {T : ℕ} (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 < β t) :
    multiStateReverseKernelMeasure A β νBar T = dataDistribution A := by
  rw [multiStateReverseKernelMeasure_eq_distribution A νBar (by omega)
      (fun t ht2 htT ↦ (hβ t ht2 htT).le),
    multiStateReverseProcessDistribution_eq_dataDistribution hA hν hT hβ]

/-- Zero total variation distance for Theorem 11 (`thm:gen-d-dim-t-states-sample`) on the
inductive `Measure.bind` Markov chain `multiStateReverseKernelMeasure`. -/
theorem multiStateReverseKernelMeasure_tvDist_eq_zero
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {νBar : ℝ}
    (hν : νBar ≠ 0) {T : ℕ} (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 2 ≤ t → t ≤ T → 0 < β t) :
    tvDist (multiStateReverseKernelMeasure A β νBar T) (dataDistribution A) = 0 := by
  rw [multiStateReverseKernelMeasure_eq_dataDistribution hA hν hT hβ, tvDist_self]

/-- Theorem 11 (`thm:gen-d-dim-t-states-sample`) on the inductive `Measure.bind` Markov chain
specialized directly to Corollary 10's closed-form weight coefficient
$\bar{\nu} = \mathrm{multiStateBarNu}\ \beta\ T$ (for $T \ge 2$ and $0 < \beta_t < 1$). -/
theorem multiStateReverseKernelMeasure_barNu_eq_dataDistribution
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) :
    multiStateReverseKernelMeasure A β (multiStateBarNu β T) T = dataDistribution A :=
  multiStateReverseKernelMeasure_eq_dataDistribution hA
    (multiStateBarNu_pos_of_beta (by omega) hβ).ne' hT
    fun t ht2 htT ↦ (hβ t (by omega) htT).1

/-- Zero total variation distance in Theorem 11 (`thm:gen-d-dim-t-states-sample`) on the
inductive `Measure.bind` Markov chain specialized directly to Corollary 10's
`multiStateBarNu β T`. -/
theorem multiStateReverseKernelMeasure_barNu_tvDist_eq_zero
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A) {β : ℕ → ℝ} {T : ℕ}
    (hT : 2 ≤ T) (hβ : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < β t ∧ β t < 1) :
    tvDist (multiStateReverseKernelMeasure A β (multiStateBarNu β T) T)
      (dataDistribution A) = 0 := by
  rw [multiStateReverseKernelMeasure_barNu_eq_dataDistribution hA hT hβ, tvDist_self]

/-- The combined-dispersion $(T + 1)$-state reverse sample
$\overleftarrow{\mathbf{x}_0} = (\prod_{t=1}^T (\omega_t \bar{\nu} \mathbf{A}\mathbf{A}^T))
\overleftarrow{\mathbf{x}_T} + \frac{1}{\sqrt{2}}\mathbf{A}\mathbf{A}^T
\overleftarrow{\boldsymbol{\epsilon}}$ generated from prior
$\overleftarrow{\mathbf{x}_T}$ and aggregated reverse dispersion noise
$\overleftarrow{\boldsymbol{\epsilon}}$ (Appendix A.7, line 2830). -/
noncomputable def multiStateReverseSample (A : Matrix (Fin d) (Fin k) ℝ)
    (νBar : ℝ) (T : ℕ) (xT εRev : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul (((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) ^ T) xT +
    (1 / Real.sqrt 2) • matVecMul (A * Aᵀ) εRev

/-- The latent vector
$\overleftarrow{\mathbf{z}_0} := \frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\mathbf{x}_T} +
\frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\boldsymbol{\epsilon}} \in \mathbb{R}^k$ associated
to the $(T + 1)$-state reverse process (Appendix A.7, line 2848). -/
noncomputable def multiStateReverseLatent (A : Matrix (Fin d) (Fin k) ℝ)
    (xT εRev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  (1 / Real.sqrt 2) • matVecMul Aᵀ xT + (1 / Real.sqrt 2) • matVecMul Aᵀ εRev

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\bar{\nu} \ne 0$, and $T \ne 0$, the
$(T + 1)$-state reverse sample factors as
$\overleftarrow{\mathbf{x}_0} = \mathbf{A}\overleftarrow{\mathbf{z}_0}$ (Appendix A.7, lines
2830–2852). -/
theorem multiStateReverseSample_eq_subspace {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : T ≠ 0)
    (xT εRev : EuclideanSpace ℝ (Fin d)) :
    multiStateReverseSample A νBar T xT εRev =
      dataSample A (multiStateReverseLatent A xT εRev) := by
  rw [multiStateReverseSample, multiStateReverseLatent, dataSample_def,
    smul_pow, ← projMatrix_def, hA.projMatrix_pow hT, projMatrix_def,
    multiStateDriftCoeff_mul_pow hν hT, smul_matVecMul, matVecMul_add,
    matVecMul_smul, matVecMul_smul, matVecMul_mul, matVecMul_mul]

/-- Continuous linear map on `(EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))` mapping
$(\overleftarrow{\mathbf{x}_T}, \overleftarrow{\boldsymbol{\epsilon}})$ to the latent vector
$\overleftarrow{\mathbf{z}_0} = \frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\mathbf{x}_T} +
\frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\boldsymbol{\epsilon}}$. -/
noncomputable def multiStateReverseLatentCLM (A : Matrix (Fin d) (Fin k) ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin k) :=
  (1 / Real.sqrt 2) •
    ((matCLM Aᵀ).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) +
      (matCLM Aᵀ).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

@[simp]
lemma multiStateReverseLatentCLM_apply (A : Matrix (Fin d) (Fin k) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    multiStateReverseLatentCLM A p = multiStateReverseLatent A p.1 p.2 := by
  simp [multiStateReverseLatentCLM, multiStateReverseLatent, smul_add]

/-- Continuous linear map on `(EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))` mapping
$(\overleftarrow{\mathbf{x}_T}, \overleftarrow{\boldsymbol{\epsilon}})$ to the combined
$(T + 1)$-state reverse output $\overleftarrow{\mathbf{x}_0}$. -/
noncomputable def multiStateReverseSampleCLM (A : Matrix (Fin d) (Fin k) ℝ)
    (νBar : ℝ) (T : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  (matCLM (((multiStateDriftCoeff νBar T * νBar) • (A * Aᵀ)) ^ T)).comp
      (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) +
    ((1 / Real.sqrt 2) • (matCLM (A * Aᵀ))).comp
      (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

@[simp]
lemma multiStateReverseSampleCLM_apply (A : Matrix (Fin d) (Fin k) ℝ)
    (νBar : ℝ) (T : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    multiStateReverseSampleCLM A νBar T p =
      multiStateReverseSample A νBar T p.1 p.2 := by
  rfl

/-- The probability distribution of `multiStateReverseSample` on `EuclideanSpace ℝ (Fin d)` when
$(\overleftarrow{\mathbf{x}_T}, \overleftarrow{\boldsymbol{\epsilon}}) \sim
\mathcal{N}(\mathbf{0}, \mathbf{I}_d) \times \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$. -/
noncomputable def multiStateReverseDistribution (A : Matrix (Fin d) (Fin k) ℝ)
    (νBar : ℝ) (T : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
    (multiStateReverseSampleCLM A νBar T)

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, the latent vector
$\overleftarrow{\mathbf{z}_0} = \frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\mathbf{x}_T} +
\frac{1}{\sqrt{2}}\mathbf{A}^T \overleftarrow{\boldsymbol{\epsilon}}$ generated from independent
$\overleftarrow{\mathbf{x}_T}, \overleftarrow{\boldsymbol{\epsilon}} \sim
\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ is distributed according to the standard Gaussian
$\mathcal{N}(\mathbf{0}, \mathbf{I}_k)$ on `EuclideanSpace ℝ (Fin k)` (Appendix A.7, lines
2855–2907). -/
theorem multiStateReverseLatent_law_eq {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (multiStateReverseLatentCLM A) =
    stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set L := multiStateReverseLatentCLM A
  have hCompInl : ∀ w : EuclideanSpace ℝ (Fin k),
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w ∘L L).comp
        (.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((1 / Real.sqrt 2) • matVecMul A w) := by
    intro w
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      InnerProductSpace.toDual_apply_apply, L, multiStateReverseLatentCLM_apply,
      multiStateReverseLatent, matVecMul_zero, smul_zero, add_zero]
    rw [real_inner_smul_right, real_inner_smul_left, inner_matVecMul_left]
  have hCompInr : ∀ w : EuclideanSpace ℝ (Fin k),
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w ∘L L).comp
        (.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((1 / Real.sqrt 2) • matVecMul A w) := by
    intro w
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      InnerProductSpace.toDual_apply_apply, L, multiStateReverseLatentCLM_apply,
      multiStateReverseLatent, matVecMul_zero, smul_zero, zero_add]
    rw [real_inner_smul_right, real_inner_smul_left, inner_matVecMul_left]
  apply IsGaussian.ext_covarianceBilinDual
  · simp only [id_eq]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian]
    have hProdMean :
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∂(μ.prod μ) = 0 := by
      have hFst :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∂(μ.prod μ)).1 = 0 := by
        have h := ContinuousLinearMap.integral_comp_id_comm
          (μ := μ.prod μ) IsGaussian.integrable_id
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        change ∫ p, p.1 ∂(μ.prod μ) =
            (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∂(μ.prod μ)).1 at h
        rw [← h, MeasureTheory.integral_prod (fun p ↦ p.1) (IsGaussian.integrable_id.comp_fst μ)]
        simp only [integral_const, probReal_univ, one_smul]
        exact integral_id_stdGaussian
      have hSnd :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∂(μ.prod μ)).2 = 0 := by
        have h := ContinuousLinearMap.integral_comp_id_comm
          (μ := μ.prod μ) IsGaussian.integrable_id
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        change ∫ p, p.2 ∂(μ.prod μ) =
            (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p ∂(μ.prod μ)).2 at h
        rw [← h, MeasureTheory.integral_prod (fun p ↦ p.2) (IsGaussian.integrable_id.comp_snd μ)]
        simp only [integral_const, probReal_univ, one_smul]
        exact integral_id_stdGaussian
      exact Prod.ext hFst hSnd
    rw [hProdMean, map_zero]
  · ext L₁ L₂
    set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm L₁
    set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm L₂
    have hL₁ : L₁ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) u := by simp [u]
    have hL₂ : L₂ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) v := by simp [v]
    have hMapCov : ∀ L' : StrongDual ℝ (EuclideanSpace ℝ (Fin k)),
        covarianceBilinDual ((μ.prod μ).map L) L' L' =
          covarianceBilinDual (μ.prod μ) (L'.comp L) (L'.comp L) := by
      intro L'
      rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
        covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
        variance_map (by fun_prop) (by fun_prop)]
      rfl
    have hPolar : ∀ (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsGaussian ν],
        covarianceBilinDual ν L₁ L₂ =
          (covarianceBilinDual ν (L₁ + L₂) (L₁ + L₂) -
            covarianceBilinDual ν L₁ L₁ - covarianceBilinDual ν L₂ L₂) / 2 := by
      intro ν _
      have hAdd : covarianceBilinDual ν (L₁ + L₂) (L₁ + L₂) =
          covarianceBilinDual ν L₁ L₁ + 2 * covarianceBilinDual ν L₁ L₂ +
            covarianceBilinDual ν L₂ L₂ := by
        simp only [map_add, add_apply]
        have hSym := covarianceBilinDual_comm (μ := ν) L₂ L₁
        linarith
      linarith
    have hProdVar : ∀ w : EuclideanSpace ℝ (Fin k),
        covarianceBilinDual (μ.prod μ)
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w).comp L)
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w).comp L) =
          ⟪w, w⟫ := by
      intro w
      rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
        variance_dual_prod IsGaussian.memLp_two_id IsGaussian.memLp_two_id,
        hCompInl w, hCompInr w,
        ← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
        InnerProductSpace.toDual_apply_eq_toDualMap_apply,
        ← covarianceBilin_eq_covarianceBilinDual,
        covarianceBilin_stdGaussian, innerSL_apply_apply ℝ]
      rw [real_inner_smul_left, real_inner_smul_right, inner_matVecMul_left, matVecMul_mul,
        hA.transpose_mul_self, one_matVecMul]
      have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc
        (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ⟪w, w⟫) +
            (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ⟪w, w⟫)
          = (2 / (Real.sqrt 2 * Real.sqrt 2)) * ⟪w, w⟫ := by ring
        _ = (2 / 2) * ⟪w, w⟫ := by rw [hSq2]
        _ = ⟪w, w⟫ := by ring
    have hStdVar : ∀ w : EuclideanSpace ℝ (Fin k),
        covarianceBilinDual (stdGaussian (EuclideanSpace ℝ (Fin k)))
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) w) =
          ⟪w, w⟫ := by
      intro w
      rw [InnerProductSpace.toDual_apply_eq_toDualMap_apply,
        ← covarianceBilin_eq_covarianceBilinDual, covarianceBilin_stdGaussian,
        innerSL_apply_apply ℝ]
    rw [hPolar ((μ.prod μ).map L), hPolar (stdGaussian (EuclideanSpace ℝ (Fin k))),
      hMapCov (L₁ + L₂), hMapCov L₁, hMapCov L₂, hL₁, hL₂, ← map_add,
      hProdVar (u + v), hProdVar u, hProdVar v,
      hStdVar (u + v), hStdVar u, hStdVar v]

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\bar{\nu} \ne 0$, and $T \ne 0$, the
combined-dispersion $(T + 1)$-state reverse distribution `multiStateReverseDistribution A νBar T`
coincides with `dataDistribution A`. -/
theorem multiStateReverseDistribution_eq_dataDistribution
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : IsOrthonormalModel A)
    {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : T ≠ 0) :
    multiStateReverseDistribution A νBar T = dataDistribution A := by
  rw [multiStateReverseDistribution, dataDistribution_def,
    ← multiStateReverseLatent_law_eq hA,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p i
  have hEq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
    (multiStateReverseSample_eq_subspace hA hν hT p.1 p.2)
  simpa [dataSample_def] using hEq

/-- Under $\mathbf{A}^T \mathbf{A} = \mathbf{I}_k$, $\bar{\nu} \ne 0$, and $T \ne 0$, the total
variation distance between `multiStateReverseDistribution A νBar T` and `dataDistribution A` is
zero. -/
theorem multiStateReverse_tvDist_eq_zero {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : IsOrthonormalModel A) {νBar : ℝ} (hν : νBar ≠ 0) {T : ℕ} (hT : T ≠ 0) :
    tvDist (multiStateReverseDistribution A νBar T) (dataDistribution A) = 0 := by
  rw [multiStateReverseDistribution_eq_dataDistribution hA hν hT, tvDist_self]

end MultiStateReverseSampling

end Papers.arxiv_2302_01217

end
